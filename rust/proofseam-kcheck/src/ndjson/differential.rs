use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::thread;

use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nat::Nat;
use proofseam_kcheck_core::nbe::Switches;
use proofseam_kcheck_core::policy::{AxiomPolicy, STANDARD_AXIOMS};

use super::store::{Shared, Store};
use super::tests::META;
use super::tree::Tree;
use super::vectors::{self, BYTES, FIXTURES, FORGED, SCALING};
use super::{CheckError, Pool, StreamState, StreamSummary, read_stream};

const ALL: u32 = u32::MAX;
const SWITCHES: u32 = 11;
const SHARED_LOCALS: u32 = 1 << 8;
const KEPT_ARENAS: u32 = 1 << 9;
const STACK: usize = 64 << 20;
const LIMITS: Limits = Limits {
    max_steps: 2_000_000,
    max_depth: 2_000,
    ..Limits::DEFAULT
};
const STRICTER: [&str; 2] = [
    "nested large-elimination flag",
    "nested impredicativity flag",
];

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Debug, Eq, PartialEq)]
enum Verdict {
    Accept(StreamSummary),
    Reject(CheckError),
    Limit,
}

impl Verdict {
    fn agrees(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Limit, _) | (_, Self::Limit) => true,
            (Self::Accept(one), Self::Accept(two)) => one == two,
            (Self::Reject(one), Self::Reject(two)) => {
                (&one.kind, one.line) == (&two.kind, two.line)
            }
            _ => false,
        }
    }
}

fn verdict(
    stream: &str,
    store: impl Store,
    limits: Limits,
    max_export: u32,
    pool: Pool,
) -> Verdict {
    let names = ["A", "T", "R", "P", "l", "c", "k"];
    let axioms = STANDARD_AXIOMS.into_iter().chain(names).map(String::from);
    let policy = AxiomPolicy::custom(axioms);
    let mut state = StreamState::new(store, policy, limits, max_export, false);
    let outcome = read_stream(stream.as_bytes(), &mut state, pool).and_then(|()| state.finish());
    match outcome {
        Ok(summary) => Verdict::Accept(summary),
        Err(error)
            if ["limit", "exhausted"]
                .iter()
                .any(|word| error.message.contains(word)) =>
        {
            Verdict::Limit
        }
        Err(error) => Verdict::Reject(error),
    }
}

fn current(stream: &str) -> Verdict {
    let limits = LIMITS;
    verdict(
        stream,
        Tree::new(limits),
        limits,
        limits.max_nodes,
        Pool::ALONE,
    )
}

fn pooled(stream: &str, mask: u32, pool: Pool) -> Verdict {
    let store = Shared::new(LIMITS, LIMITS.max_nodes, Switches(mask), pool);
    verdict(stream, store, LIMITS, LIMITS.max_nodes, pool)
}

fn masked(stream: &str, mask: u32) -> Verdict {
    let alone = pooled(stream, mask, Pool::ALONE);
    let pool = Pool {
        jobs: 4,
        readers: 4,
        block: 97,
        ..Pool::ALONE
    };
    let shared = pooled(stream, mask, pool);
    assert_eq!(alone, shared, "{mask:#x} {stream}");
    let whole = pooled(stream, mask, Pool::new(1, 0));
    assert!(
        alone.agrees(&whole),
        "{alone:?} {whole:?} {mask:#x} {stream}"
    );
    alone
}

fn compare(label: &str, stream: &str, masks: &[u32]) -> Result<Option<bool>> {
    let (current, shared) = (current(stream), masked(stream, ALL));
    for &mask in masks {
        let other = masked(stream, mask);
        if !shared.agrees(&other) {
            return Err(format!(
                "{label}: caches {mask:#x} give {other:?}, all give {shared:?}\n{stream}"
            ));
        }
    }
    let stricter = matches!((&current, &shared), (Verdict::Accept(_), Verdict::Reject(error))
        if STRICTER.iter().any(|rule| error.message.contains(rule)));
    if !stricter && !current.agrees(&shared) {
        return Err(format!(
            "{label}: the first core gives {current:?}, the shared core gives {shared:?}\n{stream}"
        ));
    }
    Ok(match (&current, &shared) {
        (Verdict::Limit, _) | (_, Verdict::Limit) => None,
        (_, verdict) => Some(matches!(verdict, Verdict::Accept(_))),
    })
}

struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        let bound = u64::try_from(bound.max(1)).unwrap_or(1);
        usize::try_from((self.0 >> 11).checked_rem(bound).unwrap_or(0)).unwrap_or(0)
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        items.get(self.below(items.len()))
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Sort {
    Point,
    Fiber(usize),
    Other,
}

#[derive(Default)]
struct Stream {
    text: String,
    names: BTreeMap<&'static str, usize>,
    exprs: BTreeMap<String, usize>,
}

impl Stream {
    fn name(&mut self, name: &'static str) -> usize {
        let next = self.names.len().saturating_add(1);
        *self.names.entry(name).or_insert_with(|| {
            let _ = writeln!(
                self.text,
                r#"{{"in":{next},"str":{{"pre":0,"str":"{name}"}}}}"#
            );
            next
        })
    }

    fn expr(&mut self, body: String) -> usize {
        let next = self.exprs.len();
        if let Some(&known) = self.exprs.get(&body) {
            return known;
        }
        let _ = writeln!(self.text, r#"{{"ie":{next},{body}}}"#);
        self.exprs.insert(body, next);
        next
    }

    fn var(&mut self, idx: usize) -> usize {
        self.expr(format!(r#""bvar":{idx}"#))
    }

    fn sort(&mut self, level: usize) -> usize {
        self.expr(format!(r#""sort":{level}"#))
    }

    fn call(&mut self, head: &'static str, args: &[usize]) -> usize {
        let name = self.name(head);
        let head = self.expr(format!(r#""const":{{"name":{name},"us":[]}}"#));
        self.apply(head, args)
    }

    fn apply(&mut self, mut head: usize, args: &[usize]) -> usize {
        for arg in args {
            head = self.expr(format!(r#""app":{{"fn":{head},"arg":{arg}}}"#));
        }
        head
    }

    fn bind(&mut self, kind: &str, ty: usize, body: usize) -> usize {
        self.expr(format!(
            r#""{kind}":{{"name":0,"type":{ty},"body":{body},"binderInfo":"default"}}"#
        ))
    }

    fn axiom(&mut self, name: &'static str, ty: usize) {
        let name = self.name(name);
        let _ = writeln!(
            self.text,
            r#"{{"axiom":{{"name":{name},"levelParams":[],"type":{ty},"isUnsafe":false}}}}"#
        );
    }

    fn definition(&mut self, name: &'static str, ty: usize, value: usize) {
        let name = self.name(name);
        let _ = writeln!(
            self.text,
            r#"{{"def":{{"name":{name},"levelParams":[],"type":{ty},"value":{value},"hints":"abbrev","safety":"safe","all":[{name}]}}}}"#
        );
    }

    fn signature() -> Self {
        let mut s = Self {
            text: format!("{META}\n{{\"il\":1,\"succ\":0}}\n"),
            ..Self::default()
        };
        let (prop, ty) = (s.sort(0), s.sort(1));
        s.axiom("A", ty);
        let point = s.call("A", &[]);
        let family = s.bind("forallE", point, ty);
        s.axiom("T", family);
        s.axiom("c", point);
        let zero = s.var(0);
        let one = s.var(1);
        let fiber = s.call("T", &[zero]);
        let section = s.bind("forallE", point, fiber);
        s.axiom("k", section);
        let relation = s.bind("forallE", fiber, prop);
        let relation = s.bind("forallE", point, relation);
        s.axiom("R", relation);
        let predicate = s.bind("forallE", point, prop);
        s.axiom("P", predicate);
        let goal = s.call("P", &[one]);
        let lemma = s.bind("forallE", fiber, goal);
        let lemma = s.bind("forallE", point, lemma);
        s.axiom("l", lemma);
        s
    }
}

struct Generator {
    random: Random,
    stream: Stream,
    scope: Vec<Sort>,
    confusion: usize,
}

impl Generator {
    fn position(&mut self, level: usize) -> usize {
        let len = self.scope.len();
        let honest = len.saturating_sub(level).saturating_sub(1);
        let confused = self.confusion > 0 && self.random.below(2) == 0;
        if confused {
            self.confusion = self.confusion.saturating_sub(1);
        }
        let idx = if confused {
            self.random.below(len)
        } else {
            honest
        };
        self.stream.var(idx)
    }

    fn points(&self) -> Vec<usize> {
        (0..self.scope.len())
            .filter(|&at| self.scope.get(at) == Some(&Sort::Point))
            .collect()
    }

    fn point(&mut self) -> (usize, Option<usize>) {
        let points = self.points();
        match self.random.pick(&points) {
            Some(&level) if self.random.below(6) != 0 => (self.position(level), Some(level)),
            _ => (self.stream.call("c", &[]), None),
        }
    }

    fn pair(&mut self) -> (usize, usize) {
        let fibers: Vec<(usize, usize)> = (0..)
            .zip(&self.scope)
            .filter_map(|(at, sort)| match sort {
                Sort::Fiber(base) => Some((at, *base)),
                _ => None,
            })
            .collect();
        if let Some(&(at, base)) = self.random.pick(&fibers)
            && self.random.below(5) != 0
        {
            return (self.position(base), self.position(at));
        }
        let (base, _) = self.point();
        (base, self.stream.call("k", &[base]))
    }

    fn under(&mut self, sort: Sort, make: impl FnOnce(&mut Self) -> usize) -> usize {
        self.scope.push(sort);
        let body = make(self);
        self.scope.pop();
        body
    }

    fn proposition(&mut self, fuel: usize) -> usize {
        let choice = if fuel == 0 {
            self.random.below(2)
        } else {
            self.random.below(10)
        };
        let next = fuel.saturating_sub(1);
        match choice {
            0 => {
                let (base, _) = self.point();
                self.stream.call("P", &[base])
            }
            1 => {
                let pair = self.pair();
                self.stream.call("R", &<[usize; 2]>::from(pair))
            }
            2..=4 => {
                let domain = self.stream.call("A", &[]);
                let body = self.under(Sort::Point, |g| g.proposition(next));
                self.stream.bind("forallE", domain, body)
            }
            5 | 6 => {
                let points = self.points();
                let Some(&level) = self.random.pick(&points) else {
                    return self.proposition(next);
                };
                let base = self.position(level);
                let domain = self.stream.call("T", &[base]);
                let body = self.under(Sort::Fiber(level), |g| g.proposition(next));
                self.stream.bind("forallE", domain, body)
            }
            7 => {
                let premise = self.proposition(next);
                let body = self.under(Sort::Other, |g| g.proposition(next));
                self.stream.bind("forallE", premise, body)
            }
            8 => {
                let domain = self.stream.call("A", &[]);
                let body = self.under(Sort::Point, |g| g.proposition(next));
                let function = self.stream.bind("lam", domain, body);
                let (arg, _) = self.point();
                self.stream.apply(function, &[arg])
            }
            _ => {
                let domain = self.stream.call("A", &[]);
                let (value, _) = self.point();
                let body = self.under(Sort::Point, |g| g.proposition(next));
                self.stream.expr(format!(
                    r#""letE":{{"name":0,"type":{domain},"value":{value},"body":{body},"nondep":false}}"#
                ))
            }
        }
    }

    fn proof(&mut self, fuel: usize) -> (usize, usize) {
        let next = fuel.saturating_sub(1);
        match if fuel == 0 { 0 } else { self.random.below(8) } {
            0 | 1 => {
                let (base, fiber) = self.pair();
                (
                    self.stream.call("P", &[base]),
                    self.stream.call("l", &[base, fiber]),
                )
            }
            2..=4 => {
                let domain = self.stream.call("A", &[]);
                self.abstraction(domain, Sort::Point, next)
            }
            5 => {
                let points = self.points();
                let Some(&level) = self.random.pick(&points) else {
                    return self.proof(next);
                };
                let base = self.position(level);
                let domain = self.stream.call("T", &[base]);
                self.abstraction(domain, Sort::Fiber(level), next)
            }
            6 => {
                let (goal, proof) = self.proof(next);
                let zero = self.stream.var(0);
                let body = self.stream.expr(format!(
                    r#""letE":{{"name":0,"type":{goal},"value":{proof},"body":{zero},"nondep":false}}"#
                ));
                (goal, body)
            }
            _ => {
                let domain = self.stream.call("A", &[]);
                self.scope.push(Sort::Point);
                let (goal, proof) = self.proof(next);
                self.scope.pop();
                let (arg, _) = self.point();
                let goal = self.stream.bind("lam", domain, goal);
                let proof = self.stream.bind("lam", domain, proof);
                (
                    self.stream.apply(goal, &[arg]),
                    self.stream.apply(proof, &[arg]),
                )
            }
        }
    }

    fn abstraction(&mut self, domain: usize, sort: Sort, fuel: usize) -> (usize, usize) {
        self.scope.push(sort);
        let (goal, proof) = self.proof(fuel);
        self.scope.pop();
        (
            self.stream.bind("forallE", domain, goal),
            self.stream.bind("lam", domain, proof),
        )
    }
}

fn generated(seed: u64, confusion: usize) -> String {
    let mut generator = Generator {
        random: Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1),
        stream: Stream::signature(),
        scope: Vec::new(),
        confusion,
    };
    if generator.random.below(2) == 0 {
        let value = generator.proposition(9);
        let ty = generator.stream.sort(0);
        generator.stream.definition("d", ty, value);
    } else {
        let (ty, value) = generator.proof(8);
        generator.stream.definition("d", ty, value);
    }
    generator.stream.text
}

fn mutated(fixture: &str, random: &mut Random) -> String {
    let mut lines: Vec<String> = fixture.lines().map(String::from).collect();
    let binders: Vec<String> = lines
        .iter()
        .filter(|line| line.contains(r#""bvar""#))
        .filter_map(|line| field(line, r#""ie":"#))
        .collect();
    for _ in 0..200 {
        let at = random.below(lines.len()).max(1);
        let Some(line) = lines.get_mut(at) else {
            continue;
        };
        let spots: Vec<usize> = line
            .match_indices(':')
            .map(|(spot, _)| spot.saturating_add(1))
            .filter(|&spot| {
                let head = line.get(..spot).unwrap_or_default();
                let starts = line
                    .get(spot..)
                    .is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()));
                starts
                    && ![r#""ie":"#, r#""in":"#, r#""il":"#, r#""name":"#]
                        .iter()
                        .any(|key| head.ends_with(key))
            })
            .collect();
        let Some(&spot) = random.pick(&spots) else {
            continue;
        };
        let (head, tail) = line.split_at(spot);
        let end = tail
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(tail.len());
        let (old, rest) = tail.split_at(end);
        let number: usize = old.parse().unwrap_or(0);
        let new = if binders.iter().any(|id| id == old) {
            random.pick(&binders).cloned().unwrap_or_default()
        } else if random.below(2) == 0 {
            number.saturating_add(1).to_string()
        } else {
            number.saturating_sub(1).to_string()
        };
        if new != old {
            *line = format!("{head}{new}{rest}");
            break;
        }
    }
    lines.push(String::new());
    lines.join("\n")
}

fn field(line: &str, key: &str) -> Option<String> {
    let (_, tail) = line.split_once(key)?;
    let end = tail
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(tail.len());
    tail.get(..end).map(String::from)
}

fn sweep(cases: u64, case: impl Fn(u64) -> Result<Option<bool>> + Send) -> Result<(u32, u32)> {
    thread::scope(|scope| {
        thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(scope, move || {
                let (mut accepted, mut rejected) = (0_u32, 0_u32);
                for id in 0..cases {
                    match case(id)? {
                        Some(true) => accepted = accepted.saturating_add(1),
                        Some(false) => rejected = rejected.saturating_add(1),
                        None => {}
                    }
                }
                Ok::<_, String>((accepted, rejected))
            })
            .map_err(|err| err.to_string())?
            .join()
            .map_err(|_| String::from("worker failed"))?
    })
}

#[test]
fn scoped_declarations_agree_across_cores_and_sharing_modes() -> Result<()> {
    let masks = [0, ALL & !SHARED_LOCALS, ALL & !KEPT_ARENAS];
    let (accepted, _) = sweep(400, |seed| {
        let verdict = compare(&format!("honest {seed}"), &generated(seed, 0), &masks)?;
        if verdict == Some(false) {
            return Err(format!(
                "honest {seed} was rejected\n{}",
                generated(seed, 0)
            ));
        }
        Ok(verdict)
    })?;
    assert!(accepted > 380, "only {accepted} conclusive");
    let (accepted, rejected) = sweep(2500, |seed| {
        compare(&format!("confused {seed}"), &generated(seed, 3), &masks)
    })?;
    assert!(accepted > 1000 && rejected > 400, "{accepted} {rejected}");
    Ok(())
}

#[test]
fn fixtures_agree_with_each_cache_disabled() -> Result<()> {
    let masks: Vec<u32> = std::iter::once(0)
        .chain((0..SWITCHES).map(|bit| ALL & !(1 << bit)))
        .collect();
    let (accepted, _) = sweep(u64::try_from(FIXTURES.len()).unwrap_or(0), |id| {
        let fixture = usize::try_from(id).ok().and_then(|id| FIXTURES.get(id));
        compare(&format!("fixture {id}"), fixture.ok_or("missing")?, &masks)
    })?;
    assert!(accepted >= 10, "only {accepted} accepted");
    Ok(())
}

#[test]
fn mutated_fixtures_agree_across_cores_and_sharing_modes() -> Result<()> {
    let (accepted, rejected) = sweep(600, |seed| {
        let mut random = Random(seed.wrapping_mul(0xd6e8_feb8_6659_fd93) | 1);
        let fixture = random.pick(&FIXTURES).ok_or("no fixtures")?;
        let stream = mutated(fixture, &mut random);
        compare(&format!("mutant {seed}"), &stream, &[0, ALL & !KEPT_ARENAS])
    })?;
    assert!(accepted > 5 && rejected > 300, "{accepted} {rejected}");
    Ok(())
}

fn computed_then_read(random: &mut Random) -> (String, String) {
    let base = random.below(9).saturating_add(2);
    let power = random.below(20).saturating_add(41);
    let value = (0..power).fold(Nat::ONE, |n, _| n.mul(&Nat::from_u64(as_u64(base))));
    let before = value.pred().unwrap_or(Nat::ZERO);
    let stream = |literal: &Nat| {
        let mut text = String::from(SCALING);
        let nat = |id: usize, n: &str| format!("{{\"ie\":{id},\"natVal\":\"{n}\"}}\n");
        let app = |id: usize, f: usize, x: usize| {
            format!("{{\"ie\":{id},\"app\":{{\"fn\":{f},\"arg\":{x}}}}}\n")
        };
        let bind = |id: usize, kind: &str, ty: usize, body: usize| {
            format!(
                "{{\"ie\":{id},\"{kind}\":{{\"name\":0,\"type\":{ty},\"body\":{body},\"binderInfo\":\"default\"}}}}\n"
            )
        };
        let theorem = |name: usize, ty: usize, value: usize| {
            format!(
                "{{\"in\":{name},\"str\":{{\"pre\":0,\"str\":\"n{name}\"}}}}\n{{\"thm\":{{\"name\":{name},\"levelParams\":[],\"type\":{ty},\"value\":{value},\"all\":[{name}]}}}}\n"
            )
        };
        text += &nat(129, &base.to_string());
        text += &nat(130, &power.to_string());
        text += &app(131, 109, 129);
        text += &app(132, 131, 130);
        text += "{\"in\":14,\"str\":{\"pre\":0,\"str\":\"v\"}}\n{\"def\":{\"name\":14,\"levelParams\":[],\"type\":0,\"value\":132,\"hints\":{\"regular\":9},\"safety\":\"safe\",\"all\":[14]}}\n";
        text += "{\"ie\":133,\"const\":{\"name\":14,\"us\":[]}}\n";
        text += &app(134, 3, 133);
        text += &nat(135, &decimal(&before));
        text += &app(136, 9, 135);
        text += &app(137, 10, 136);
        text += &bind(138, "forallE", 134, 137);
        text += &bind(139, "forallE", 86, 138);
        text += &bind(140, "lam", 134, 3);
        text += &bind(141, "lam", 86, 140);
        text += &theorem(15, 139, 141);
        text += &nat(142, &decimal(literal));
        text += &app(143, 10, 142);
        text += &bind(144, "forallE", 134, 143);
        text += &bind(145, "forallE", 86, 144);
        text += &theorem(16, 145, 141);
        text
    };
    (stream(&value), stream(&value.succ()))
}

fn as_u64(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(0)
}

fn decimal(value: &Nat) -> String {
    let mut digits = Vec::new();
    let mut rest = value.clone();
    while !rest.is_zero() {
        let (next, digit) = rest.div_rem_u64(10);
        digits.push(char::from_digit(u32::try_from(digit).unwrap_or(0), 10).unwrap_or('0'));
        rest = next;
    }
    digits.iter().rev().collect()
}

#[test]
fn literals_read_after_the_same_value_was_computed_still_agree() -> Result<()> {
    let masks = [0, ALL & !KEPT_ARENAS];
    sweep(40, |seed| {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let (right, wrong) = computed_then_read(&mut random);
        let accepted = compare(&format!("value {seed}"), &right, &masks)?;
        let refused = compare(&format!("successor {seed}"), &wrong, &masks)?;
        if (accepted, refused) != (Some(true), Some(false)) {
            return Err(format!("value {seed}: {accepted:?} {refused:?}\n{right}"));
        }
        Ok(accepted)
    })?;
    Ok(())
}

#[test]
fn byte_literals_need_uniformly_typed_list_constructors() -> Result<()> {
    let masks = [0, ALL & !KEPT_ARENAS];
    let found = sweep(4, |id| {
        let stream = usize::try_from(id).ok().and_then(|id| BYTES.get(id));
        let verdict = compare(&format!("bytes {id}"), stream.ok_or("missing")?, &masks)?;
        if verdict != Some(id == 0) {
            return Err(format!("bytes {id}: {verdict:?}"));
        }
        Ok(verdict)
    })?;
    assert_eq!(found, (1, 3));
    Ok(())
}

#[test]
fn forged_fixtures_are_refused_with_each_cache_disabled() -> Result<()> {
    let masks: Vec<u32> = std::iter::once(0)
        .chain((0..SWITCHES).map(|bit| ALL & !(1 << bit)))
        .collect();
    let count = u64::try_from(FORGED.len()).unwrap_or(0);
    let found = sweep(count, |id| {
        let stream = usize::try_from(id).ok().and_then(|id| FORGED.get(id));
        compare(&format!("forged {id}"), stream.ok_or("missing")?, &masks)
    })?;
    assert_eq!(found, (0, u32::try_from(count).unwrap_or(0)));
    Ok(())
}

#[test]
fn refusals_read_the_same_in_both_cores() -> Result<()> {
    let head = [
        META,
        r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"P"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"d"}}"#,
        r#"{"il":1,"param":1}"#,
        r#"{"il":2,"succ":0}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":2}"#,
        r#"{"ie":2,"sort":1}"#,
    ]
    .join("\n");
    let mut seen = BTreeMap::new();
    for given in 0..3_usize {
        for wanted in 0..3_usize {
            for (kind, label) in [("[]", 3), ("[1]", 3), ("[1,1]", 3), ("[]", 2)] {
                let params = ["[]", "[1]", "[1,2]"].get(wanted).ok_or("params")?;
                let us = ["[]", "[0]", "[0,0]"].get(given).ok_or("levels")?;
                let stream = format!(
                    "{head}\n{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":{params},\"name\":2,\"type\":1}}}}\n{{\"const\":{{\"name\":2,\"us\":{us}}},\"ie\":3}}\n{{\"def\":{{\"all\":[{label}],\"hints\":\"abbrev\",\"levelParams\":{kind},\"name\":{label},\"safety\":\"safe\",\"type\":1,\"value\":3}}}}\n"
                );
                let (first, second) = (current(&stream), masked(&stream, ALL));
                let (Verdict::Reject(first), Verdict::Reject(second)) = (&first, &second) else {
                    assert_eq!(first, second, "{stream}");
                    continue;
                };
                let words = |error: &CheckError| {
                    let text = error.message.split('#').next().unwrap_or_default();
                    (error.line, String::from(text))
                };
                assert_eq!(words(first), words(second), "{stream}");
                let known = seen.entry(words(second).1).or_insert(0_u32);
                *known = known.saturating_add(1);
            }
        }
    }
    for reason in [
        "duplicate declaration: P",
        "duplicate universe parameter u in declaration d",
        "universe level argument count mismatch for P: expected 1, got 2",
    ] {
        assert!(seen.contains_key(reason), "{reason}: {seen:?}");
    }
    Ok(())
}

#[test]
fn the_export_limit_and_the_session_limit_are_separate() {
    let run = |max_export: u32, max_nodes: u32| {
        let limits = Limits {
            max_nodes,
            ..LIMITS
        };
        let store = Shared::new(limits, max_export, Switches::ALL, Pool::ALONE);
        verdict(SCALING, store, limits, max_export, Pool::ALONE)
    };
    assert!(matches!(run(5_000, LIMITS.max_nodes), Verdict::Accept(_)));
    assert_eq!(run(100, LIMITS.max_nodes), Verdict::Limit);
    assert_eq!(run(5_000, 5), Verdict::Limit);
    assert!(matches!(run(5_000, 5_000), Verdict::Accept(_)));
}

struct Lines {
    text: String,
    next: usize,
}

impl Lines {
    fn push(&mut self, node: &str) -> usize {
        let id = self.next;
        let _ = writeln!(self.text, "{{\"ie\":{id},{node}}}");
        self.next = id.saturating_add(1);
        id
    }

    fn constant(&mut self, name: usize, levels: &str) -> usize {
        self.push(&format!("\"const\":{{\"name\":{name},\"us\":[{levels}]}}"))
    }

    fn number(&mut self, value: &Nat) -> usize {
        let digits = if value.is_zero() {
            String::from("0")
        } else {
            decimal(value)
        };
        self.push(&format!("\"natVal\":\"{digits}\""))
    }

    fn apply(&mut self, head: usize, args: &[usize]) -> usize {
        args.iter().fold(head, |head, arg| {
            self.push(&format!("\"app\":{{\"fn\":{head},\"arg\":{arg}}}"))
        })
    }

    fn bind(&mut self, kind: &str, ty: usize, body: usize) -> usize {
        self.push(&format!(
            "\"{kind}\":{{\"name\":0,\"type\":{ty},\"body\":{body},\"binderInfo\":\"default\"}}"
        ))
    }
}

struct Prelude {
    text: &'static str,
    exprs: usize,
    names: usize,
    nat: usize,
    eq: usize,
    one: &'static str,
}

const BITWISE: Prelude = Prelude {
    text: vectors::BITWISE,
    exprs: 11_468,
    names: 2208,
    nat: 7,
    eq: 170,
    one: "4",
};
const DIVISION: Prelude = Prelude {
    text: vectors::DIVISION,
    exprs: 11_726,
    names: 2258,
    nat: 18,
    eq: 58,
    one: "2",
};

fn equation(sides: impl FnOnce(&mut Lines) -> (usize, usize), local: bool) -> String {
    equation_after(&BITWISE, sides, local)
}

fn equation_after(
    prelude: &Prelude,
    sides: impl FnOnce(&mut Lines) -> (usize, usize),
    local: bool,
) -> String {
    let mut lines = Lines {
        text: String::from(prelude.text),
        next: prelude.exprs,
    };
    let nat = lines.constant(prelude.nat, "");
    let (left, right) = sides(&mut lines);
    let eq = lines.constant(prelude.eq, prelude.one);
    let refl = lines.constant(prelude.eq.saturating_add(1), prelude.one);
    let mut ty = lines.apply(eq, &[nat, left, right]);
    let mut value = lines.apply(refl, &[nat, right]);
    if local {
        ty = lines.bind("forallE", nat, ty);
        value = lines.bind("lam", nat, value);
    }
    let name = prelude.names;
    let _ = writeln!(
        lines.text,
        "{{\"in\":{name},\"str\":{{\"pre\":0,\"str\":\"probe\"}}}}\n{{\"thm\":{{\"name\":{name},\"levelParams\":[],\"type\":{ty},\"value\":{value},\"all\":[{name}]}}}}"
    );
    lines.text
}

fn combined(a: &Nat, b: &Nat, op: impl Fn(u64, u64) -> u64) -> Nat {
    let (a, b) = (a.as_limbs(), b.as_limbs());
    let limb = |limbs: &[u64], at| limbs.get(at).copied().unwrap_or(0);
    let limbs = (0..a.len().max(b.len())).map(|at| op(limb(a, at), limb(b, at)));
    Nat::from_limbs(limbs.collect())
}

fn sides_agree(label: &str, right: &str, wrong: &str) -> Result<Option<bool>> {
    for mask in [ALL, ALL & !KEPT_ARENAS] {
        let found = (masked(right, mask), masked(wrong, mask));
        if !matches!(found, (Verdict::Accept(_), Verdict::Reject(_))) {
            return Err(format!("{label}: caches {mask:#x} give {found:?}"));
        }
    }
    Ok(Some(true))
}

#[test]
fn bitwise_operations_on_long_numbers_are_computed_whole() -> Result<()> {
    sweep(24, |seed| {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let mut long = || {
            let limbs = (0..random.below(40).saturating_add(20))
                .map(|_| {
                    let _ = random.below(2);
                    random.0
                })
                .collect();
            Nat::from_limbs(limbs)
        };
        let (a, b) = (long(), long());
        let (name, value) = match seed.checked_rem(3) {
            Some(0) => (2206, combined(&a, &b, |x, y| x & y)),
            Some(1) => (2190, combined(&a, &b, |x, y| x | y)),
            _ => (2207, combined(&a, &b, |x, y| x ^ y)),
        };
        let stream = |value: &Nat| {
            equation(
                |lines| {
                    let head = lines.constant(name, "");
                    let args = [&a, &b].map(|side| lines.number(side));
                    (lines.apply(head, &args), lines.number(value))
                },
                false,
            )
        };
        sides_agree(
            &format!("bitwise {seed}"),
            &stream(&value),
            &stream(&value.succ()),
        )
    })?;
    Ok(())
}

#[test]
fn division_is_computed_whole_for_the_older_decidable_order() -> Result<()> {
    sweep(48, |seed| {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let mut word = |bits: usize| {
            let _ = random.below(2);
            random
                .0
                .checked_shr(64_u32.saturating_sub(u32::try_from(bits).unwrap_or(64)))
                .unwrap_or(0)
        };
        let (a, b) = match seed.checked_rem(4) {
            Some(0) => (word(63), word(9)),
            Some(1) => (word(62), word(40)),
            Some(2) => (word(20), word(60)),
            _ => (word(50), 0),
        };
        let remainder = seed.is_multiple_of(8) || seed.checked_rem(8).is_some_and(|rest| rest < 4);
        let (name, value) = if remainder {
            (1581, a.checked_rem(b).unwrap_or(a))
        } else {
            (1357, a.checked_div(b).unwrap_or(0))
        };
        let stream = |value: u64| {
            equation_after(
                &DIVISION,
                |lines| {
                    let head = lines.constant(name, "");
                    let args = [a, b].map(|side| lines.number(&Nat::from_u64(side)));
                    (
                        lines.apply(head, &args),
                        lines.number(&Nat::from_u64(value)),
                    )
                },
                false,
            )
        };
        sides_agree(
            &format!("division {seed}"),
            &stream(value),
            &stream(value.saturating_add(1)),
        )
    })?;
    Ok(())
}

#[test]
fn sums_with_equal_constant_parts_agree() -> Result<()> {
    sweep(24, |seed| {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let mut part = || Nat::from_u64(as_u64(random.below(5)));
        let (a, b, c) = (part(), part(), part());
        let (first, second) = (a.add(&b), c.add(&Nat::from_u64(3)));
        let (total, other) = (first.add(&second), second.add(&a));
        let stream = |rest: &Nat| {
            equation(
                |lines| {
                    let add = lines.constant(128, "");
                    let x = lines.push("\"bvar\":0");
                    let (first, second) = (lines.number(&first), lines.number(&second));
                    let (other, rest) = (lines.number(&other), lines.number(rest));
                    let left = lines.apply(add, &[x, first]);
                    let right = lines.apply(add, &[x, other]);
                    (
                        lines.apply(add, &[left, second]),
                        lines.apply(add, &[right, rest]),
                    )
                },
                true,
            )
        };
        let rest = total.sub(&other);
        sides_agree(
            &format!("sum {seed}"),
            &stream(&rest),
            &stream(&rest.succ()),
        )
    })?;
    Ok(())
}

fn rich_ndjson_stream() -> String {
    let mut stream = String::new();
    let _ = writeln!(stream, "{META}");
    let _ = writeln!(stream, r#"{{"in":1,"str":{{"pre":0,"str":"Nat"}}}}"#);
    let _ = writeln!(stream, r#"{{"in":2,"str":{{"pre":1,"str":"succ"}}}}"#);
    let _ = writeln!(stream, r#"{{"in":3,"num":{{"i":7,"pre":2}}}}"#);
    let _ = writeln!(stream, r#"{{"il":1,"succ":0}}"#);
    let _ = writeln!(stream, r#"{{"il":2,"param":1}}"#);
    let _ = writeln!(stream, r#"{{"il":3,"max":[1,2]}}"#);
    let _ = writeln!(stream, r#"{{"il":4,"imax":[2,1]}}"#);
    let _ = writeln!(stream, r#"{{"ie":0,"sort":0}}"#);
    let _ = writeln!(stream, r#"{{"sort":1,"ie":1}}"#);
    let _ = writeln!(stream, r#"{{"bvar":0,"ie":2}}"#);
    let _ = writeln!(stream, r#"{{"ie":3,"bvar":1}}"#);
    let _ = writeln!(stream, r#"{{"const":{{"name":1,"us":[]}},"ie":4}}"#);
    let _ = writeln!(stream, r#"{{"ie":5,"const":{{"name":2,"us":[1,2]}}}}"#);
    let _ = writeln!(
        stream,
        r#"{{"ie":6,"proj":{{"idx":0,"struct":4,"typeName":1}}}}"#
    );
    let _ = writeln!(
        stream,
        r#"{{"ie":7,"letE":{{"body":2,"name":0,"nondep":false,"type":4,"value":5}}}}"#
    );
    let _ = writeln!(
        stream,
        r#"{{"ie":8,"letE":{{"body":3,"name":1,"nondep":true,"type":4,"value":6}}}}"#
    );
    let _ = writeln!(stream, r#"{{"ie":9,"natVal":"42"}}"#);
    let _ = writeln!(stream, r#"{{"ie":10,"strVal":"ok"}}"#);
    for id in 11..1_050_usize {
        let prev = id.saturating_sub(1);
        let anchor = if id > 20 { 15 } else { 4 };
        let line = match id.checked_rem(19) {
            Some(0) => format!(
                r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{anchor},"name":1,"type":{prev}}}}}"#
            ),
            Some(1) => format!(
                r#"{{"forallE":{{"binderInfo":"implicit","body":{prev},"name":0,"type":{anchor}}},"ie":{id}}}"#
            ),
            Some(2) => format!(r#"{{"ie":{id},"sort":1}}"#),
            Some(3) => format!(r#"{{"sort":2,"ie":{id}}}"#),
            Some(4) => format!(r#"{{"bvar":0,"ie":{id}}}"#),
            Some(5) => format!(r#"{{"ie":{id},"bvar":2}}"#),
            Some(6) => format!(r#"{{"const":{{"name":2,"us":[0,1]}},"ie":{id}}}"#),
            Some(7) => format!(r#"{{"ie":{id},"const":{{"name":1,"us":[]}}}}"#),
            Some(8) => {
                format!(r#"{{"ie":{id},"proj":{{"idx":1,"struct":{anchor},"typeName":2}}}}"#)
            }
            Some(9) => format!(
                r#"{{"ie":{id},"letE":{{"body":{prev},"name":0,"nondep":false,"type":{anchor},"value":4}}}}"#
            ),
            _ => format!(r#"{{"app":{{"arg":{anchor},"fn":{prev}}},"ie":{id}}}"#),
        };
        let _ = writeln!(stream, "{line}");
    }
    stream
}

#[test]
fn fast_and_parallel_readers_produce_identical_graphs_to_general_parser() {
    use super::handle_bytes;
    use crate::json::JsonBuffers;

    let snapshot_generic = |bytes: &[u8]| {
        let store = Shared::new(LIMITS, LIMITS.max_nodes, Switches::ALL, Pool::ALONE);
        let mut state =
            StreamState::new(store, AxiomPolicy::strict(), LIMITS, LIMITS.max_nodes, true);
        let mut result = Ok(());
        let mut line_no = 1_usize;
        for line in bytes.split(|&b| b == b'\n') {
            if let Err(err) = handle_bytes(&mut state, line_no, line, &mut JsonBuffers::default()) {
                result = Err(err);
                break;
            }
            line_no = line_no.saturating_add(1);
        }
        (result, state.free_ids, state.store.contents())
    };

    let snapshot_reader = |bytes: &[u8], readers: usize, block: usize| {
        let pool = Pool {
            readers,
            block,
            ..Pool::ALONE
        };
        let store = Shared::new(LIMITS, LIMITS.max_nodes, Switches::ALL, pool);
        let mut state =
            StreamState::new(store, AxiomPolicy::strict(), LIMITS, LIMITS.max_nodes, true);
        let result = read_stream(bytes, &mut state, pool);
        (result, state.free_ids, state.store.contents())
    };

    let stream = rich_ndjson_stream();
    let escaped_meta = stream.replace(r#""version":"3.1.0""#, r#""version":"\u0033.2.0""#);
    let escaped_key = stream.replace(r#""arg":15"#, r#""\u0061rg":15"#);
    let duplicate_key = stream.replace(r#""ie":12}"#, r#""ie":12,"ie":12}"#);
    let out_of_order = stream.replace(r#""ie":150}"#, r#""ie":151}"#);
    let truncated = stream
        .get(..stream.len().saturating_sub(17))
        .unwrap_or_default()
        .to_string();
    let mut bad_utf8 = stream.as_bytes().to_vec();
    let mid = bad_utf8.len().checked_div(2).unwrap_or(0);
    if let Some(slot) = bad_utf8.get_mut(mid) {
        *slot = 0xff;
    }

    let nul_operand = stream
        .replace(
            r#"{"app":{"arg":4,"fn":14},"ie":15}"#,
            "{\"app\":{\"arg\":\0\0,\"fn\":14},\"ie\":15}",
        )
        .into_bytes();
    let mut ff_operand = stream.as_bytes().to_vec();
    let needle = b"{\"app\":{\"arg\":15,\"fn\":28},\"ie\":29}";
    if let Some(pos) = ff_operand
        .windows(needle.len())
        .position(|window| window == needle)
        && let Some(pair) = ff_operand.get_mut(pos.saturating_add(14)..pos.saturating_add(16))
    {
        pair.fill(0xff);
    }

    let cases: [(&str, &[u8], bool); 9] = [
        ("canonical", stream.as_bytes(), true),
        ("escaped_meta", escaped_meta.as_bytes(), true),
        ("escaped_key", escaped_key.as_bytes(), true),
        ("duplicate_key", duplicate_key.as_bytes(), false),
        ("out_of_order", out_of_order.as_bytes(), false),
        ("truncated", truncated.as_bytes(), false),
        ("invalid_utf8", &bad_utf8, false),
        ("nul_operand", &nul_operand, false),
        ("ff_operand", &ff_operand, false),
    ];

    for (label, bytes, expected_ok) in cases {
        let reference = snapshot_generic(bytes);
        assert_eq!(reference.0.is_ok(), expected_ok, "{label}");
        for (readers, block) in [(1, 0), (2, 97), (4, 211), (8, 4093)] {
            let got = snapshot_reader(bytes, readers, block);
            assert_eq!(got, reference, "{label} readers={readers} block={block}");
        }
    }
}

#[test]
fn width_five_streams_match_general_parser() {
    use super::handle_bytes;
    use crate::json::JsonBuffers;

    let mut stream = String::new();
    let _ = writeln!(stream, "{META}");
    let _ = writeln!(stream, r#"{{"ie":0,"sort":0}}"#);
    for id in 1..10_040_usize {
        let prev = id.saturating_sub(1);
        let arg = if id > 10_005 { 10_002 } else { 0 };
        let _ = writeln!(stream, r#"{{"app":{{"arg":{arg},"fn":{prev}}},"ie":{id}}}"#);
    }
    let nul_w5 = stream
        .replace(
            r#"{"app":{"arg":10002,"fn":10019},"ie":10020}"#,
            "{\"app\":{\"arg\":\0\0\0\0\0,\"fn\":10019},\"ie\":10020}",
        )
        .into_bytes();
    let mut ff_w5 = stream.as_bytes().to_vec();
    let needle = b"{\"app\":{\"arg\":10002,\"fn\":10019},\"ie\":10020}";
    if let Some(pos) = ff_w5
        .windows(needle.len())
        .position(|window| window == needle)
        && let Some(slice) = ff_w5.get_mut(pos.saturating_add(14)..pos.saturating_add(19))
    {
        slice.fill(0xff);
    }

    let snapshot_generic = |bytes: &[u8]| {
        let store = Shared::new(LIMITS, LIMITS.max_nodes, Switches::ALL, Pool::ALONE);
        let mut state =
            StreamState::new(store, AxiomPolicy::strict(), LIMITS, LIMITS.max_nodes, true);
        let mut result = Ok(());
        let mut line_no = 1_usize;
        for line in bytes.split(|&b| b == b'\n') {
            if let Err(err) = handle_bytes(&mut state, line_no, line, &mut JsonBuffers::default()) {
                result = Err(err);
                break;
            }
            line_no = line_no.saturating_add(1);
        }
        (result, state.free_ids, state.store.contents())
    };

    for (label, bytes, expected_ok) in [
        ("width5_valid", stream.as_bytes(), true),
        ("width5_nul", nul_w5.as_slice(), false),
        ("width5_ff", ff_w5.as_slice(), false),
    ] {
        let reference = snapshot_generic(bytes);
        assert_eq!(reference.0.is_ok(), expected_ok, "{label}");
        for (readers, block) in [(1, 0), (2, 1021), (4, 4093)] {
            let pool = Pool {
                readers,
                block,
                ..Pool::ALONE
            };
            let store = Shared::new(LIMITS, LIMITS.max_nodes, Switches::ALL, pool);
            let mut state =
                StreamState::new(store, AxiomPolicy::strict(), LIMITS, LIMITS.max_nodes, true);
            let result = read_stream(bytes, &mut state, pool);
            assert_eq!(
                (result, state.free_ids, state.store.contents()),
                reference,
                "{label} readers={readers} block={block}"
            );
        }
    }
}

#[test]
fn packed_block_decode_handles_valid_and_adversarial_widths() {
    use super::block::Block;

    for (width, id) in [
        (2_usize, 15_usize),
        (3, 150),
        (4, 1_500),
        (5, 15_000),
        (6, 150_000),
        (7, 1_500_000),
        (8, 15_000_000),
        (9, 150_000_000),
    ] {
        let prev = id.wrapping_sub(1);
        let arg = id.wrapping_sub(3);
        let next = id.wrapping_add(1);
        let first = format!(r#"{{"app":{{"arg":{arg},"fn":{prev}}},"ie":{id}}}"#);
        let second = format!(r#"{{"app":{{"arg":{arg},"fn":{id}}},"ie":{next}}}"#);
        let mut valid_block = Block {
            bytes: format!("{first}\n{second}\n{:160}", "").into_bytes(),
            ..Block::default()
        };
        valid_block.decode();
        assert_eq!(
            valid_block.nodes.len(),
            2,
            "width {width} id {id} valid block"
        );

        let tail = format!(",\"fn\":{prev}}},\"ie\":{id}}}\n{:160}", "");
        for fill in [0x00_u8, 0xff_u8] {
            let mut bad_bytes = Vec::new();
            bad_bytes.extend_from_slice(b"{\"app\":{\"arg\":");
            bad_bytes.resize(bad_bytes.len().saturating_add(width), fill);
            bad_bytes.extend_from_slice(tail.as_bytes());
            let mut bad_block = Block {
                bytes: bad_bytes,
                ..Block::default()
            };
            bad_block.decode();
            assert!(
                bad_block.nodes.is_empty(),
                "width {width} id {id} fill {fill:#x}"
            );
        }
    }
}
