use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{ErrorKind, Write as _};
use std::process::{Command, Stdio};
use std::thread;

use proofseam_kcheck_core::nat::Nat;

const FIXTURES: [&str; 13] = [
    include_str!("annotations.ndjson"),
    include_str!("families.ndjson"),
    include_str!("levels.ndjson"),
    include_str!("level-types.ndjson"),
    include_str!("level-projections.ndjson"),
    include_str!("level-recursors.ndjson"),
    include_str!("flags320.ndjson"),
    include_str!("nested320.ndjson"),
    include_str!("choices320.ndjson"),
    include_str!("impredicative320.ndjson"),
    include_str!("prop-eta320.ndjson"),
    include_str!("nested-eta320.ndjson"),
    SCALING,
];
const SCALING: &str = include_str!("scaling.ndjson");
const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4","githash":"0"}}}"#;
const ALL: u32 = u32::MAX;
const SWITCHES: u32 = 11;
const SHARED_LOCALS: u32 = 1 << 8;
const KEPT_ARENAS: u32 = 1 << 9;
const WORKERS: u64 = 4;
const STRICTER: [&str; 2] = [
    "nested large-elimination flag",
    "nested impredicativity flag",
];

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Debug, Eq, PartialEq)]
enum Verdict {
    Accept,
    Reject(String),
    Limit,
}

impl Verdict {
    const fn agrees(&self, other: &Self) -> bool {
        matches!(
            (self, other),
            (Self::Limit, _)
                | (_, Self::Limit)
                | (Self::Accept, Self::Accept)
                | (Self::Reject(_), Self::Reject(_))
        )
    }
}

fn check(stream: &str, engine: &[&str]) -> Result<Verdict> {
    let limits = ["--max-steps", "2000000", "--max-depth", "2000"];
    check_within(stream, engine, &limits)
}

fn check_within(stream: &str, engine: &[&str], limits: &[&str]) -> Result<Verdict> {
    let axioms = ["A", "T", "R", "P", "l", "c", "k"].map(|name| format!("--allow-axiom={name}"));
    let mut child = Command::new(env!("CARGO_BIN_EXE_proofseam-kcheck"))
        .args(limits)
        .arg("-")
        .args(axioms)
        .args(engine)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| err.to_string())?;
    let mut input = child.stdin.take().ok_or("missing stdin")?;
    match input.write_all(stream.as_bytes()) {
        Err(err) if err.kind() != ErrorKind::BrokenPipe => return Err(err.to_string()),
        _ => drop(input),
    }
    let output = child.wait_with_output().map_err(|err| err.to_string())?;
    let message = String::from_utf8_lossy(&output.stderr).into_owned();
    match output.status.code() {
        Some(0) => Ok(Verdict::Accept),
        Some(1..=3) if ["limit", "exhausted"].iter().any(|w| message.contains(w)) => {
            Ok(Verdict::Limit)
        }
        Some(1..=3) => Ok(Verdict::Reject(message)),
        code => Err(format!("checker ended with {code:?}: {message}")),
    }
}

fn masked(stream: &str, mask: u32) -> Result<Verdict> {
    check(stream, &[&format!("--nbe-caches={mask}")])
}

fn compare(label: &str, stream: &str, masks: &[u32]) -> Result<Option<bool>> {
    let current = check(stream, &[])?;
    let shared = masked(stream, ALL)?;
    for &mask in masks {
        let other = masked(stream, mask)?;
        if !shared.agrees(&other) {
            return Err(format!(
                "{label}: caches {mask:#x} give {other:?}, all give {shared:?}\n{stream}"
            ));
        }
    }
    let stricter = matches!((&current, &shared), (Verdict::Accept, Verdict::Reject(reason))
        if STRICTER.iter().any(|rule| reason.contains(rule)));
    if !stricter && !current.agrees(&shared) {
        return Err(format!(
            "{label}: current core gives {current:?}, new core gives {shared:?}\n{stream}"
        ));
    }
    Ok(match (&current, &shared) {
        (Verdict::Limit, _) | (_, Verdict::Limit) => None,
        (_, verdict) => Some(*verdict == Verdict::Accept),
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

fn sweep(cases: u64, case: impl Fn(u64) -> Result<Option<bool>> + Sync) -> Result<(u32, u32)> {
    let case = &case;
    thread::scope(|scope| {
        let workers: Vec<_> = (0..WORKERS)
            .map(|worker| {
                scope.spawn(move || {
                    let (mut accepted, mut rejected) = (0_u32, 0_u32);
                    for id in (0..cases).filter(|id| id % WORKERS == worker) {
                        match case(id)? {
                            Some(true) => accepted = accepted.saturating_add(1),
                            Some(false) => rejected = rejected.saturating_add(1),
                            None => {}
                        }
                    }
                    Ok::<_, String>((accepted, rejected))
                })
            })
            .collect();
        let mut total = (0_u32, 0_u32);
        for worker in workers {
            let (accepted, rejected) = worker.join().map_err(|_| "worker failed")??;
            total = (
                total.0.saturating_add(accepted),
                total.1.saturating_add(rejected),
            );
        }
        Ok(total)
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
fn nested_scrutinees_expand_in_field_order() -> Result<()> {
    let masks = [0, ALL & !KEPT_ARENAS];
    let honest = compare("nested", include_str!("nested-eta320.ndjson"), &masks)?;
    let forged = compare(
        "forged",
        include_str!("forged-nested-eta320.ndjson"),
        &masks,
    )?;
    assert_eq!((honest, forged), (Some(true), Some(false)));
    Ok(())
}

#[test]
fn byte_literals_need_uniformly_typed_list_constructors() -> Result<()> {
    let masks = [0, ALL & !KEPT_ARENAS];
    let honest = compare("bytes", include_str!("bytes320.ndjson"), &masks)?;
    assert_eq!(honest, Some(true));
    for forged in [
        include_str!("forged-bytes-extra-field320.ndjson"),
        include_str!("forged-bytes-late320.ndjson"),
        include_str!("forged-bytes-collapsed320.ndjson"),
    ] {
        assert_eq!(compare("forged bytes", forged, &masks)?, Some(false));
    }
    Ok(())
}

#[test]
fn the_export_limit_and_the_session_limit_are_separate() -> Result<()> {
    let run = |limits: &[&str]| check(SCALING, &[&["--nbe"], limits].concat());
    assert_eq!(run(&[])?, Verdict::Accept);
    assert_eq!(run(&["--max-export-nodes=100"])?, Verdict::Limit);
    assert_eq!(run(&["--max-nodes=5"])?, Verdict::Limit);
    assert_eq!(run(&["--max-nodes=5000"])?, Verdict::Accept);
    Ok(())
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
    text: include_str!("bitwise320.ndjson"),
    exprs: 11_468,
    names: 2208,
    nat: 7,
    eq: 170,
    one: "4",
};
const DIVISION: Prelude = Prelude {
    text: include_str!("division310.ndjson"),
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
        let found = (masked(right, mask)?, masked(wrong, mask)?);
        if !matches!(found, (Verdict::Accept, Verdict::Reject(_))) {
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

fn nested(shape: usize, depth: usize) -> String {
    let mut lines = Lines {
        text: format!("{META}\n{{\"il\":1,\"succ\":0}}\n"),
        next: 0,
    };
    let mut names = 0_usize;
    let mut axiom = |lines: &mut Lines, name: &str, ty: usize| {
        names = names.saturating_add(1);
        let _ = writeln!(
            lines.text,
            "{{\"in\":{names},\"str\":{{\"pre\":0,\"str\":\"{name}\"}}}}\n{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{names},\"type\":{ty}}}}}"
        );
        lines.constant(names, "")
    };
    let sort = lines.push("\"sort\":1");
    let a = axiom(&mut lines, "A", sort);
    let point = axiom(&mut lines, "l", a);
    let map = lines.bind("forallE", a, a);
    let f = axiom(&mut lines, "R", map);
    let higher = lines.bind("forallE", map, a);
    let g = axiom(&mut lines, "T", higher);
    let var = lines.push("\"bvar\":0");
    let identity = lines.bind("lam", a, var);
    let mut term = match shape {
        0 => a,
        1 => var,
        _ => point,
    };
    for _ in 0..depth {
        term = match shape {
            0 => lines.bind("forallE", term, a),
            1 | 2 => lines.apply(f, &[term]),
            3 => {
                let inner = lines.bind("lam", a, term);
                lines.apply(g, &[inner])
            }
            4 => lines.apply(identity, &[term]),
            _ => {
                let bound = lines.push(&format!(
                    "\"letE\":{{\"body\":{var},\"name\":0,\"nondep\":false,\"type\":{a},\"value\":{term}}}"
                ));
                lines.apply(f, &[bound])
            }
        };
    }
    let (ty, value) = match shape {
        0 => (sort, term),
        1 => (map, lines.bind("lam", a, term)),
        _ => (a, term),
    };
    let _ = writeln!(
        lines.text,
        "{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"deep\"}}}}\n{{\"def\":{{\"all\":[5],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":5,\"safety\":\"safe\",\"type\":{ty},\"value\":{value}}}}}"
    );
    lines.text
}

#[test]
fn deep_nesting_ends_in_a_limit_and_never_in_a_crash() -> Result<()> {
    for shape in 0..6 {
        let (shallow, deep) = (nested(shape, 20), nested(shape, 30_000));
        for mask in [ALL, 0] {
            let found = (masked(&shallow, mask)?, masked(&deep, mask)?);
            if found != (Verdict::Accept, Verdict::Limit) {
                return Err(format!("shape {shape}, caches {mask:#x}: {found:?}"));
            }
        }
    }
    Ok(())
}

fn ignored_arguments(length: usize) -> String {
    let mut lines = Lines {
        text: format!("{META}\n{{\"il\":1,\"succ\":0}}\n"),
        next: 0,
    };
    for (at, name) in ["A", "l", "c", "R", "P", "first", "check"]
        .into_iter()
        .enumerate()
    {
        let id = at.saturating_add(1);
        let _ = writeln!(
            lines.text,
            "{{\"in\":{id},\"str\":{{\"pre\":0,\"str\":\"{name}\"}}}}"
        );
    }
    let axiom = |lines: &mut Lines, name: usize, ty: usize| {
        let _ = writeln!(
            lines.text,
            "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{name},\"type\":{ty}}}}}"
        );
        lines.constant(name, "")
    };
    let define = |lines: &mut Lines, name: usize, ty: usize, value: usize| {
        let _ = writeln!(
            lines.text,
            "{{\"def\":{{\"all\":[{name}],\"hints\":{{\"regular\":1}},\"levelParams\":[],\"name\":{name},\"safety\":\"safe\",\"type\":{ty},\"value\":{value}}}}}"
        );
    };
    let (sort, prop) = (lines.push("\"sort\":1"), lines.push("\"sort\":0"));
    let domain = axiom(&mut lines, 1, sort);
    let ends = [axiom(&mut lines, 2, domain), axiom(&mut lines, 3, domain)];
    let map = lines.bind("forallE", domain, domain);
    let step = axiom(&mut lines, 4, map);
    let predicate = lines.bind("forallE", domain, prop);
    let predicate = axiom(&mut lines, 5, predicate);
    let binary = lines.bind("forallE", domain, map);
    let outer = lines.push("\"bvar\":1");
    let inner = lines.bind("lam", domain, outer);
    let first = lines.bind("lam", domain, inner);
    define(&mut lines, 6, binary, first);
    let first = lines.constant(6, "");
    let [from, to] = ends.map(|end| {
        let ignored = lines.apply(step, &[end]);
        let chain = (0..length).fold(ends[0], |chain, _| lines.apply(first, &[chain, ignored]));
        lines.apply(predicate, &[chain])
    });
    let ty = lines.bind("forallE", from, to);
    let var = lines.push("\"bvar\":0");
    let value = lines.bind("lam", from, var);
    define(&mut lines, 7, ty, value);
    lines.text
}

#[test]
fn chains_that_differ_only_in_ignored_arguments_are_equal() -> Result<()> {
    for length in [1, 7, 400, 3_000, 10_000] {
        let found = check_within(&ignored_arguments(length), &["--nbe"], &[])?;
        if found != Verdict::Accept {
            return Err(format!("length {length}: {found:?}"));
        }
    }
    Ok(())
}
