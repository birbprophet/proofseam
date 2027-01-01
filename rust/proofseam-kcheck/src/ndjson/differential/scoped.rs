use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::super::tests::META;
use super::super::vectors::FIXTURES;
use super::{ALL, KEPT_ARENAS, Random, Result, SHARED_LOCALS, SWITCHES, compare, sweep};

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
