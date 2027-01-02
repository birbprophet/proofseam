use super::super::{Random, as_u64};
use super::doc::Doc;
use super::graph::{Graph, Space, kind, refs};
use super::{Mutant, Want};

const WIDE: [u64; 8] = [
    0,
    1,
    30,
    31,
    32,
    u64::from_le_bytes([255, 255, 255, 127, 0, 0, 0, 0]),
    u64::from_le_bytes([255, 255, 255, 255, 0, 0, 0, 0]),
    u64::from_le_bytes([0, 0, 0, 0, 1, 0, 0, 0]),
];
const NUMERALS: [&str; 8] = [
    "0",
    "1",
    "2",
    "255",
    "256",
    "18446744073709551615",
    "18446744073709551616",
    "340282366920938463463374607431768211456",
];
const TEXTS: [&str; 6] = ["", "a", "\0", "\u{d7ff}", "\u{10ffff}", "a\u{301}"];
const BYTES: [&str; 6] = ["", "00", "ff", "FF", "0", "00ff10"];

type Made = Option<(&'static str, Want)>;

fn reference(graph: &mut Graph, at: usize, random: &mut Random) -> Made {
    let limits = [Space::Name, Space::Level, Space::Expr].map(|space| {
        let before = graph.lines.iter().take(at);
        as_u64(before.filter(|doc| doc.has(space.key())).count())
    });
    let doc = graph.lines.get_mut(at)?;
    let mut total = 0_usize;
    refs(doc, &mut |_, _| total = total.saturating_add(1));
    let (wanted, mut seen) = (random.below(total), 0_usize);
    let (mut changed, mut forward) = (false, false);
    refs(doc, &mut |space, id| {
        if seen == wanted {
            let [names, levels, exprs] = limits;
            let limit = match space {
                Space::Name => names,
                Space::Level => levels,
                Space::Expr => exprs.saturating_sub(1),
            };
            let old = *id;
            *id = match random.below(6) {
                0 | 1 => old.saturating_sub(1),
                2 | 3 => old.saturating_add(1).min(limit),
                4 => limit.saturating_add(1),
                _ => as_u64(
                    random
                        .below(usize::try_from(limit).unwrap_or(0))
                        .saturating_add(1),
                ),
            };
            changed = *id != old;
            forward = *id > limit;
        }
        seen = seen.saturating_add(1);
    });
    let want = if forward { Want::Reject } else { Want::Free };
    (total > 0 && changed).then_some(("reference", want))
}

fn swapped(body: &mut Doc, a: &str, b: &str) -> bool {
    let (Some(first), Some(second)) = (body.get(a).cloned(), body.get(b).cloned()) else {
        return false;
    };
    first != second && body.set(a, second) && body.set(b, first)
}

fn rewritten(doc: &mut Doc, random: &mut Random) -> Made {
    let key = String::from(kind(doc));
    let want = match key.as_str() {
        "lam" | "forallE" => {
            if random.below(3) == 0 {
                let changed = swapped(doc.get_mut(&key)?, "type", "body");
                return changed.then_some(("binder parts", Want::Free));
            }
            let body = doc.remove(&key)?;
            let other = if key == "lam" { "forallE" } else { "lam" };
            doc.add(other, body);
            return Some(("other binder", Want::Free));
        }
        "app" => {
            let changed = swapped(doc.get_mut("app")?, "fn", "arg");
            return changed.then_some(("application parts", Want::Free));
        }
        "letE" => {
            let (a, b) = *random.pick(&[("type", "value"), ("value", "body"), ("type", "body")])?;
            return swapped(doc.get_mut("letE")?, a, b).then_some(("let parts", Want::Free));
        }
        "bvar" | "proj" => {
            let slot = if key == "bvar" {
                doc.get_mut("bvar")?
            } else {
                doc.get_mut("proj")?.get_mut("idx")?
            };
            let old = slot.number()?;
            let new = match random.below(3) {
                0 => old.saturating_add(1),
                1 => old.saturating_sub(1),
                _ => *random.pick(&WIDE)?,
            };
            *slot = Doc::Num(new);
            return (new != old).then_some(("index", Want::Free));
        }
        "max" | "imax" => {
            let body = doc.remove(&key)?;
            doc.add(if key == "max" { "imax" } else { "max" }, body);
            return Some(("level operator", Want::Free));
        }
        "succ" | "param" => {
            let id = doc.num(&key)?;
            let pair = Doc::List(vec![Doc::Num(0), Doc::Num(0)]);
            doc.remove(&key)?;
            if key == "succ" && random.below(2) == 0 {
                doc.add("max", pair);
            } else if key == "param" {
                doc.add("succ", Doc::Num(0));
            } else {
                doc.add("imax", Doc::List(vec![Doc::Num(id), Doc::Num(0)]));
            }
            return Some(("level shape", Want::Free));
        }
        "const" => {
            let args = doc.get_mut("const")?.get_mut("us")?.items_mut()?;
            if random.below(2) == 0 {
                args.pop()?;
            } else {
                args.push(Doc::Num(0));
            }
            return Some(("level arguments", Want::Free));
        }
        "natVal" => Doc::Text((*random.pick(&NUMERALS)?).into()),
        "strVal" => Doc::Text((*random.pick(&TEXTS)?).into()),
        "byteArrayVal" => Doc::Text((*random.pick(&BYTES)?).into()),
        _ => return None,
    };
    let changed = doc.get(&key) != Some(&want);
    doc.set(&key, want);
    changed.then_some(("literal", Want::Free))
}

pub fn mutate(graph: &mut Graph, decl: usize, random: &mut Random) -> Option<Mutant> {
    let roots = graph.lines.get(decl).map(super::graph::uses)?;
    let mut near: Vec<usize> = graph.below(roots).into_iter().collect();
    near.push(decl);
    let kinds: std::collections::BTreeSet<&str> = near
        .iter()
        .filter_map(|&at| graph.lines.get(at).map(kind))
        .collect();
    let wanted = String::from(*random.pick(&kinds.into_iter().collect::<Vec<_>>())?);
    near.retain(|&at| graph.lines.get(at).is_some_and(|doc| kind(doc) == wanted));
    let &at = random.pick(&near)?;
    let (op, want) = if random.below(2) == 0 {
        reference(graph, at, random)?
    } else {
        rewritten(graph.lines.get_mut(at)?, random)?
    };
    Some(Mutant {
        op,
        bytes: graph.render().into_bytes(),
        want,
    })
}
