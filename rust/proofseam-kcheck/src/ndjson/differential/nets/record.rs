use proofseam_kcheck_core::policy::STANDARD_AXIOMS;

use super::super::{ASSUMED, Random};
use super::doc::{Doc, map};
use super::graph::{Graph, Space, declared, id_of, kind};
use super::{Mutant, Want};

const VERSIONS: [&str; 10] = [
    "3.2.1",
    "3.0.0",
    "4.0.0",
    "3.2",
    "03.2.0",
    " 3.2.0",
    "3.2.0\0",
    "3.2.0 ",
    "",
    "3.\u{ff12}.0",
];
const COUNTS: [&str; 10] = [
    "numParams",
    "numIndices",
    "numNested",
    "numMotives",
    "numMinors",
    "numFields",
    "nfields",
    "cidx",
    "regular",
    "i",
];
const FLAGS: [&str; 8] = [
    "isRec",
    "isReflexive",
    "k",
    "isK",
    "isImpredicative",
    "hasProjections",
    "hasEta",
    "hasLargeElim",
];
const LISTS: [&str; 7] = [
    "levelParams",
    "all",
    "ctors",
    "types",
    "recs",
    "rules",
    "us",
];
const NAMES: [&str; 5] = ["name", "induct", "ctor", "typeName", "levelParams"];

type Made = Option<(&'static str, Want)>;

fn nth(
    doc: &mut Doc,
    random: &mut Random,
    hits: impl Fn(&str, &Doc) -> bool,
    edit: impl FnOnce(&mut Doc, &mut Random) -> bool,
) -> bool {
    let mut total = 0_usize;
    doc.each(&mut |key, value| total = total.saturating_add(usize::from(hits(key, value))));
    if total == 0 {
        return false;
    }
    let (wanted, mut seen) = (random.below(total), 0_usize);
    let (mut edit, mut changed) = (Some(edit), false);
    doc.each(&mut |key, value| {
        if hits(key, value) {
            if seen == wanted
                && let Some(edit) = edit.take()
            {
                changed = edit(value, random);
            }
            seen = seen.saturating_add(1);
        }
    });
    changed
}

fn version(graph: &mut Graph, text: &str) -> bool {
    let format = graph
        .lines
        .first_mut()
        .and_then(|doc| doc.get_mut("meta")?.get_mut("format"));
    format.is_some_and(|format| format.set("version", Doc::Text(text.into())))
}

fn retagged(graph: &mut Graph, decl: usize, random: &mut Random) -> Made {
    let valued = |at: &usize| {
        let doc = graph.lines.get(*at);
        doc.is_some_and(|doc| matches!(kind(doc), "def" | "thm" | "opaque"))
    };
    let choices: Vec<usize> = graph.decls().into_iter().filter(valued).collect();
    let decl = if valued(&decl) && random.below(3) == 0 {
        decl
    } else {
        *random.pick(&choices)?
    };
    let texts = graph.texts();
    let assumed = graph.lines.get(decl).is_some_and(|doc| {
        declared(doc).iter().any(|name| {
            let text = texts.get(name).map_or("", String::as_str);
            ASSUMED.contains(&text) || STANDARD_AXIOMS.contains(&text)
        })
    });
    let doc = graph.lines.get_mut(decl)?;
    let old = String::from(kind(doc));
    let targets = ["def", "thm", "opaque", "axiom"];
    let target = *random.pick(&targets)?;
    if old == target || !matches!(old.as_str(), "def" | "thm" | "opaque") {
        return None;
    }
    let mut body = doc.remove(&old)?;
    for key in ["hints", "safety", "isUnsafe"] {
        body.remove(key);
    }
    match target {
        "def" => {
            body.add("hints", Doc::Text("abbrev".into()));
            body.add("safety", Doc::Text("safe".into()));
        }
        "opaque" => body.add("isUnsafe", Doc::Flag(false)),
        "axiom" => {
            body.remove("value");
            body.remove("all");
            body.add("isUnsafe", Doc::Flag(false));
        }
        _ => {}
    }
    doc.add(target, body);
    Some(match target {
        "opaque" => ("opaque for a definition", Want::Free),
        "axiom" if !assumed => ("axiom for a definition", Want::Reject),
        _ => ("other declaration kind", Want::Free),
    })
}

fn moved(graph: &mut Graph, decl: usize, random: &mut Random) -> Made {
    let decls = graph.decls();
    match random.below(3) {
        0 => {
            let doc = graph.lines.get(decl)?.clone();
            let later: Vec<usize> = decls.into_iter().filter(|&at| at >= decl).collect();
            let at = random.pick(&later)?.saturating_add(1);
            graph.lines.insert(at, doc);
            Some(("declaration replayed", Want::Reject))
        }
        1 => {
            graph.lines.remove(decl);
            Some(("declaration dropped", Want::Free))
        }
        _ => {
            let &at = random.pick(&decls)?;
            if at == decl {
                return None;
            }
            let doc = graph.lines.remove(decl);
            graph.lines.insert(at, doc);
            Some(("declaration moved", Want::Free))
        }
    }
}

fn listed(doc: &mut Doc, random: &mut Random) -> Made {
    let hits = |key: &str, value: &Doc| LISTS.contains(&key) && !value.items().is_empty();
    let changed = nth(doc, random, hits, |value, random| {
        let Some(items) = value.items_mut() else {
            return false;
        };
        let at = random.below(items.len());
        match random.below(3) {
            0 => {
                items.remove(at);
            }
            1 => {
                if let Some(item) = items.get(at).cloned() {
                    items.insert(at, item);
                }
            }
            _ => {
                let other = random.below(items.len());
                if items.get(at) == items.get(other) {
                    return false;
                }
                items.swap(at, other);
            }
        }
        true
    });
    changed.then_some(("list", Want::Free))
}

fn fields(doc: &mut Doc, random: &mut Random) -> Made {
    let (choice, hits) = (random.below(3), |key: &str, value: &Doc| {
        key != "data" && key != "hints" && !value.fields().is_empty()
    });
    let changed = nth(doc, random, hits, |value, random| {
        let Some(fields) = value.fields_mut() else {
            return false;
        };
        let at = random.below(fields.len());
        match choice {
            0 => {
                fields.remove(at);
            }
            1 => {
                if let Some(field) = fields.get(at).cloned() {
                    fields.push(field);
                }
            }
            _ => fields.push(("extra".into(), Doc::Num(0))),
        }
        true
    });
    changed.then_some(("field", Want::Reject))
}

fn misnamed(graph: &mut Graph, decl: usize, random: &mut Random) -> Made {
    let texts = graph.texts();
    let ids: Vec<u64> = texts.keys().copied().filter(|&id| id != 0).collect();
    let mut ids = ids;
    ids.sort_unstable();
    let doc = graph.lines.get_mut(decl)?;
    if random.below(2) == 0
        && let Some(entry) = doc
            .get_mut("inductive")
            .and_then(|body| body.get_mut("recs")?.items_mut()?.first_mut())
    {
        let old = entry.num("name")?;
        let &new = random.pick(&ids)?;
        if texts.get(&old) == texts.get(&new) {
            return None;
        }
        entry.set("name", Doc::Num(new));
        return Some(("recursor name", Want::Reject));
    }
    let &new = random.pick(&ids)?;
    let hits = |key: &str, value: &Doc| NAMES.contains(&key) && value.number().is_some();
    let changed = nth(doc, random, hits, |value, _| {
        let changed = *value != Doc::Num(new);
        *value = Doc::Num(new);
        changed
    });
    changed.then_some(("name reference", Want::Free))
}

fn counted(doc: &mut Doc, random: &mut Random) -> Made {
    let hits = |key: &str, value: &Doc| COUNTS.contains(&key) && value.number().is_some();
    let changed = nth(doc, random, hits, |value, random| {
        let old = value.number().unwrap_or(0);
        let new = match random.below(5) {
            0 | 1 => old.saturating_add(1),
            2 | 3 => old.saturating_sub(1),
            _ => u64::from(u32::MAX),
        };
        *value = Doc::Num(new);
        new != old
    });
    changed.then_some(("count", Want::Free))
}

fn flagged(doc: &mut Doc, random: &mut Random) -> Made {
    let hits = |key: &str, _: &Doc| FLAGS.contains(&key);
    let changed = nth(doc, random, hits, |value, _| match value {
        Doc::Flag(flag) => {
            *flag = !*flag;
            true
        }
        _ => false,
    });
    changed.then_some(("flag", Want::Free))
}

fn endangered(doc: &mut Doc, random: &mut Random) -> Made {
    let hits = |key: &str, _: &Doc| matches!(key, "isUnsafe" | "safety");
    let changed = nth(doc, random, hits, |value, random| {
        *value = match value {
            Doc::Flag(_) => Doc::Flag(true),
            _ => Doc::Text(
                random
                    .pick(&["unsafe", "partial", "Safe", ""])
                    .copied()
                    .unwrap_or("unsafe")
                    .into(),
            ),
        };
        true
    });
    changed.then_some(("unsafe", Want::Reject))
}

fn skewed(graph: &mut Graph, random: &mut Random) -> Made {
    let records: Vec<usize> = (1..graph.lines.len())
        .filter(|&at| !graph.is_decl(at))
        .collect();
    let &at = random.pick(&records)?;
    if random.below(2) == 0 {
        let doc = graph.lines.get_mut(at)?;
        let (space, id) = id_of(doc)?;
        let new = match random.below(3) {
            0 => id.saturating_add(1),
            1 => id.wrapping_sub(1),
            _ => id.saturating_add(1 << 32),
        };
        doc.set(space.key(), Doc::Num(new));
        return Some(("record id", Want::Reject));
    }
    let doc = graph.lines.get(at)?.clone();
    graph.lines.insert(at, doc);
    Some(("record repeated", Want::Reject))
}

fn headers(graph: &mut Graph, random: &mut Random) -> Made {
    match random.below(5) {
        0 => {
            let text = *random.pick(&VERSIONS)?;
            version(graph, text).then_some(("unknown version", Want::Reject))
        }
        1 | 2 => {
            let other = if graph.is_v320() { "3.1.0" } else { "3.2.0" };
            version(graph, other).then_some(("other version", Want::Free))
        }
        3 => {
            let meta = graph.lines.first()?.clone();
            let at = random.below(graph.lines.len()).saturating_add(1);
            graph.lines.insert(at, meta);
            Some(("second header", Want::Reject))
        }
        _ => {
            graph.lines.remove(0);
            Some(("missing header", Want::Reject))
        }
    }
}

fn unnamed(graph: &mut Graph, random: &mut Random) -> Made {
    let names: Vec<usize> = (1..graph.lines.len())
        .filter(|&at| graph.lines.get(at).is_some_and(|doc| doc.has("in")))
        .collect();
    let &at = random.pick(&names)?;
    let (_, id) = graph.lines.get(at).and_then(id_of)?;
    let body = match random.below(4) {
        0 => map([("pre", Doc::Num(0)), ("str", Doc::Text(String::new()))]),
        1 => map([("pre", Doc::Num(id)), ("str", Doc::Text("x".into()))]),
        _ => {
            let doc = graph.lines.get_mut(at)?;
            let text = *random.pick(&["Nat", "a.b", "0", "\u{ab}\u{bb}", "\\0", "Eq"])?;
            let changed = doc
                .get_mut("str")
                .is_some_and(|body| body.set("str", Doc::Text(text.into())));
            return changed.then_some(("name text", Want::Free));
        }
    };
    *graph.lines.get_mut(at)? = map([(Space::Name.key(), Doc::Num(id)), ("str", body)]);
    Some(("impossible name", Want::Reject))
}

pub fn mutate(graph: &mut Graph, decl: usize, random: &mut Random) -> Option<Mutant> {
    let decl = if random.below(2) == 0 {
        decl
    } else {
        *random.pick(&graph.decls())?
    };
    let (op, want) = match random.below(14) {
        0 | 1 => retagged(graph, decl, random)?,
        2 => moved(graph, decl, random)?,
        3 | 4 => listed(graph.lines.get_mut(decl)?, random)?,
        5 => fields(graph.lines.get_mut(decl)?, random)?,
        6 | 7 => misnamed(graph, decl, random)?,
        8 | 9 => counted(graph.lines.get_mut(decl)?, random)?,
        10 => flagged(graph.lines.get_mut(decl)?, random)?,
        11 => endangered(graph.lines.get_mut(decl)?, random)?,
        12 => match random.below(2) {
            0 => skewed(graph, random)?,
            _ => unnamed(graph, random)?,
        },
        _ => headers(graph, random)?,
    };
    Some(Mutant {
        op,
        bytes: graph.render().into_bytes(),
        want,
    })
}
