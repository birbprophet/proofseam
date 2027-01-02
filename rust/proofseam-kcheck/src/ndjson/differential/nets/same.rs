use std::collections::BTreeSet;

use super::super::Random;
use super::doc::{Doc, Style, map};
use super::graph::{Graph, Space, declared, id_of, kind, refs};
use super::{Mutant, Want, redirect, spots};

const INFO: [&str; 4] = ["default", "implicit", "strictImplicit", "instImplicit"];

fn binders(graph: &mut Graph, random: &mut Random) -> bool {
    let (mut names, mut changed) = (1_usize, false);
    for doc in &mut graph.lines {
        names = names.saturating_add(usize::from(doc.has("in")));
        for key in ["lam", "forallE", "letE"] {
            let Some(body) = doc.get_mut(key).filter(|_| random.below(2) == 0) else {
                continue;
            };
            let name = super::super::as_u64(random.below(names));
            changed |= body.set("name", Doc::Num(name));
            let info = random.pick(&INFO).copied().unwrap_or("default");
            body.set("binderInfo", Doc::Text(info.into()));
            body.set("nondep", Doc::Flag(random.below(2) == 0));
        }
    }
    changed
}

fn renamed(graph: &mut Graph, random: &mut Random) -> bool {
    let texts = graph.texts();
    let mut fixed = BTreeSet::from([String::from("rec")]);
    let mut heads = BTreeSet::new();
    for at in graph.decls() {
        let special = graph.special(at, &texts);
        let Some(doc) = graph.lines.get(at) else {
            continue;
        };
        for name in declared(doc) {
            let text = texts.get(&name).map_or("", String::as_str);
            let head = String::from(text.split('.').next().unwrap_or_default());
            if special { &mut fixed } else { &mut heads }.insert(head);
        }
    }
    let heads: Vec<&String> = heads.difference(&fixed).collect();
    let Some(&head) = random.pick(&heads) else {
        return false;
    };
    for doc in &mut graph.lines {
        if let Some(body) = doc.get_mut("str")
            && body.num("pre") == Some(0)
            && body.get("str") == Some(&Doc::Text(head.clone()))
        {
            return body.set("str", Doc::Text(format!("{head}\u{3b1}.\\\"\u{1f600}")));
        }
    }
    false
}

fn annotated(graph: &mut Graph, random: &mut Random) -> bool {
    let Some(spot) = random.pick(&spots(graph, |_| true)).copied() else {
        return false;
    };
    let mut at = spot.parent;
    let note = map([
        (
            "data",
            map([("noise", Doc::Flag(true)), ("k", Doc::Num(7))]),
        ),
        ("expr", Doc::Num(spot.child)),
    ]);
    let id = graph.expr(&mut at, "mdata", note);
    redirect(graph, at, spot, id)
}

fn doubled(graph: &mut Graph, random: &mut Random) -> bool {
    let Some(spot) = random.pick(&spots(graph, |_| true)).copied() else {
        return false;
    };
    let index = graph.index();
    let Some(doc) = index
        .get(&(Space::Expr, spot.child))
        .and_then(|&at| graph.lines.get(at))
    else {
        return false;
    };
    let (key, Some(body)) = (String::from(kind(doc)), doc.get(kind(doc)).cloned()) else {
        return false;
    };
    let mut at = spot.parent;
    let id = graph.expr(&mut at, &key, body);
    redirect(graph, at, spot, id)
}

fn wrapped(graph: &mut Graph, random: &mut Random, beta: bool) -> bool {
    let texts = graph.texts();
    let decls: Vec<usize> = graph
        .decls()
        .into_iter()
        .filter(|&at| {
            let valued = graph
                .lines
                .get(at)
                .is_some_and(|doc| matches!(kind(doc), "def" | "thm" | "opaque"));
            valued && !graph.special(at, &texts)
        })
        .collect();
    let Some(&decl) = random.pick(&decls) else {
        return false;
    };
    let Some(value) = graph
        .lines
        .get(decl)
        .and_then(|doc| doc.get(kind(doc)))
        .and_then(|body| body.num("value"))
    else {
        return false;
    };
    let mut at = decl;
    let one = graph.insert(&mut at, Space::Level, "succ", Doc::Num(0));
    let prop = graph.expr(&mut at, "sort", Doc::Num(0));
    let sort = graph.expr(&mut at, "sort", Doc::Num(one));
    let whole = if beta {
        let function = graph.expr(
            &mut at,
            "lam",
            map([
                ("name", Doc::Num(0)),
                ("type", Doc::Num(sort)),
                ("body", Doc::Num(value)),
                ("binderInfo", Doc::Text("default".into())),
            ]),
        );
        graph.expr(
            &mut at,
            "app",
            map([("fn", Doc::Num(function)), ("arg", Doc::Num(prop))]),
        )
    } else {
        graph.expr(
            &mut at,
            "letE",
            map([
                ("name", Doc::Num(0)),
                ("type", Doc::Num(sort)),
                ("value", Doc::Num(prop)),
                ("body", Doc::Num(value)),
                ("nondep", Doc::Flag(false)),
            ]),
        )
    };
    graph
        .lines
        .get_mut(at)
        .and_then(|doc| doc.fields_mut()?.first_mut())
        .is_some_and(|(_, body)| body.set("value", Doc::Num(whole)))
}

fn unused(graph: &mut Graph, random: &mut Random) -> bool {
    let mut at = random.below(graph.lines.len()).max(1);
    let name = graph.insert(
        &mut at,
        Space::Name,
        "str",
        map([("pre", Doc::Num(0)), ("str", Doc::Text("unseen".into()))]),
    );
    let level = graph.insert(&mut at, Space::Level, "param", Doc::Num(name));
    let var = graph.expr(&mut at, "bvar", Doc::Num(u64::from(u32::MAX >> 2)));
    let missing = map([
        ("name", Doc::Num(name)),
        ("us", Doc::List(vec![Doc::Num(level), Doc::Num(level)])),
    ]);
    let missing = graph.expr(&mut at, "const", missing);
    graph.expr(
        &mut at,
        "proj",
        map([
            ("typeName", Doc::Num(name)),
            ("idx", Doc::Num(9)),
            ("struct", Doc::Num(missing)),
        ]),
    );
    graph.expr(
        &mut at,
        "app",
        map([("fn", Doc::Num(var)), ("arg", Doc::Num(missing))]),
    );
    true
}

fn hinted(graph: &mut Graph, random: &mut Random) -> bool {
    let mut changed = false;
    for doc in &mut graph.lines {
        let Some(body) = doc.get_mut("def") else {
            continue;
        };
        let hints = match random.below(4) {
            0 => Doc::Text("abbrev".into()),
            1 => Doc::Text("opaque".into()),
            _ => map([(
                "regular",
                Doc::Num(super::super::as_u64(random.below(1 << 20))),
            )]),
        };
        changed |= body.set("hints", hints);
    }
    changed
}

fn levels(graph: &mut Graph) -> bool {
    let Some(at) = graph
        .lines
        .iter()
        .position(|doc| doc.has("il") && doc.has("succ"))
    else {
        return false;
    };
    let Some((_, id)) = graph.lines.get(at).and_then(id_of) else {
        return false;
    };
    let mut next = at.saturating_add(1);
    let pair = Doc::List(vec![Doc::Num(id), Doc::Num(id)]);
    let both = graph.insert(&mut next, Space::Level, "max", pair);
    for doc in graph.lines.iter_mut().skip(next) {
        if doc.has("sort") {
            refs(doc, &mut |_, level| {
                if *level == id {
                    *level = both;
                }
            });
        }
    }
    true
}

fn styled(graph: &Graph, random: &mut Random) -> Vec<u8> {
    let style = Style {
        spaces: random.below(2) == 0,
        escapes: random.below(2) == 0,
        shuffled: random.below(3) != 0,
    };
    let end = *random
        .pick(&["\n", "\r\n", "\n\n", " \n\t\n"])
        .unwrap_or(&"\n");
    let lines: Vec<String> = graph
        .lines
        .iter()
        .map(|doc| doc.styled(style, random))
        .collect();
    lines.join(end).into_bytes()
}

pub fn mutate(graph: &mut Graph, random: &mut Random) -> Option<Mutant> {
    let (op, done) = match random.below(12) {
        0 => ("binder names", binders(graph, random)),
        1 => ("constant names", renamed(graph, random)),
        2 => ("metadata", annotated(graph, random)),
        3 => ("duplicate expression", doubled(graph, random)),
        4 => ("beta redex", wrapped(graph, random, true)),
        5 => ("let redex", wrapped(graph, random, false)),
        6 => ("unused records", unused(graph, random)),
        7 => ("reducibility hints", hinted(graph, random)),
        8 => ("equal levels", levels(graph)),
        9 => {
            graph.shuffle(random);
            ("record order", true)
        }
        10 => {
            binders(graph, random);
            renamed(graph, random);
            annotated(graph, random);
            graph.shuffle(random);
            ("everything", true)
        }
        _ => {
            return Some(Mutant {
                op: "layout",
                bytes: styled(graph, random),
                want: Want::Accept,
            });
        }
    };
    graph.settle();
    done.then(|| Mutant {
        op,
        bytes: graph.render().into_bytes(),
        want: Want::Accept,
    })
}
