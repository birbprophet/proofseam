use std::collections::HashMap;

use super::super::{Random, as_u64};
use super::doc::{Doc, map};
use super::graph::{Graph, Space, declared, id_of, kind, refs, uses};
use super::{Mutant, Spot, Want, redirect, spots};

type Made = Option<(u64, &'static str, Want)>;

struct Known {
    places: HashMap<(Space, u64), usize>,
    owners: HashMap<u64, usize>,
    texts: HashMap<u64, String>,
    loose: HashMap<u64, u64>,
}

impl Known {
    fn of(graph: &Graph) -> Self {
        let mut owners = HashMap::new();
        for at in graph.decls() {
            if let Some(doc) = graph.lines.get(at) {
                owners.extend(declared(doc).into_iter().map(|name| (name, at)));
            }
        }
        Self {
            places: graph.index(),
            owners,
            texts: graph.texts(),
            loose: loose(graph),
        }
    }

    fn expr<'g>(&self, graph: &'g Graph, id: u64) -> Option<&'g Doc> {
        graph.lines.get(*self.places.get(&(Space::Expr, id))?)
    }

    fn named(&self, text: &str) -> Option<u64> {
        let mut names = self.texts.iter();
        names.find_map(|(&id, found)| (found == text).then_some(id))
    }

    fn closed(&self, id: u64) -> bool {
        self.loose.get(&id) == Some(&0)
    }
}

fn loose(graph: &Graph) -> HashMap<u64, u64> {
    let mut found: HashMap<u64, u64> = HashMap::new();
    for doc in &graph.lines {
        let Some((Space::Expr, id)) = id_of(doc) else {
            continue;
        };
        let (key, mut most) = (kind(doc), 0);
        if key == "bvar" {
            most = doc.num("bvar").unwrap_or(0).saturating_add(1);
        } else if let Some(body) = doc.get(key) {
            for (name, child) in body.fields() {
                if Space::of(name) != Some(Space::Expr) {
                    continue;
                }
                let inner = child.number().and_then(|id| found.get(&id)).copied();
                let bound = u64::from(name == "body");
                most = most.max(inner.unwrap_or(0).saturating_sub(bound));
            }
        }
        found.insert(id, most);
    }
    found
}

fn simple<'g>(graph: &'g Graph, known: &Known, id: u64) -> Option<(u64, &'g Doc)> {
    let body = known.expr(graph, id)?.get("const")?;
    let name = body.num("name")?;
    let plain = body.get("us")?.items().is_empty();
    let decl = graph.lines.get(*known.owners.get(&name)?)?;
    plain.then_some((name, decl))
}

fn binder(name: u64, ty: u64, body: u64) -> Doc {
    map([
        ("name", Doc::Num(name)),
        ("type", Doc::Num(ty)),
        ("body", Doc::Num(body)),
        ("binderInfo", Doc::Text("default".into())),
    ])
}

fn apply(graph: &mut Graph, at: &mut usize, function: u64, arg: u64) -> u64 {
    let pair = map([("fn", Doc::Num(function)), ("arg", Doc::Num(arg))]);
    graph.expr(at, "app", pair)
}

fn constant(graph: &mut Graph, at: &mut usize, name: u64) -> u64 {
    let body = map([("name", Doc::Num(name)), ("us", Doc::List(Vec::new()))]);
    graph.expr(at, "const", body)
}

fn eta(graph: &mut Graph, known: &Known, at: &mut usize, id: u64, random: &mut Random) -> Made {
    let (_, decl) = simple(graph, known, id)?;
    let ty = decl.get(kind(decl))?.num("type")?;
    let domain = known.expr(graph, ty)?.get("forallE")?.num("type")?;
    let miss = random.below(6);
    let var = graph.expr(at, "bvar", Doc::Num(u64::from(miss == 0)));
    let body = apply(graph, at, id, var);
    let domain = if miss == 1 {
        graph.expr(at, "sort", Doc::Num(0))
    } else {
        domain
    };
    let whole = graph.expr(at, "lam", binder(0, domain, body));
    Some(if miss < 2 {
        (whole, "eta near miss", Want::Free)
    } else {
        (whole, "eta", Want::Accept)
    })
}

fn delta(graph: &Graph, known: &Known, id: u64) -> Made {
    let (_, decl) = simple(graph, known, id)?;
    let key = kind(decl);
    let value = decl.get(key)?.num("value")?;
    match key {
        "def" => Some((value, "delta", Want::Accept)),
        "thm" => Some((value, "proof for a theorem", Want::Accept)),
        "opaque" => Some((value, "unfolded opaque", Want::Free)),
        _ => None,
    }
}

fn redex(graph: &mut Graph, known: &Known, at: &mut usize, id: u64, random: &mut Random) -> Made {
    if !known.closed(id) {
        return None;
    }
    let one = graph.insert(at, Space::Level, "succ", Doc::Num(0));
    let prop = graph.expr(at, "sort", Doc::Num(0));
    let sort = graph.expr(at, "sort", Doc::Num(one));
    let miss = random.below(6) == 0;
    let domain = if miss { prop } else { sort };
    let want = if miss { Want::Reject } else { Want::Accept };
    if random.below(2) == 0 {
        let function = graph.expr(at, "lam", binder(0, domain, id));
        return Some((apply(graph, at, function, prop), "beta", want));
    }
    let body = map([
        ("name", Doc::Num(0)),
        ("type", Doc::Num(domain)),
        ("value", Doc::Num(prop)),
        ("body", Doc::Num(id)),
        ("nondep", Doc::Flag(false)),
    ]);
    Some((graph.expr(at, "letE", body), "zeta", want))
}

fn numeral(graph: &mut Graph, known: &Known, at: &mut usize, id: u64, random: &mut Random) -> Made {
    let Some(Doc::Text(digits)) = known.expr(graph, id)?.get("natVal") else {
        return None;
    };
    let value: u64 = digits.parse().ok()?;
    let miss = random.below(6) == 0;
    let want = if miss { Want::Free } else { Want::Accept };
    let Some(before) = value.checked_sub(u64::from(!miss)) else {
        let zero = constant(graph, at, known.named("Nat.zero")?);
        return Some((zero, "zero constructor", Want::Accept));
    };
    let succ = constant(graph, at, known.named("Nat.succ")?);
    let inner = graph.expr(at, "natVal", Doc::Text(before.to_string()));
    Some((
        apply(graph, at, succ, inner),
        "successor of a literal",
        want,
    ))
}

fn structure(
    graph: &mut Graph,
    known: &Known,
    at: &mut usize,
    id: u64,
    random: &mut Random,
) -> Made {
    let (_, decl) = simple(graph, known, id)?;
    let ty = decl.get(kind(decl))?.num("type")?;
    let (family, owner) = simple(graph, known, ty)?;
    let block = owner.get("inductive")?;
    let [shape] = block.get("types")?.items() else {
        return None;
    };
    let [ctor] = block.get("ctors")?.items() else {
        return None;
    };
    if shape.num("numParams")? != 0 || shape.num("numIndices")? != 0 {
        return None;
    }
    let (fields, name) = (ctor.num("numFields")?, ctor.num("name")?);
    let skip = random.below(6) == 0;
    let mut whole = constant(graph, at, name);
    for idx in 0..fields {
        let idx = if skip { 0 } else { idx };
        let field = graph.expr(
            at,
            "proj",
            map([
                ("typeName", Doc::Num(family)),
                ("idx", Doc::Num(idx)),
                ("struct", Doc::Num(id)),
            ]),
        );
        whole = apply(graph, at, whole, field);
    }
    Some((whole, "structure eta", Want::Free))
}

fn permuted(graph: &mut Graph, known: &Known, at: &mut usize, id: u64) -> Made {
    let outer = known.expr(graph, id)?.get("app")?;
    let (inner, last) = (outer.num("fn")?, outer.num("arg")?);
    let inner = known.expr(graph, inner)?.get("app")?;
    let (head, first) = (inner.num("fn")?, inner.num("arg")?);
    let mut base = head;
    while let Some(body) = known.expr(graph, base)?.get("app") {
        base = body.num("fn")?;
    }
    let name = known.expr(graph, base)?.get("const")?.num("name")?;
    let text = known.texts.get(&name)?;
    let label = if text.starts_with("Quot") {
        "quotient arguments"
    } else if text.rsplit('.').next() == Some("rec") {
        "recursor arguments"
    } else {
        return None;
    };
    let swapped = apply(graph, at, head, last);
    Some((apply(graph, at, swapped, first), label, Want::Free))
}

fn other(graph: &Graph, known: &Known, id: u64, random: &mut Random) -> Made {
    let doc = known.expr(graph, id)?;
    let same: Vec<u64> = graph
        .lines
        .iter()
        .take(*known.places.get(&(Space::Expr, id))?)
        .filter(|other| kind(other) == kind(doc))
        .filter_map(|other| other.num("ie"))
        .collect();
    let &found = random.pick(&same)?;
    Some((found, "unrelated term", Want::Free))
}

#[derive(Clone, Copy)]
enum Rule {
    Eta,
    Delta,
    Numeral,
    Structure,
    Permuted,
    Redex,
    Other,
}

const RULES: [Rule; 7] = [
    Rule::Eta,
    Rule::Delta,
    Rule::Numeral,
    Rule::Structure,
    Rule::Permuted,
    Rule::Redex,
    Rule::Other,
];

impl Rule {
    fn apply(
        self,
        graph: &mut Graph,
        known: &Known,
        at: &mut usize,
        id: u64,
        random: &mut Random,
    ) -> Made {
        match self {
            Self::Eta => eta(graph, known, at, id, random),
            Self::Delta => delta(graph, known, id),
            Self::Numeral => numeral(graph, known, at, id, random),
            Self::Structure => structure(graph, known, at, id, random),
            Self::Permuted => permuted(graph, known, at, id),
            Self::Redex => redex(graph, known, at, id, random),
            Self::Other => other(graph, known, id, random),
        }
    }
}

fn shuffled<T>(mut items: Vec<T>, random: &mut Random) -> Vec<T> {
    for at in 1..items.len() {
        items.swap(at, random.below(at.saturating_add(1)));
    }
    items
}

fn variant(
    graph: &mut Graph,
    known: &Known,
    at: &mut usize,
    targets: Vec<u64>,
    random: &mut Random,
) -> Option<(u64, u64, &'static str, Want)> {
    let &rule = random.pick(&RULES)?;
    let targets = shuffled(targets, random);
    targets.into_iter().find_map(|target| {
        let (new, op, want) = rule.apply(graph, known, at, target, random)?;
        Some((target, new, op, want))
    })
}

fn rebuilt(graph: &mut Graph, at: &mut usize, root: u64, target: u64, new: u64) -> u64 {
    let mut moved = HashMap::from([(target, new)]);
    for line in graph.below([(Space::Expr, root)]) {
        let Some(doc) = graph.lines.get(line) else {
            continue;
        };
        let Some((Space::Expr, id)) = id_of(doc) else {
            continue;
        };
        let touched = uses(doc)
            .iter()
            .any(|&(space, id)| space == Space::Expr && moved.contains_key(&id));
        if id == target || !touched {
            continue;
        }
        let (mut copy, key) = (doc.clone(), String::from(kind(doc)));
        refs(&mut copy, &mut |space, id| {
            if space == Space::Expr
                && let Some(&new) = moved.get(id)
            {
                *id = new;
            }
        });
        if let Some(body) = copy.remove(&key) {
            moved.insert(id, graph.expr(at, &key, body));
        }
    }
    moved.get(&root).copied().unwrap_or(root)
}

fn claimed(graph: &mut Graph, decl: usize, random: &mut Random) -> Option<(&'static str, Want)> {
    let doc = graph.lines.get(decl)?;
    if !matches!(kind(doc), "def" | "thm" | "opaque") {
        return None;
    }
    let body = doc.get(kind(doc))?.clone();
    let (name, root) = (body.num("name")?, body.num("type")?);
    let params = body.get("levelParams")?.clone();
    let inside: Vec<u64> = graph
        .below([(Space::Expr, root)])
        .into_iter()
        .filter_map(|line| graph.lines.get(line)?.num("ie"))
        .collect();
    let known = Known::of(graph);
    let mut at = decl.saturating_add(1);
    let (target, new, op, want) = variant(graph, &known, &mut at, inside, random)?;
    let ty = rebuilt(graph, &mut at, root, target, new);
    let value = itself(graph, &mut at, name, &params);
    state(graph, at, params, ty, value);
    Some((op, want))
}

fn itself(graph: &mut Graph, at: &mut usize, name: u64, params: &Doc) -> u64 {
    let mut levels = Vec::new();
    for param in params.items() {
        let level = graph.insert(at, Space::Level, "param", param.clone());
        levels.push(Doc::Num(level));
    }
    let body = map([("name", Doc::Num(name)), ("us", Doc::List(levels))]);
    graph.expr(at, "const", body)
}

fn state(graph: &mut Graph, mut at: usize, params: Doc, ty: u64, value: u64) {
    let claim = graph.insert(
        &mut at,
        Space::Name,
        "str",
        map([("pre", Doc::Num(0)), ("str", Doc::Text("claimed".into()))]),
    );
    let body = map([
        ("name", Doc::Num(claim)),
        ("levelParams", params),
        ("type", Doc::Num(ty)),
        ("value", Doc::Num(value)),
        ("isUnsafe", Doc::Flag(false)),
        ("all", Doc::List(vec![Doc::Num(claim)])),
    ]);
    graph.lines.insert(at, map([("opaque", body)]));
}

fn header(graph: &Graph, decl: usize) -> Option<(Doc, u64, Option<u64>)> {
    let doc = graph.lines.get(decl)?;
    let body = doc.get(kind(doc))?;
    let params = body.get("levelParams")?.clone();
    Some((params, body.num("type")?, body.num("value")))
}

fn crossed(graph: &mut Graph, decl: usize, random: &mut Random) -> Option<(&'static str, Want)> {
    let (params, root, value) = header(graph, decl)?;
    let known = Known::of(graph);
    let roots = [Some(root), value].into_iter().flatten();
    let families: Vec<(u64, u64)> = graph
        .below(roots.map(|id| (Space::Expr, id)))
        .into_iter()
        .filter_map(|line| {
            let doc = graph.lines.get(line)?;
            let body = doc.get("forallE")?;
            let (domain, inner) = (body.num("type")?, body.num("body")?);
            let open = known.closed(doc.num("ie")?) && !known.closed(inner);
            open.then_some((domain, inner))
        })
        .collect();
    let &(domain, inner) = random.pick(&families)?;
    let mut at = decl.saturating_add(1);
    let at = &mut at;
    let family = graph.expr(at, "lam", binder(0, domain, inner));
    let vars = [0, 1, 2, 3].map(|idx| graph.expr(at, "bvar", Doc::Num(idx)));
    let [zero, one, two, three] = vars;
    let [near, outer, deep] = [one, two, three].map(|var| apply(graph, at, family, var));
    let honest = random.below(3) == 0;
    let goal = if honest { outer } else { near };
    let mut pi = |graph: &mut Graph, ty, body| graph.expr(at, "forallE", binder(0, ty, body));
    let goal = pi(graph, near, goal);
    let goal = pi(graph, domain, goal);
    let goal = pi(graph, domain, goal);
    let same = pi(graph, outer, deep);
    let mut lam = |graph: &mut Graph, ty, body| graph.expr(at, "lam", binder(0, ty, body));
    let (identity, keep) = (lam(graph, outer, zero), lam(graph, same, one));
    let warm = apply(graph, at, keep, identity);
    let mut lam = |graph: &mut Graph, ty, body| graph.expr(at, "lam", binder(0, ty, body));
    let proof = lam(graph, near, warm);
    let proof = lam(graph, domain, proof);
    let proof = lam(graph, domain, proof);
    state(graph, *at, params, goal, proof);
    Some(if honest {
        ("same captures", Want::Accept)
    } else {
        ("crossed captures", Want::Free)
    })
}

struct Scene<'g> {
    graph: &'g mut Graph,
    at: usize,
    depth: u64,
}

impl Scene<'_> {
    fn var(&mut self, level: u64) -> u64 {
        let idx = self.depth.saturating_sub(level).saturating_sub(1);
        self.graph.expr(&mut self.at, "bvar", Doc::Num(idx))
    }

    fn call(&mut self, head: u64, levels: &[u64]) -> u64 {
        levels.iter().fold(head, |head, &level| {
            let arg = self.var(level);
            apply(self.graph, &mut self.at, head, arg)
        })
    }

    fn close(&mut self, key: &str, domains: &[u64], body: u64) -> u64 {
        domains.iter().rev().fold(body, |body, &ty| {
            self.depth = self.depth.saturating_sub(1);
            self.graph.expr(&mut self.at, key, binder(0, ty, body))
        })
    }

    fn open(&mut self, domains: &mut Vec<u64>, ty: u64) {
        domains.push(ty);
        self.depth = self.depth.saturating_add(1);
    }

    fn family(&mut self, inputs: &[u64], result: u64) -> u64 {
        let mut domains = Vec::new();
        for &level in inputs {
            let ty = self.var(level);
            self.open(&mut domains, ty);
        }
        self.close("forallE", &domains, result)
    }

    fn context(&mut self, points: &[u64]) -> Vec<u64> {
        let (graph, at) = (&mut *self.graph, &mut self.at);
        let one = graph.insert(at, Space::Level, "succ", Doc::Num(0));
        let prop = graph.expr(at, "sort", Doc::Num(0));
        let sort = graph.expr(at, "sort", Doc::Num(one));
        let mut domains = Vec::new();
        self.open(&mut domains, prop);
        self.open(&mut domains, sort);
        for inputs in [&[1, 1][..], &[0]] {
            let relation = self.family(inputs, prop);
            self.open(&mut domains, relation);
        }
        for &level in points {
            let ty = self.var(level);
            self.open(&mut domains, ty);
        }
        domains
    }
}

fn swapped_points(graph: &mut Graph, decl: usize, random: &mut Random) -> (&'static str, Want) {
    let mut scene = Scene {
        graph,
        at: decl.saturating_add(1),
        depth: 0,
    };
    let (domains, mut steps) = (scene.context(&[0, 1, 1]), Vec::new());
    for at in 0..random.below(3).saturating_add(3) {
        let head = scene.var(if at == 0 { 3 } else { 2 });
        let step = scene.call(head, if at == 0 { &[4] } else { &[5, 6] });
        scene.open(&mut steps, step);
    }
    let last = scene.var(0);
    let body = scene.close("forallE", &steps, last);
    let family = scene.close("lam", &domains, body);
    let domains = scene.context(&[0, 0, 1, 1]);
    let start = scene.call(family, &[0, 1, 2, 3, 4, 6, 7]);
    scene.depth = scene.depth.saturating_add(1);
    let equal = scene.call(family, &[0, 1, 2, 3, 5, 6, 7]);
    let honest = random.below(2) == 0;
    let goal = if honest {
        equal
    } else {
        scene.call(family, &[0, 1, 2, 3, 5, 7, 6])
    };
    let ty = scene.close("forallE", &[start], goal);
    let ty = scene.close("forallE", &domains, ty);
    scene.depth = 9;
    let given = scene.var(8);
    scene.depth = 10;
    let kept = scene.var(8);
    let keep = scene.close("lam", &[equal], kept);
    let value = apply(scene.graph, &mut scene.at, keep, given);
    let value = scene.close("lam", &[start], value);
    let value = scene.close("lam", &domains, value);
    let at = scene.at;
    state(graph, at, Doc::List(Vec::new()), ty, value);
    if honest {
        ("swapped proofs", Want::Accept)
    } else {
        ("swapped points", Want::Reject)
    }
}

fn sealed(graph: &mut Graph, decl: usize) -> Option<()> {
    let doc = graph.lines.get_mut(decl)?;
    let mut body = doc.remove("def")?;
    body.remove("hints");
    body.remove("safety");
    body.add("isUnsafe", Doc::Flag(false));
    doc.add("opaque", body);
    Some(())
}

fn unfolded(graph: &mut Graph, random: &mut Random) -> Option<(&'static str, Want)> {
    let decls = graph.decls().into_iter().filter(|&at| {
        header(graph, at)
            .is_some_and(|(params, _, value)| params.items().is_empty() && value.is_some())
    });
    let decls: Vec<usize> = decls.collect();
    let &decl = random.pick(&decls)?;
    if random.below(2) == 0 {
        sealed(graph, decl)?;
    }
    let (_, ty, value) = header(graph, decl)?;
    let hidden = graph.lines.get(decl)?.has("opaque");
    let name = graph.lines.get(decl).map(declared)?.first().copied()?;
    let mut at = graph.lines.len();
    let at = &mut at;
    let prop = graph.expr(at, "sort", Doc::Num(0));
    let [zero, one] = [0, 1].map(|idx| graph.expr(at, "bvar", Doc::Num(idx)));
    let own = constant(graph, at, name);
    let predicate = graph.expr(at, "forallE", binder(0, ty, prop));
    let (held, goal) = (apply(graph, at, zero, own), apply(graph, at, one, value?));
    let goal = graph.expr(at, "forallE", binder(0, held, goal));
    let goal = graph.expr(at, "forallE", binder(0, predicate, goal));
    let proof = graph.expr(at, "lam", binder(0, held, zero));
    let proof = graph.expr(at, "lam", binder(0, predicate, proof));
    state(graph, *at, Doc::List(Vec::new()), goal, proof);
    Some(if hidden {
        ("hidden value", Want::Free)
    } else {
        ("visible value", Want::Accept)
    })
}

struct Record {
    name: u64,
    params: Doc,
    shared: usize,
    domains: Vec<u64>,
}

fn records(graph: &Graph, known: &Known) -> Vec<Record> {
    let blocks = graph.lines.iter().filter_map(|doc| doc.get("inductive"));
    let found = blocks.filter_map(|block| {
        let ([shape], [ctor]) = (block.get("types")?.items(), block.get("ctors")?.items()) else {
            return None;
        };
        if shape.num("numIndices")? != 0 || ctor.num("numFields")? < 2 {
            return None;
        }
        let (mut domains, mut ty) = (Vec::new(), ctor.num("type")?);
        while let Some(body) = known.expr(graph, ty)?.get("forallE") {
            domains.push(body.num("type")?);
            ty = body.num("body")?;
        }
        Some(Record {
            name: shape.num("name")?,
            params: shape.get("levelParams")?.clone(),
            shared: usize::try_from(shape.num("numParams")?).ok()?,
            domains,
        })
    });
    found.collect()
}

fn subjects(graph: &mut Graph, random: &mut Random) -> Option<(&'static str, Want)> {
    let found = records(graph, &Known::of(graph));
    let record = random.pick(&found)?;
    let (inputs, fields) = record.domains.split_at_checked(record.shared)?;
    let idx = random.below(fields.len());
    let (&field, before) = (fields.get(idx)?, fields.get(..idx)?);
    let (at, shared) = (graph.lines.len(), as_u64(record.shared));
    let mut scene = Scene {
        graph,
        at,
        depth: 0,
    };
    let all: Vec<u64> = (0..shared).collect();
    let family = scene.close("lam", before, field);
    let family = scene.close("lam", inputs, family);
    let own = itself(scene.graph, &mut scene.at, record.name, &record.params);
    scene.depth = shared;
    let first = scene.call(own, &all);
    scene.depth = shared.saturating_add(1);
    let second = scene.call(own, &all);
    let open = shared.saturating_add(2);
    let mut typed = |subject: u64, depth: u64| {
        scene.depth = depth;
        let mut ty = scene.call(family, &all);
        for at in 0..=idx {
            let subject = scene.var(subject);
            let body = map([
                ("typeName", Doc::Num(record.name)),
                ("idx", Doc::Num(as_u64(at))),
                ("struct", Doc::Num(subject)),
            ]);
            let field = scene.graph.expr(&mut scene.at, "proj", body);
            if at == idx {
                return (ty, field);
            }
            ty = apply(scene.graph, &mut scene.at, ty, field);
        }
        (ty, ty)
    };
    let honest = random.below(2) == 0;
    let (known, warm) = typed(shared, open);
    let (goal, _) = typed(shared.saturating_add(u64::from(honest)), open);
    let (_, value) = typed(shared.saturating_add(1), open.saturating_add(1));
    let keep = scene.close("lam", &[known], value);
    let value = apply(scene.graph, &mut scene.at, keep, warm);
    let domains = [inputs, &[first, second]].concat();
    let ty = scene.close("forallE", &domains, goal);
    let value = scene.close("lam", &domains, value);
    let at = scene.at;
    state(graph, at, record.params.clone(), ty, value);
    Some(if honest {
        ("projected subject", Want::Free)
    } else {
        ("other subject", Want::Free)
    })
}

fn twice(graph: &mut Graph, decl: usize, random: &mut Random) -> Option<(&'static str, Want)> {
    let (params, root, value) = header(graph, decl)?;
    let value = value?;
    let known = Known::of(graph);
    known.expr(graph, value)?.get("lam")?;
    let inside: Vec<u64> = graph
        .below([(Space::Expr, root)])
        .into_iter()
        .filter_map(|line| graph.lines.get(line)?.num("ie"))
        .collect();
    let mut at = decl.saturating_add(1);
    let at = &mut at;
    let (target, new, _, want) = variant(graph, &known, at, inside, random)?;
    let other = rebuilt(graph, at, root, target, new);
    let first = graph.expr(at, "bvar", Doc::Num(1));
    let keep = graph.expr(at, "lam", binder(0, other, first));
    let keep = graph.expr(at, "lam", binder(0, root, keep));
    let whole = apply(graph, at, keep, value);
    let whole = apply(graph, at, whole, value);
    state(graph, *at, params, root, whole);
    Some(("lambda against two goals", want))
}

fn replaced(graph: &mut Graph, decl: usize, random: &mut Random) -> Option<(&'static str, Want)> {
    let texts = graph.texts();
    let fixed = graph
        .decls()
        .into_iter()
        .filter(|&at| {
            let family = graph
                .lines
                .get(at)
                .is_some_and(|doc| kind(doc) == "inductive");
            family || graph.special(at, &texts)
        })
        .filter_map(|at| graph.lines.get(at))
        .flat_map(uses);
    let fixed = graph.below(fixed);
    let inside = graph.below(graph.lines.get(decl).map(uses)?);
    let places: Vec<Spot> = spots(graph, |at| inside.contains(&at) && !fixed.contains(&at));
    let (known, &rule) = (Known::of(graph), random.pick(&RULES)?);
    shuffled(places, random).into_iter().find_map(|spot| {
        let (before, mut at) = (graph.lines.len(), spot.parent);
        let (new, op, want) = rule.apply(graph, &known, &mut at, spot.child, random)?;
        let grown = graph.lines.len().saturating_sub(before);
        redirect(graph, spot.parent.saturating_add(grown), spot, new).then_some((op, want))
    })
}

pub fn mutate(graph: &mut Graph, decl: usize, random: &mut Random) -> Option<Mutant> {
    let (op, want) = match random.below(9) {
        8 => subjects(graph, random)?,
        7 => unfolded(graph, random)?,
        6 => swapped_points(graph, decl, random),
        0 | 1 => replaced(graph, decl, random)?,
        2 => crossed(graph, decl, random)?,
        3 => twice(graph, decl, random)?,
        _ => claimed(graph, decl, random)?,
    };
    graph.settle();
    Some(Mutant {
        op,
        bytes: graph.render().into_bytes(),
        want,
    })
}
