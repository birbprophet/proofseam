use super::super::super::{Random, as_u64};
use super::super::Want;
use super::super::doc::{Doc, map};
use super::super::graph::{Graph, Space, declared};
use super::{Known, apply, binder, constant, header, itself, state};

pub(super) fn crossed(
    graph: &mut Graph,
    decl: usize,
    random: &mut Random,
) -> Option<(&'static str, Want)> {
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

pub(super) fn swapped_points(
    graph: &mut Graph,
    decl: usize,
    random: &mut Random,
) -> (&'static str, Want) {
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

pub(super) fn unfolded(graph: &mut Graph, random: &mut Random) -> Option<(&'static str, Want)> {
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

pub(super) fn subjects(graph: &mut Graph, random: &mut Random) -> Option<(&'static str, Want)> {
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
