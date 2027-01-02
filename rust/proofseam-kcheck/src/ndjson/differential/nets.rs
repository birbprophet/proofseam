mod campaign;
mod convert;
mod doc;
mod graph;
mod judge;
mod record;
mod same;
mod term;
mod text;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use self::doc::Doc;
use self::graph::{Graph, Library, Space, kind, refs, uses};
use self::judge::judge;
use super::super::Pool;
use super::super::vectors::{FIXTURES, PROOF_MAJOR, RARE};
use super::{ALL, KEPT_ARENAS, Random, Result, Verdict, current, pooled, sweep};

const BITS: usize = 13;
const TRIES: usize = 64;
const PINNED: &str = "andMajorEta";
const MOST_LINES: usize = 2_500;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Want {
    Accept,
    Reject,
    Free,
}

struct Mutant {
    op: &'static str,
    bytes: Vec<u8>,
    want: Want,
}

#[derive(Clone, Copy, Debug)]
struct Spot {
    parent: usize,
    child: u64,
    nth: usize,
}

fn spots(graph: &Graph, chosen: impl Fn(usize) -> bool) -> Vec<Spot> {
    let mut found = Vec::new();
    for (parent, doc) in graph.lines.iter().enumerate().skip(1) {
        if graph.is_decl(parent) || !chosen(parent) {
            continue;
        }
        let refs = uses(doc).into_iter().enumerate();
        found.extend(
            refs.filter(|&(_, (space, _))| space == Space::Expr)
                .map(|(nth, (_, child))| Spot { parent, child, nth }),
        );
    }
    found
}

fn redirect(graph: &mut Graph, at: usize, spot: Spot, new: u64) -> bool {
    let (mut seen, mut done) = (0_usize, false);
    if let Some(doc) = graph.lines.get_mut(at) {
        refs(doc, &mut |_, id| {
            if seen == spot.nth && *id == spot.child {
                (*id, done) = (new, true);
            }
            seen = seen.saturating_add(1);
        });
    }
    done
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Feature {
    V310,
    V320,
    Definition,
    Theorem,
    Opaque,
    Quotient,
    Axiom,
    Inductive,
    Indexed,
    Mutual,
    Nested,
    Projection,
    Let,
    Numeral,
    Text,
}

const FEATURES: [Feature; 15] = [
    Feature::V310,
    Feature::V320,
    Feature::Definition,
    Feature::Theorem,
    Feature::Opaque,
    Feature::Quotient,
    Feature::Axiom,
    Feature::Inductive,
    Feature::Indexed,
    Feature::Mutual,
    Feature::Nested,
    Feature::Projection,
    Feature::Let,
    Feature::Numeral,
    Feature::Text,
];

fn shape(doc: &Doc) -> Vec<Feature> {
    let mut found = Vec::new();
    match kind(doc) {
        "def" => found.push(Feature::Definition),
        "thm" => found.push(Feature::Theorem),
        "opaque" => found.push(Feature::Opaque),
        "quot" => found.push(Feature::Quotient),
        "axiom" => found.push(Feature::Axiom),
        _ => {
            found.push(Feature::Inductive);
            let types = doc.get("inductive").and_then(|body| body.get("types"));
            let types = types.map_or(&[][..], Doc::items);
            let any = |key: &str| types.iter().any(|ty| ty.num(key).is_some_and(|n| n > 0));
            found.extend((types.len() > 1).then_some(Feature::Mutual));
            found.extend(any("numIndices").then_some(Feature::Indexed));
            found.extend(any("numNested").then_some(Feature::Nested));
        }
    }
    found
}

fn features(graph: &Graph, decl: usize) -> BTreeSet<Feature> {
    let Some(doc) = graph.lines.get(decl) else {
        return BTreeSet::new();
    };
    let mut found: BTreeSet<Feature> = shape(doc).into_iter().collect();
    found.insert(if graph.is_v320() {
        Feature::V320
    } else {
        Feature::V310
    });
    for at in graph.below(uses(doc)) {
        match graph.lines.get(at).map(kind) {
            Some("proj") => found.insert(Feature::Projection),
            Some("letE") => found.insert(Feature::Let),
            Some("natVal") => found.insert(Feature::Numeral),
            Some("strVal" | "byteArrayVal") => found.insert(Feature::Text),
            _ => false,
        };
    }
    let texts = graph.texts();
    let quotient = graph.consts(decl).iter().any(|name| {
        let text = texts.get(name).map_or("", String::as_str);
        matches!(text, "Quot.mk" | "Quot.lift" | "Quot.ind")
    });
    found.extend(quotient.then_some(Feature::Quotient));
    found
}

fn older(graph: &Graph) -> Option<Graph> {
    if !graph.is_v320() || graph.texts().values().any(|name| name == PINNED) {
        return None;
    }
    let mut graph = graph.clone();
    let format = graph
        .lines
        .first_mut()?
        .get_mut("meta")?
        .get_mut("format")?;
    format.set("version", Doc::Text("3.1.0".into()));
    for doc in &mut graph.lines {
        let Some(types) = doc
            .get_mut("inductive")
            .and_then(|body| body.get_mut("types")?.items_mut())
        else {
            continue;
        };
        for ty in types {
            for key in [
                "isImpredicative",
                "isK",
                "hasProjections",
                "hasEta",
                "hasLargeElim",
            ] {
                ty.remove(key);
            }
            ty.add("isReflexive", Doc::Flag(false));
        }
    }
    Some(graph)
}

struct Seed {
    label: String,
    graph: Graph,
    decl: usize,
    features: BTreeSet<Feature>,
}

#[derive(Default)]
struct Seeds {
    all: Vec<Seed>,
    by: BTreeMap<Feature, Vec<usize>>,
    refused: usize,
    skipped: Vec<String>,
    faults: Vec<String>,
    wide: usize,
}

impl Seeds {
    fn short(&self, feature: Feature, quota: usize) -> bool {
        self.by.get(&feature).map_or(0, Vec::len) < quota
    }

    fn offer(&mut self, label: &str, graph: Graph, quota: usize) {
        let Some(&decl) = graph.decls().last() else {
            return;
        };
        let features = features(&graph, decl);
        if !features.iter().any(|&feature| self.short(feature, quota)) {
            return;
        }
        let found = judge(graph.render().as_bytes(), &[0]);
        if let Err(err) = &found {
            self.faults.push(format!("honest {label}: {err}"));
        }
        if found != Ok(Some(true)) {
            self.refused = self.refused.saturating_add(1);
            return;
        }
        for &feature in &features {
            self.by.entry(feature).or_default().push(self.all.len());
        }
        self.all.push(Seed {
            label: format!("{label}#{}", self.all.len()),
            graph,
            decl,
            features,
        });
    }

    fn gather(
        &mut self,
        label: &str,
        text: &str,
        (quota, most): (usize, usize),
        random: &mut Random,
    ) -> Result<()> {
        let library = Library::open(text)?;
        let mut racks: BTreeMap<Feature, Vec<usize>> = BTreeMap::new();
        for &decl in &library.decls {
            for feature in shape(&library.kind_at(decl)?) {
                racks.entry(feature).or_default().push(decl);
            }
        }
        for _ in 0..quota.saturating_mul(TRIES) {
            let missing: Vec<Feature> = FEATURES
                .into_iter()
                .filter(|&feature| self.short(feature, quota))
                .collect();
            let Some(feature) = random.pick(&missing) else {
                break;
            };
            let rack = racks.get(feature).unwrap_or(&library.decls);
            let Some(&decl) = random.pick(rack) else {
                break;
            };
            let Some(graph) = library.carve(decl, most)? else {
                self.wide = self.wide.saturating_add(1);
                continue;
            };
            if let Some(old) = older(&graph) {
                self.offer(&format!("{label}@3.1.0"), old, quota);
            }
            self.offer(label, graph, quota);
        }
        Ok(())
    }

    fn draw(&self, random: &mut Random) -> Option<(Feature, &Seed)> {
        let known: Vec<Feature> = self.by.keys().copied().collect();
        let &feature = random.pick(&known)?;
        let &at = random.pick(self.by.get(&feature)?)?;
        Some((feature, self.all.get(at)?))
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Net {
    Same,
    Record,
    Term,
    Convert,
    Text,
}

const NETS: [Net; 5] = [Net::Same, Net::Record, Net::Term, Net::Convert, Net::Text];

impl Net {
    fn cast(self, seed: &Seed, random: &mut Random) -> Option<Mutant> {
        let mut graph = seed.graph.clone();
        match self {
            Self::Same => same::mutate(&mut graph, random),
            Self::Record => record::mutate(&mut graph, seed.decl, random),
            Self::Term => term::mutate(&mut graph, seed.decl, random),
            Self::Convert => convert::mutate(&mut graph, seed.decl, random),
            Self::Text => text::mutate(&graph, seed.decl, random),
        }
    }
}

struct Catch {
    op: String,
    feature: Feature,
    bytes: Vec<u8>,
    found: Result<Option<bool>>,
}

fn fish(net: Net, seeds: &Seeds, id: u64) -> Option<Catch> {
    let mut random = Random(id.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    random.below(2);
    (0..TRIES).find_map(|_| {
        let (feature, seed) = seeds.draw(&mut random)?;
        let Mutant { op, bytes, want } = net.cast(seed, &mut random)?;
        let bit = u32::try_from(random.below(BITS));
        let masks = [
            0,
            ALL & !KEPT_ARENAS,
            ALL & !1_u32.wrapping_shl(bit.unwrap_or(0)),
        ];
        let found = judge(&bytes, &masks).and_then(|found| match (want, found) {
            (Want::Accept, Some(false)) => Err("an equivalent stream was rejected".into()),
            (Want::Reject, Some(true)) => Err("a corrupt stream was accepted".into()),
            _ => Ok(found),
        });
        let found = found.map_err(|err| {
            let text = String::from_utf8_lossy(&bytes);
            format!("{net:?} {id} {op} on {}: {err}\n{text}", seed.label)
        });
        Some(Catch {
            op: op.into(),
            feature,
            bytes,
            found,
        })
    })
}

fn embedded() -> Result<Seeds> {
    let (mut seeds, mut random) = (Seeds::default(), Random(0x0005_ee45));
    for (at, text) in RARE.into_iter().chain(FIXTURES).enumerate() {
        seeds.gather(&format!("fixture {at}"), text, (6, MOST_LINES), &mut random)?;
    }
    if let Some(fault) = seeds.faults.pop() {
        return Err(fault);
    }
    for feature in FEATURES {
        if seeds.short(feature, 1) {
            return Err(format!("no seed covers {feature:?}"));
        }
    }
    Ok(seeds)
}

fn cast(net: Net, cases: u64, least: (u32, u32)) -> Result<()> {
    let (accepted, rejected) = sweep(cases, move |id| {
        static SEEDS: OnceLock<Result<Seeds>> = OnceLock::new();
        let seeds = SEEDS.get_or_init(embedded).as_ref();
        let seeds = seeds.map_err(Clone::clone)?;
        fish(net, seeds, id).map_or(Ok(None), |caught| caught.found)
    })?;
    assert!(
        accepted >= least.0 && rejected >= least.1,
        "{net:?} {accepted} accepted {rejected} rejected"
    );
    Ok(())
}

#[test]
fn same_net_never_changes_a_verdict() -> Result<()> {
    cast(Net::Same, 160, (150, 0))
}

#[test]
fn record_net_agrees_across_cores_lanes_and_caches() -> Result<()> {
    cast(Net::Record, 240, (20, 120))
}

#[test]
fn term_net_agrees_across_cores_lanes_and_caches() -> Result<()> {
    cast(Net::Term, 240, (20, 120))
}

#[test]
fn convert_net_agrees_across_cores_lanes_and_caches() -> Result<()> {
    cast(Net::Convert, 160, (50, 30))
}

#[test]
fn text_net_agrees_across_cores_lanes_and_caches() -> Result<()> {
    cast(Net::Text, 240, (10, 120))
}

#[test]
fn proof_majors_stay_equal_only_in_the_shared_core() {
    let last = PROOF_MAJOR.lines().count();
    for mask in [ALL, 0, ALL & !KEPT_ARENAS] {
        let found = pooled(PROOF_MAJOR, mask, Pool::ALONE);
        assert!(matches!(found, Verdict::Accept(_)), "{mask:#x} {found:?}");
    }
    let first = current(PROOF_MAJOR);
    assert!(
        matches!(&first, Verdict::Reject(error) if error.line == last),
        "{first:?}"
    );
}
