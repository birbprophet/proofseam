use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::super::{Random, Result};
use super::doc::{Doc, map};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Space {
    Name,
    Level,
    Expr,
}

pub const SPACES: [Space; 3] = [Space::Name, Space::Level, Space::Expr];
const SPECIAL: [&str; 31] = [
    "outParam",
    "semiOutParam",
    "optParam",
    "autoParam",
    "Nat",
    "Eq",
    "HEq",
    "Bool",
    "True",
    "False",
    "Not",
    "And",
    "Decidable",
    "Iff",
    "Nonempty",
    "Quot",
    "String",
    "Char",
    "List",
    "Array",
    "ByteArray",
    "UInt8",
    "BitVec",
    "Fin",
    "Int",
    "propext",
    "Classical",
    "PProd",
    "PUnit",
    "Acc",
    "WellFounded",
];

impl Space {
    pub const fn key(self) -> &'static str {
        match self {
            Self::Name => "in",
            Self::Level => "il",
            Self::Expr => "ie",
        }
    }

    const fn first(self) -> u64 {
        match self {
            Self::Name | Self::Level => 1,
            Self::Expr => 0,
        }
    }

    pub fn of(key: &str) -> Option<Self> {
        Some(match key {
            "pre" | "param" | "name" | "typeName" | "induct" | "ctor" | "levelParams" | "all"
            | "ctors" => Self::Name,
            "succ" | "max" | "imax" | "sort" | "us" => Self::Level,
            "fn" | "arg" | "type" | "body" | "value" | "struct" | "expr" | "rhs" => Self::Expr,
            _ => return None,
        })
    }
}

type Key = (Space, u64);

pub fn id_of(doc: &Doc) -> Option<Key> {
    SPACES
        .into_iter()
        .find_map(|space| doc.num(space.key()).map(|id| (space, id)))
}

pub fn refs(doc: &mut Doc, visit: &mut impl FnMut(Space, &mut u64)) {
    walk(doc, None, visit);
}

fn walk(doc: &mut Doc, space: Option<Space>, visit: &mut impl FnMut(Space, &mut u64)) {
    match (doc, space) {
        (Doc::Num(id), Some(space)) => visit(space, id),
        (Doc::List(items), _) => items.iter_mut().for_each(|item| walk(item, space, visit)),
        (Doc::Map(fields), _) => {
            for (key, value) in fields {
                if !matches!(key.as_str(), "data" | "meta") {
                    walk(value, Space::of(key), visit);
                }
            }
        }
        _ => {}
    }
}

pub fn uses(doc: &Doc) -> Vec<Key> {
    let mut found = Vec::new();
    refs(&mut doc.clone(), &mut |space, id| found.push((space, *id)));
    found
}

pub fn declared(doc: &Doc) -> Vec<u64> {
    let Some((kind, body)) = doc.fields().first() else {
        return Vec::new();
    };
    if kind != "inductive" {
        return body.num("name").into_iter().collect();
    }
    ["types", "ctors", "recs"]
        .into_iter()
        .filter_map(|key| body.get(key))
        .flat_map(Doc::items)
        .filter_map(|entry| entry.num("name"))
        .collect()
}

pub fn kind(doc: &Doc) -> &str {
    let keys = doc.fields().iter().map(|(key, _)| key.as_str());
    keys.into_iter()
        .find(|key| !matches!(*key, "in" | "il" | "ie"))
        .unwrap_or_default()
}

#[derive(Clone, Debug)]
pub struct Graph {
    pub lines: Vec<Doc>,
}

impl Graph {
    pub fn parse(text: &str) -> Result<Self> {
        let lines = text.lines().filter(|line| !line.trim().is_empty());
        let lines = lines.map(Doc::parse).collect::<Result<_>>()?;
        Ok(Self { lines })
    }

    pub fn render(&self) -> String {
        let mut text = String::new();
        for line in &self.lines {
            text.push_str(&line.render());
            text.push('\n');
        }
        text
    }

    pub fn index(&self) -> HashMap<Key, usize> {
        let ids = self.lines.iter().enumerate();
        ids.filter_map(|(at, doc)| id_of(doc).map(|id| (id, at)))
            .collect()
    }

    pub fn is_v320(&self) -> bool {
        self.lines.first().is_some_and(|meta| {
            let format = meta.get("meta").and_then(|meta| meta.get("format"));
            format.and_then(|format| format.get("version")) == Some(&Doc::Text("3.2.0".into()))
        })
    }

    pub fn is_decl(&self, at: usize) -> bool {
        at > 0 && self.lines.get(at).is_some_and(|doc| id_of(doc).is_none())
    }

    pub fn decls(&self) -> Vec<usize> {
        (1..self.lines.len())
            .filter(|&at| self.is_decl(at))
            .collect()
    }

    pub fn texts(&self) -> HashMap<u64, String> {
        let mut texts = HashMap::from([(0, String::new())]);
        for doc in &self.lines {
            let Some(id) = doc.num("in") else { continue };
            let (part, pre) = if let Some(body) = doc.get("str") {
                let Some(Doc::Text(part)) = body.get("str") else {
                    continue;
                };
                (part.clone(), body.num("pre"))
            } else if let Some(body) = doc.get("num") {
                let number = body.num("i").unwrap_or(0);
                (number.to_string(), body.num("pre"))
            } else {
                continue;
            };
            let prefix = pre.and_then(|pre| texts.get(&pre)).cloned();
            let prefix = prefix.unwrap_or_default();
            let text = if prefix.is_empty() {
                part
            } else {
                format!("{prefix}.{part}")
            };
            texts.insert(id, text);
        }
        texts
    }

    pub fn fresh(&self, space: Space) -> u64 {
        let ids = self.lines.iter().filter_map(|doc| doc.num(space.key()));
        ids.max().unwrap_or(0).saturating_add(1)
    }

    pub fn insert(&mut self, at: &mut usize, space: Space, key: &str, body: Doc) -> u64 {
        let id = self.fresh(space);
        let doc = map([(space.key(), Doc::Num(id)), (key, body)]);
        self.lines.insert((*at).min(self.lines.len()), doc);
        *at = at.saturating_add(1);
        id
    }

    pub fn expr(&mut self, at: &mut usize, key: &str, body: Doc) -> u64 {
        self.insert(at, Space::Expr, key, body)
    }

    pub fn settle(&mut self) {
        let mut next: HashMap<Space, u64> = SPACES
            .map(|space| (space, space.first()))
            .into_iter()
            .collect();
        let mut renamed: HashMap<Key, u64> = HashMap::new();
        for doc in &mut self.lines {
            refs(doc, &mut |space, id| {
                if let Some(&new) = renamed.get(&(space, *id)) {
                    *id = new;
                } else if *id >= space.first() {
                    *id = u64::from(u32::MAX);
                }
            });
            if let Some((space, id)) = id_of(doc)
                && let Some(slot) = next.get_mut(&space)
            {
                renamed.insert((space, id), *slot);
                doc.set(space.key(), Doc::Num(*slot));
                *slot = slot.saturating_add(1);
            }
        }
    }

    pub fn below(&self, roots: impl IntoIterator<Item = Key>) -> BTreeSet<usize> {
        let index = self.index();
        let (mut seen, mut pending) = (BTreeSet::new(), Vec::from_iter(roots));
        while let Some(key) = pending.pop() {
            if let Some(&at) = index.get(&key)
                && seen.insert(at)
                && let Some(doc) = self.lines.get(at)
            {
                pending.extend(uses(doc));
            }
        }
        seen
    }

    pub fn consts(&self, decl: usize) -> BTreeSet<u64> {
        let roots = self.lines.get(decl).map_or_default(uses);
        let mut found = BTreeSet::new();
        for at in self.below(roots) {
            let Some(doc) = self.lines.get(at) else {
                continue;
            };
            let name = doc.get("const").and_then(|body| body.num("name"));
            let subject = doc.get("proj").and_then(|body| body.num("typeName"));
            found.extend(name.into_iter().chain(subject));
        }
        found
    }

    pub fn special(&self, decl: usize, texts: &HashMap<u64, String>) -> bool {
        let Some(doc) = self.lines.get(decl) else {
            return true;
        };
        matches!(kind(doc), "quot" | "axiom")
            || declared(doc).iter().any(|id| {
                let text = texts.get(id).map_or("", String::as_str);
                SPECIAL.contains(&text.split('.').next().unwrap_or_default())
            })
    }

    pub fn shuffle(&mut self, random: &mut Random) {
        let texts = self.texts();
        for _ in 0..4 {
            let decls = self.decls();
            let Some(pair) = random
                .pick(&decls.windows(2).collect::<Vec<_>>())
                .map(|pair| pair.to_vec())
            else {
                break;
            };
            let &[a, b] = pair.as_slice() else { break };
            let apart = self.lines.get(a).is_some_and(|doc| {
                let known = self.consts(b);
                !declared(doc).iter().any(|name| known.contains(name))
            });
            if apart && !self.special(a, &texts) && !self.special(b, &texts) {
                let moved = self.lines.remove(a);
                self.lines.insert(b, moved);
            }
        }
        self.reorder(random);
        self.settle();
    }

    fn reorder(&mut self, random: &mut Random) {
        let index = self.index();
        let mut waiting: Vec<usize> = vec![0; self.lines.len()];
        let mut users: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        let mut last = None;
        for (at, doc) in self.lines.iter().enumerate().skip(1) {
            let mut needs: BTreeSet<usize> = uses(doc)
                .iter()
                .filter_map(|key| index.get(key).copied())
                .collect();
            if id_of(doc).is_none() {
                needs.extend(last.replace(at));
            }
            if let Some(slot) = waiting.get_mut(at) {
                *slot = needs.len();
            }
            for need in needs {
                users.entry(need).or_default().push(at);
            }
        }
        let mut ready: Vec<usize> = (1..self.lines.len())
            .filter(|at| waiting.get(*at) == Some(&0))
            .collect();
        let mut order = vec![0];
        while !ready.is_empty() {
            let at = ready.swap_remove(random.below(ready.len()));
            order.push(at);
            for &user in users.get(&at).map_or(&[][..], Vec::as_slice) {
                if let Some(slot) = waiting.get_mut(user) {
                    *slot = slot.saturating_sub(1);
                    if *slot == 0 {
                        ready.push(user);
                    }
                }
            }
        }
        if order.len() == self.lines.len() {
            let sorted = order.iter().filter_map(|&at| self.lines.get(at).cloned());
            self.lines = sorted.collect();
        }
    }
}

pub struct Library<'a> {
    lines: Vec<&'a str>,
    places: HashMap<Key, usize>,
    owners: HashMap<u64, usize>,
    words: HashMap<String, u64>,
    pub decls: Vec<usize>,
}

const IMPLIED: [(&str, &[&str]); 4] = [
    ("natVal", &["Nat"]),
    (
        "strVal",
        &["String", "String.ofList", "String.mk", "Char.ofNat", "List"],
    ),
    (
        "byteArrayVal",
        &["ByteArray", "Array", "List", "UInt8.ofNat", "UInt8.ofNatLT"],
    ),
    ("quot", &["Eq", "Quot", "Quot.mk", "Quot.lift", "Quot.ind"]),
];

impl<'a> Library<'a> {
    pub fn open(text: &'a str) -> Result<Self> {
        let lines: Vec<&str> = text
            .lines()
            .filter(|line| !line.trim().is_empty())
            .collect();
        let mut next: HashMap<Space, u64> = SPACES
            .map(|space| (space, space.first()))
            .into_iter()
            .collect();
        let (mut places, mut names) = (HashMap::new(), vec![lines.first().copied().unwrap_or("")]);
        let (mut owners, mut decls) = (HashMap::new(), Vec::new());
        for (at, line) in lines.iter().enumerate().skip(1) {
            let space = SPACES
                .into_iter()
                .find(|space| line.contains(&format!("\"{}\":", space.key())));
            if let Some(space) = space
                && let Some(slot) = next.get_mut(&space)
            {
                places.insert((space, *slot), at);
                *slot = slot.saturating_add(1);
                if space == Space::Name {
                    names.push(line);
                }
            } else {
                decls.push(at);
                for name in declared(&Doc::parse(line)?) {
                    owners.insert(name, at);
                }
            }
        }
        let words = Graph::parse(&names.join("\n"))?.texts();
        Ok(Self {
            lines,
            places,
            owners,
            words: words.into_iter().map(|(id, text)| (text, id)).collect(),
            decls,
        })
    }

    pub fn kind_at(&self, decl: usize) -> Result<Doc> {
        Doc::parse(self.lines.get(decl).ok_or("no such line")?)
    }

    pub fn carve(&self, decl: usize, most: usize) -> Result<Option<Graph>> {
        let (mut kept, mut pending) = (BTreeMap::new(), vec![0, decl]);
        while let Some(at) = pending.pop() {
            if kept.contains_key(&at) {
                continue;
            }
            if kept.len() >= most {
                return Ok(None);
            }
            let doc = self.kind_at(at)?;
            for key in uses(&doc) {
                pending.extend(self.places.get(&key));
            }
            for (key, part) in [("const", "name"), ("proj", "typeName")] {
                let name = doc.get(key).and_then(|body| body.num(part));
                pending.extend(name.and_then(|name| self.owners.get(&name)));
            }
            for (key, words) in IMPLIED {
                if doc.has(key) {
                    let names = words.iter().filter_map(|word| self.words.get(*word));
                    pending.extend(names.filter_map(|name| self.owners.get(name)));
                }
            }
            kept.insert(at, doc);
        }
        let mut graph = Graph {
            lines: kept.into_values().collect(),
        };
        graph.settle();
        Ok(Some(graph))
    }
}
