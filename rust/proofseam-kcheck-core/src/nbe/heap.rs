use alloc::vec::Vec;

use super::Fail;
use super::table::{Interner, hash2, index, pair, split};
use super::term::{Node, TermId, Terms};

const LOCAL: u32 = u32::MAX;
const NONE: u32 = u32::MAX;
const ID_LIMIT: u32 = (1 << 31) - 1;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Clos {
    pub(super) term: TermId,
    pub(super) env: u32,
}

impl Clos {
    pub(super) const fn closed(term: TermId) -> Self {
        Self { term, env: 0 }
    }

    pub(super) const fn local(id: u32) -> Self {
        Self {
            term: TermId(LOCAL),
            env: id,
        }
    }

    pub(super) const fn as_local(self) -> Option<u32> {
        if self.term.0 == LOCAL {
            Some(self.env)
        } else {
            None
        }
    }

    pub(super) const fn key(self) -> u64 {
        pair(self.term.0, self.env)
    }

    pub(super) const fn from_key(key: u64) -> Self {
        let (term, env) = split(key);
        Self {
            term: TermId(term),
            env,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Env {
    parent: u32,
    entry: Clos,
    root: u32,
    level: u32,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Local {
    pub(super) level: u32,
    pub(super) ty: Clos,
}

#[derive(Clone, Debug)]
pub struct Heap {
    pub(super) terms: Terms,
    envs: Vec<Env>,
    known_envs: Interner,
    locals: Vec<Local>,
    known_locals: Interner,
    max_nodes: usize,
}

const fn hash_env(parent: u32, entry: Clos) -> u32 {
    hash2(entry.key(), pair(0, parent))
}

impl Heap {
    pub(super) fn new(max_nodes: u32, caches: bool) -> Self {
        let mut heap = Self {
            terms: Terms::new(max_nodes, caches),
            envs: Vec::new(),
            known_envs: Interner::new(),
            locals: Vec::new(),
            known_locals: Interner::new(),
            max_nodes: index(max_nodes.min(ID_LIMIT)),
        };
        heap.clear();
        heap
    }

    pub(super) fn clear(&mut self) {
        self.terms.clear_scratch();
        self.envs.clear();
        self.known_envs.clear();
        self.locals.clear();
        self.known_locals.clear();
        self.envs.push(Env {
            parent: NONE,
            entry: Clos::closed(TermId(0)),
            root: 0,
            level: 0,
        });
    }

    pub(super) const fn size(&self) -> usize {
        self.envs
            .len()
            .saturating_add(self.terms.scratch_len())
            .saturating_add(self.locals.len())
    }

    #[inline]
    fn env(&self, id: u32) -> Option<&Env> {
        self.envs.get(index(id))
    }

    pub(super) fn root_of(&self, env: u32) -> u32 {
        self.env(env).map_or(0, |e| e.root)
    }

    pub(super) fn root_parts(&self, root: u32) -> Option<(u32, u32)> {
        let env = self.env(root)?;
        (root != 0 && env.parent == NONE).then_some((env.entry.term.0, env.entry.env))
    }

    #[inline]
    pub(super) fn lookup(&self, mut env: u32, mut idx: u32) -> Result<Clos, Fail> {
        loop {
            let node = self.env(env).ok_or(Fail::Invalid)?;
            if node.parent == NONE {
                return Err(Fail::Loose);
            }
            let Some(next) = idx.checked_sub(1) else {
                return Ok(node.entry);
            };
            idx = next;
            env = node.parent;
        }
    }

    pub(super) fn level(&self, at: Clos) -> u32 {
        if let Some(id) = at.as_local() {
            return self
                .local(id)
                .map_or(u32::MAX, |l| l.level.saturating_add(1));
        }
        let level = self.env(at.env).map_or(u32::MAX, |e| e.level);
        if self.terms.get(at.term).has_local() {
            return level.max(self.term_level(at.term));
        }
        level
    }

    fn term_level(&self, term: TermId) -> u32 {
        let mut todo = Vec::from([term]);
        let mut seen = Interner::new();
        let mut level = 0;
        while let Some(at) = todo.pop() {
            if !self.terms.get(at).has_local() {
                continue;
            }
            let hash = hash2(0, u64::from(at.0));
            if seen.find(hash, |id| id == at.0).is_some() {
                continue;
            }
            seen.add(hash, at.0, |id| hash2(0, u64::from(id)));
            match self.terms.node(at) {
                Node::FVar(id) => level = level.max(self.level(Clos::local(id))),
                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => todo.extend([a, b]),
                Node::Let(a, b, c) => todo.extend([a, b, c]),
                Node::Proj { value, .. } | Node::TypeOf(value) => todo.push(value),
                Node::BVar(_)
                | Node::Sort(_)
                | Node::Const { .. }
                | Node::Nat(_)
                | Node::Str(_) => {}
            }
        }
        level
    }

    pub(super) fn local(&self, id: u32) -> Option<Local> {
        self.locals.get(index(id)).copied()
    }

    #[inline]
    pub(super) fn close(&self, term: TermId, env: u32) -> Result<Clos, Fail> {
        let info = self.terms.get(term);
        match info.node {
            Node::BVar(idx) => self.lookup(env, idx),
            Node::FVar(id) => Ok(Clos::local(id)),
            _ if !info.closed() => Ok(Clos { term, env }),
            _ if info.params == 0 || env == 0 => Ok(Clos::closed(term)),
            _ => Ok(Clos {
                term,
                env: self.root_of(env),
            }),
        }
    }

    pub(super) fn push(&mut self, parent: u32, entry: Clos) -> Result<u32, Fail> {
        let hash = hash_env(parent, entry);
        let envs = &self.envs;
        if let Some(id) = self.known_envs.find(hash, |id| {
            envs.get(index(id))
                .is_some_and(|e| e.entry == entry && e.parent == parent)
        }) {
            return Ok(id);
        }
        let above = self.env(parent).ok_or(Fail::Invalid)?;
        let node = Env {
            parent,
            entry,
            root: above.root,
            level: above.level.max(self.level(entry)),
        };
        self.add_env(hash, node)
    }

    fn add_env(&mut self, hash: u32, node: Env) -> Result<u32, Fail> {
        if self.envs.len() >= self.max_nodes {
            return Err(Fail::Nodes);
        }
        let id = u32::try_from(self.envs.len()).map_err(|_| Fail::Nodes)?;
        self.envs.push(node);
        let envs = &self.envs;
        self.known_envs.add(hash, id, |id| {
            envs.get(index(id))
                .map_or(0, |e| hash_env(e.parent, e.entry))
        });
        Ok(id)
    }

    pub(super) fn root(&mut self, params: u32, levels: u32) -> Result<u32, Fail> {
        let entry = Clos {
            term: TermId(params),
            env: levels,
        };
        let hash = hash_env(NONE, entry);
        let envs = &self.envs;
        if let Some(id) = self.known_envs.find(hash, |id| {
            envs.get(index(id))
                .is_some_and(|e| e.entry == entry && e.parent == NONE)
        }) {
            return Ok(id);
        }
        let id = u32::try_from(self.envs.len()).map_err(|_| Fail::Nodes)?;
        self.add_env(
            hash,
            Env {
                parent: NONE,
                entry,
                root: id,
                level: 0,
            },
        )
    }

    pub(super) fn new_local(&mut self, level: u32, ty: Clos) -> Result<u32, Fail> {
        let hash = hash2(ty.key(), pair(1, level));
        let locals = &self.locals;
        if let Some(id) = self.known_locals.find(hash, |id| {
            locals
                .get(index(id))
                .is_some_and(|l| l.level == level && l.ty == ty)
        }) {
            return Ok(id);
        }
        if self.locals.len() >= self.max_nodes || level == u32::MAX {
            return Err(Fail::Nodes);
        }
        let id = u32::try_from(self.locals.len()).map_err(|_| Fail::Nodes)?;
        self.locals.push(Local { level, ty });
        let locals = &self.locals;
        self.known_locals.add(hash, id, |id| {
            locals
                .get(index(id))
                .map_or(0, |l| hash2(l.ty.key(), pair(1, l.level)))
        });
        Ok(id)
    }

    pub(super) fn same_env(&self, term: TermId, mut a: u32, mut b: u32) -> bool {
        if a == b {
            return true;
        }
        let info = self.terms.get(term);
        if info.uses_far() {
            return false;
        }
        if info.params != 0 && self.root_of(a) != self.root_of(b) {
            return false;
        }
        let mut mask = info.mask;
        while mask != 0 {
            let (Some(left), Some(right)) = (self.env(a), self.env(b)) else {
                return false;
            };
            if left.parent == NONE || right.parent == NONE {
                return false;
            }
            if mask & 1 != 0 && left.entry != right.entry {
                return false;
            }
            mask = mask.wrapping_shr(1);
            a = left.parent;
            b = right.parent;
            if a == b {
                return true;
            }
        }
        true
    }
}
