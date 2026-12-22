use alloc::vec::Vec;

use super::Fail;
use super::table::{Interner, hash2, index, pair, split};
use super::term::{Node, TermId, Terms};
use crate::level::LevelArena;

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

    #[inline]
    pub(super) fn key(self) -> u64 {
        pair(self.term.0, self.env)
    }

    #[inline]
    pub(super) fn from_key(key: u64) -> Self {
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
    start: u32,
    len: u32,
    root: u32,
    level: u32,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Local {
    pub(super) level: u32,
    pub(super) ty: Clos,
    pub(super) term: TermId,
}

#[derive(Clone, Debug)]
pub struct Heap {
    pub(super) terms: Terms,
    envs: Vec<Env>,
    entries: Vec<Clos>,
    known_envs: Interner,
    locals: Vec<Local>,
    known_locals: Interner,
    max_nodes: usize,
    share_locals: bool,
}

fn hash_env(parent: u32, entries: &[Clos]) -> u32 {
    let mut state = parent;
    for entry in entries {
        state = hash2(entry.key(), u64::from(state));
    }
    state
}

fn slice(entries: &[Clos], env: Env) -> &[Clos] {
    let start = index(env.start);
    entries
        .get(start..start.saturating_add(index(env.len)))
        .unwrap_or(&[])
}

impl Heap {
    pub(super) fn new(max_nodes: u32, caches: bool, share_locals: bool) -> Self {
        let mut heap = Self {
            terms: Terms::new(max_nodes, caches),
            envs: Vec::new(),
            entries: Vec::new(),
            known_envs: Interner::new(),
            locals: Vec::new(),
            known_locals: Interner::new(),
            max_nodes: index(max_nodes.min(ID_LIMIT)),
            share_locals,
        };
        heap.clear();
        heap
    }

    pub(super) fn clear(&mut self) {
        self.terms.clear_scratch();
        self.envs.clear();
        self.entries.clear();
        self.known_envs.clear();
        self.locals.clear();
        self.known_locals.clear();
        self.envs.push(Env {
            parent: NONE,
            start: 0,
            len: 0,
            root: 0,
            level: 0,
        });
    }

    pub(super) const fn size(&self) -> usize {
        self.entries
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
        let entry = slice(&self.entries, *env).first()?;
        (env.parent == NONE).then_some((entry.term.0, entry.env))
    }

    #[inline]
    pub(super) fn lookup(&self, mut env: u32, mut idx: u32) -> Result<Clos, Fail> {
        loop {
            let node = self.env(env).ok_or(Fail::Invalid)?;
            if node.parent == NONE {
                return Err(Fail::Loose);
            }
            if idx < node.len {
                let at = node
                    .start
                    .wrapping_add(node.len.wrapping_sub(idx).wrapping_sub(1));
                return self.entries.get(index(at)).copied().ok_or(Fail::Invalid);
            }
            idx = idx.wrapping_sub(node.len);
            env = node.parent;
        }
    }

    pub(super) fn level(&self, at: Clos) -> u32 {
        if let Some(id) = at.as_local() {
            return self
                .local(id)
                .map_or(u32::MAX, |l| l.level.saturating_add(1));
        }
        self.env(at.env)
            .map_or(u32::MAX, |e| e.level)
            .max(self.terms.get(at.term).level())
    }

    pub(super) fn local(&self, id: u32) -> Option<Local> {
        self.locals.get(index(id)).copied()
    }

    #[inline]
    pub(super) fn close(&self, term: TermId, env: u32) -> Result<Clos, Fail> {
        let info = self.terms.get(term);
        match info.node {
            Node::BVar(idx) => self.lookup(env, idx),
            Node::FVar { id, .. } => Ok(Clos::local(id)),
            _ if !info.closed() => Ok(Clos { term, env }),
            _ if info.params() == 0 || env == 0 => Ok(Clos::closed(term)),
            _ => Ok(Clos {
                term,
                env: self.root_of(env),
            }),
        }
    }

    pub(super) fn push(&mut self, parent: u32, entry: Clos) -> Result<u32, Fail> {
        self.extend(parent, &[entry])
    }

    pub(super) fn extend(&mut self, parent: u32, added: &[Clos]) -> Result<u32, Fail> {
        if added.is_empty() {
            return Ok(parent);
        }
        let hash = hash_env(parent, added);
        if let Some(id) = self.find_env(hash, parent, added) {
            return Ok(id);
        }
        let above = *self.env(parent).ok_or(Fail::Invalid)?;
        let mut level = above.level;
        for &entry in added {
            level = level.max(self.level(entry));
        }
        self.add_env(hash, parent, added, above.root, level)
    }

    #[inline]
    fn find_env(&self, hash: u32, parent: u32, added: &[Clos]) -> Option<u32> {
        self.known_envs.find(hash, |id| {
            self.env(id)
                .is_some_and(|e| e.parent == parent && slice(&self.entries, *e) == added)
        })
    }

    fn add_env(
        &mut self,
        hash: u32,
        parent: u32,
        added: &[Clos],
        root: u32,
        level: u32,
    ) -> Result<u32, Fail> {
        if self.entries.len().saturating_add(added.len()) > self.max_nodes {
            return Err(Fail::Nodes);
        }
        let id = u32::try_from(self.envs.len()).map_err(|_| Fail::Nodes)?;
        self.envs.push(Env {
            parent,
            start: u32::try_from(self.entries.len()).map_err(|_| Fail::Nodes)?,
            len: u32::try_from(added.len()).map_err(|_| Fail::Nodes)?,
            root,
            level,
        });
        self.entries.extend_from_slice(added);
        let (envs, entries) = (&self.envs, &self.entries);
        self.known_envs.add(hash, id, |id| {
            envs.get(index(id))
                .map_or(0, |e| hash_env(e.parent, slice(entries, *e)))
        });
        Ok(id)
    }

    pub(super) fn root(&mut self, params: u32, levels: u32) -> Result<u32, Fail> {
        let entry = [Clos {
            term: TermId(params),
            env: levels,
        }];
        let hash = hash_env(NONE, &entry);
        if let Some(id) = self.find_env(hash, NONE, &entry) {
            return Ok(id);
        }
        let id = u32::try_from(self.envs.len()).map_err(|_| Fail::Nodes)?;
        self.add_env(hash, NONE, &entry, id, 0)
    }

    pub(super) fn new_local(
        &mut self,
        arena: &LevelArena,
        level: u32,
        ty: Clos,
    ) -> Result<u32, Fail> {
        let hash = hash2(ty.key(), pair(1, level));
        let locals = &self.locals;
        if self.share_locals
            && let Some(id) = self.known_locals.find(hash, |id| {
                locals
                    .get(index(id))
                    .is_some_and(|l| l.level == level && l.ty == ty)
            })
        {
            return Ok(id);
        }
        if self.locals.len() >= self.max_nodes || level == u32::MAX {
            return Err(Fail::Nodes);
        }
        let id = u32::try_from(self.locals.len()).map_err(|_| Fail::Nodes)?;
        let term = self.terms.make(
            arena,
            Node::FVar {
                id,
                level: level.wrapping_add(1),
            },
        )?;
        self.locals.push(Local { level, ty, term });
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
        if info.params() != 0 && self.root_of(a) != self.root_of(b) {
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
            if left.len != right.len {
                return self.same_entries(mask, a, b);
            }
            let first = slice(&self.entries, *left).iter().rev();
            for (x, y) in first.zip(slice(&self.entries, *right).iter().rev()) {
                if mask & 1 != 0 && x != y {
                    return false;
                }
                mask = mask.wrapping_shr(1);
            }
            a = left.parent;
            b = right.parent;
            if a == b {
                return true;
            }
        }
        true
    }

    fn same_entries(&self, mut mask: u32, a: u32, b: u32) -> bool {
        let mut idx = 0;
        while mask != 0 {
            if mask & 1 != 0 {
                let (Ok(left), Ok(right)) = (self.lookup(a, idx), self.lookup(b, idx)) else {
                    return false;
                };
                if left != right {
                    return false;
                }
            }
            mask = mask.wrapping_shr(1);
            idx = idx.wrapping_add(1);
        }
        true
    }
}
