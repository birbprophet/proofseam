use alloc::string::String;
use alloc::vec::Vec;

use super::exports::{Exports, Marks, Moves};
use super::fail::{Code, Fail};
use super::table::{Interner, hash1, hash2, index, pair};
use super::term::{Base, FORGOTTEN, Measured, Meta, Node, SCRATCH, Term, TermId, admit};
use crate::expr::{ConstArgsId, ExportId, ExportNode, ExprId, LitId, Literal};
use crate::level::{LevelArena, LevelId};
use crate::limits::payload_limit;
use crate::nat::Nat;

const GATHERED: usize = 64;

#[derive(Clone, Copy, Debug)]
pub struct Binding {
    pub is_forall: bool,
    pub ty: u32,
    pub body: u32,
}

pub trait Records {
    fn application(&mut self, at: usize) -> Option<(u32, u32)>;
    fn binding(&mut self, at: usize) -> Option<Binding>;

    #[inline]
    fn ahead(&self, _: usize) -> &[[u32; 2]] {
        &[]
    }
}

pub fn hash_nat(value: &Nat) -> u32 {
    value
        .as_limbs()
        .iter()
        .fold(0, |s, &l| hash2(pair(0, s), l))
}

#[derive(Clone, Debug)]
pub struct Source {
    exports: Option<Exports>,
    base: Base,
    meta: Meta<'static>,
    nats: Vec<Nat>,
    known_nats: Interner,
    strings: Vec<String>,
    known_strings: Interner,
    max_nodes: usize,
    empty_levels_charged: bool,
}

impl Source {
    #[must_use]
    pub fn new(max_nodes: u32) -> Self {
        let most = index(max_nodes.min(SCRATCH - 1));
        Self {
            exports: None,
            base: Base::default(),
            meta: Meta::new(most, payload_limit(max_nodes)),
            nats: Vec::new(),
            known_nats: Interner::new(),
            strings: Vec::new(),
            known_strings: Interner::new(),
            max_nodes: most,
            empty_levels_charged: false,
        }
    }

    #[must_use]
    pub const fn base(&self) -> &Base {
        &self.base
    }

    #[must_use]
    pub const fn meta(&self) -> &Meta<'static> {
        &self.meta
    }

    #[must_use]
    pub fn owns(&self, at: TermId) -> bool {
        at.is_base() && index(at.0) < self.base.len()
    }

    #[must_use]
    pub fn export_len(&self) -> usize {
        let mapped = self.exports.as_ref().map(Exports::len);
        mapped.map_or_else(|| self.base.len(), index)
    }

    #[must_use]
    pub fn room(&self) -> usize {
        self.max_nodes.saturating_sub(self.export_len())
    }

    #[must_use]
    #[inline]
    pub fn exported(&self, id: u32) -> Option<TermId> {
        self.exports.as_ref().map_or_else(
            || (index(id) < self.base.len()).then_some(TermId(id)),
            |exports| exports.get(id),
        )
    }

    pub fn alias(&mut self, id: u32) -> Result<u32, Code> {
        let at = self.thaw(id).ok_or(Fail::Invalid)?;
        let next = self.admit(self.export_len())?;
        let len = u32::try_from(self.base.len()).map_err(|_| Fail::Nodes)?;
        self.exports
            .get_or_insert_with(|| Exports::new(len))
            .alias(at)
            .ok_or(Fail::Nodes)?;
        Ok(next)
    }

    #[inline]
    pub fn thaw(&mut self, id: u32) -> Option<TermId> {
        match &mut self.exports {
            None => self.exported(id),
            Some(exports) => exports.thaw(&mut self.base, &mut self.meta, id),
        }
    }

    #[must_use]
    pub fn marks(&mut self) -> Option<Marks> {
        let len = u32::try_from(self.base.len()).ok()?;
        let exports = self.exports.get_or_insert_with(|| Exports::new(len));
        exports.marks()
    }

    #[must_use]
    pub fn reclaimable(&self) -> bool {
        self.exports.as_ref().is_none_or(Exports::linear)
    }

    #[must_use]
    pub fn crowded(&self) -> bool {
        self.exports.as_ref().is_some_and(Exports::crowded)
    }

    #[must_use]
    pub fn reclaim(&mut self, marks: Marks) -> Option<Moves> {
        self.exports.as_mut()?.reclaim(&mut self.base, marks)
    }

    #[must_use]
    pub const fn base_len(&self) -> usize {
        self.base.len()
    }

    fn admit(&self, len: usize) -> Result<u32, Code> {
        admit(len, self.max_nodes)
    }

    #[must_use]
    pub fn nat_value(&self, id: u32) -> Option<&Nat> {
        self.nats.get(index(id))
    }

    #[must_use]
    pub fn text(&self, id: u32) -> Option<&str> {
        self.strings.get(index(id)).map(String::as_str)
    }

    #[must_use]
    pub fn find_nat(&self, hash: u32, value: &Nat) -> Option<u32> {
        self.known_nats
            .find(hash, |id| self.nats.get(index(id)) == Some(value))
    }

    #[must_use]
    #[inline]
    pub fn export_id(&self, at: usize) -> Option<ExportId> {
        let id = u32::try_from(at).ok()?;
        (at < self.export_len()).then_some(ExportId(id))
    }

    #[must_use]
    pub fn resolve_export(&self, id: ExportId) -> Option<ExprId> {
        self.exported(id.0).map(|term| ExprId(term.0))
    }

    #[must_use]
    pub fn export_is_closed(&self, id: ExportId) -> bool {
        self.exported(id.0)
            .and_then(|at| self.base.get(at.0))
            .is_some_and(Term::closed)
    }

    #[inline]
    pub(super) fn append(&mut self, term: Measured) -> Result<TermId, Code> {
        self.admit(self.export_len())?;
        let id = admit(self.base.len(), index(FORGOTTEN.0))?;
        self.base.push(&term).ok_or(Fail::Nodes)?;
        if let Some(exports) = &mut self.exports {
            exports.push(TermId(id)).ok_or(Fail::Nodes)?;
        }
        Ok(TermId(id))
    }

    #[inline]
    fn export(&mut self, term: Measured) -> Option<ExportId> {
        let id = u32::try_from(self.export_len()).ok()?;
        self.append(term).ok()?;
        Some(ExportId(id))
    }

    pub(super) fn shape(&mut self, node: Node) -> Result<Measured, Code> {
        let base = &self.base;
        self.meta.shape(node, |id| base.measured(id.0))
    }

    fn keep(&mut self, node: Node) -> Option<ExportId> {
        let base = &mut self.base;
        let known = match node {
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                base.refer(a.0).is_some() && base.refer(b.0).is_some()
            }
            Node::Let(a, b, c) => [a, b, c].into_iter().all(|x| base.refer(x.0).is_some()),
            Node::Proj { value, .. } => base.refer(value.0).is_some(),
            Node::Nat(id) => self.nat_value(id).is_some(),
            Node::Str(id) | Node::Bytes(id) => self.text(id).is_some(),
            _ => true,
        };
        if !known {
            return None;
        }
        let term = self.shape(node).ok()?;
        self.export(term)
    }

    #[inline]
    pub fn push_app(&mut self, function: ExportId, arg: ExportId) -> Option<ExportId> {
        let (function, arg) = (self.thaw(function.0)?, self.thaw(arg.0)?);
        self.keep(Node::App(function, arg))
    }

    #[inline(never)]
    fn bind(meta: &mut Meta<'_>, base: &mut Base, found: Binding) -> Option<()> {
        base.refer(found.ty)?;
        base.refer(found.body)?;
        let (domain, inner) = (base.measured(found.ty)?, base.measured(found.body)?);
        let (ty, body) = (TermId(found.ty), TermId(found.body));
        let node = if found.is_forall {
            Node::Pi(ty, body)
        } else {
            Node::Lam(ty, body)
        };
        base.push(&meta.join(node, &domain, &inner, true).ok()?)
    }

    #[inline]
    pub fn append_run(&mut self, most: usize, records: &mut impl Records) -> Option<usize> {
        let most = most.min(self.room());
        if self.exports.is_some() {
            return self.append_mapped(most, records);
        }
        let mut base = core::mem::take(&mut self.base);
        let mut count = 0_usize;
        let mut whole = Some(());
        while count < most {
            if count.is_multiple_of(GATHERED) {
                base.gather(records.ahead(GATHERED));
            }
            let at = base.len();
            whole = if let Some((f, x)) = records.application(at) {
                base.apply(&mut self.meta, f, x)
            } else if let Some(binding) = records.binding(at) {
                Self::bind(&mut self.meta, &mut base, binding)
            } else {
                break;
            };
            if whole.is_none() {
                break;
            }
            count = count.wrapping_add(1);
        }
        self.base = base;
        whole.map(|()| count)
    }

    #[inline(never)]
    fn append_mapped(&mut self, most: usize, records: &mut impl Records) -> Option<usize> {
        let exports = self.exports.as_mut()?;
        let (base, meta) = (&mut self.base, &mut self.meta);
        let mut lane = exports.lane();
        for count in 0..most {
            if count.is_multiple_of(GATHERED) {
                exports.gather(base, records.ahead(GATHERED));
            }
            let at = index(exports.len());
            let mut live = |base: &mut Base, meta: &mut Meta<'_>, id: u32| {
                let near = lane.near(id);
                near.map(|term| term.0).or_else(|| {
                    let found = exports.thaw(base, meta, id)?;
                    lane = exports.lane();
                    Some(found.0)
                })
            };
            if let Some((f, x)) = records.application(at) {
                let (f, x) = (live(base, meta, f)?, live(base, meta, x)?);
                let len = base.len();
                if len >= index(FORGOTTEN.0) {
                    return None;
                }
                let id = u32::try_from(len).ok()?;
                base.apply(meta, f, x)?;
                exports.push(TermId(id))?;
            } else if let Some(found) = records.binding(at) {
                let ty = live(base, meta, found.ty)?;
                let body = live(base, meta, found.body)?;
                let len = base.len();
                if len >= index(FORGOTTEN.0) {
                    return None;
                }
                let id = u32::try_from(len).ok()?;
                Self::bind(meta, base, Binding { ty, body, ..found })?;
                exports.push(TermId(id))?;
            } else {
                return Some(count);
            }
        }
        Some(most)
    }

    pub fn push_lam(&mut self, ty: ExportId, body: ExportId) -> Option<ExportId> {
        let (ty, body) = (self.thaw(ty.0)?, self.thaw(body.0)?);
        self.keep(Node::Lam(ty, body))
    }

    pub fn push_forall(&mut self, ty: ExportId, body: ExportId) -> Option<ExportId> {
        let (ty, body) = (self.thaw(ty.0)?, self.thaw(body.0)?);
        self.keep(Node::Pi(ty, body))
    }

    fn export_described(&mut self, levels: &LevelArena, node: Node) -> Option<ExportId> {
        let base = &self.base;
        let term = self
            .meta
            .describe(levels, node, |id| base.measured(id.0))
            .ok()?;
        self.export(term)
    }

    pub fn push_export(&mut self, levels: &LevelArena, node: ExportNode) -> Option<ExportId> {
        let node = match node {
            ExportNode::App(function, arg) => return self.push_app(function, arg),
            ExportNode::Lam(ty, body) => return self.push_lam(ty, body),
            ExportNode::Forall(ty, body) => return self.push_forall(ty, body),
            ExportNode::Alias(inner) => return self.alias(inner.0).ok().map(ExportId),
            ExportNode::Sort(level) => return self.export_described(levels, Node::Sort(level)),
            ExportNode::Const(name, ConstArgsId(args)) => {
                return self.export_described(levels, Node::Const { name, levels: args });
            }
            ExportNode::BVar(idx) => Node::BVar(idx),
            ExportNode::Let(ty, value, body) => {
                Node::Let(self.thaw(ty.0)?, self.thaw(value.0)?, self.thaw(body.0)?)
            }
            ExportNode::Proj(name, idx, value) => Node::Proj {
                name,
                idx,
                value: self.thaw(value.0)?,
            },
            ExportNode::Lit(Literal::Nat(id)) => Node::Nat(id.0),
            ExportNode::Lit(Literal::Str(id)) => Node::Str(id.0),
            ExportNode::Lit(Literal::Bytes(id)) => Node::Bytes(id.0),
        };
        self.keep(node)
    }

    pub fn intern_levels(&mut self, args: &[LevelId]) -> Option<ConstArgsId> {
        if args.is_empty() && !self.empty_levels_charged {
            self.meta.charge(24).ok()?;
            self.empty_levels_charged = true;
        }
        self.meta.level_list(args).ok().map(ConstArgsId)
    }

    pub fn intern_nat(&mut self, value: Nat) -> Option<Literal> {
        let id = self.nat(value).ok()?;
        Some(Literal::Nat(LitId(id)))
    }

    fn nat(&mut self, value: Nat) -> Result<u32, Code> {
        let hash = hash_nat(&value);
        if let Some(id) = self.find_nat(hash, &value) {
            return Ok(id);
        }
        self.meta.charge(value.as_limbs().len().saturating_mul(8))?;
        let id = self.admit(self.nats.len())?;
        self.nats.push(value);
        self.known_nats.add(hash, id);
        Ok(id)
    }

    fn string(&mut self, value: &str) -> Result<u32, Code> {
        let hash = value.bytes().fold(0, |s, b| hash1(pair(s, u32::from(b))));
        let strings = &self.strings;
        if let Some(id) = self.known_strings.find(hash, |id| {
            strings.get(index(id)).is_some_and(|s| s == value)
        }) {
            return Ok(id);
        }
        self.meta.charge(value.len())?;
        let id = self.admit(self.strings.len())?;
        self.strings.push(String::from(value));
        self.known_strings.add(hash, id);
        Ok(id)
    }

    pub fn intern_text(&mut self, text: &str) -> Option<LitId> {
        self.string(text).ok().map(LitId)
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::super::fail::{Code, Fail};
    use super::super::term::Node;
    use super::Source;
    use crate::expr::{ConstArgsId, ExportId, ExportNode, LitId, Literal};
    use crate::level::{LevelArena, NameId};

    #[test]
    fn exports_match_a_bounded_list_under_every_mix_of_operations() {
        let levels = LevelArena::new();
        let mut state = 1_u64;
        let mut next = |bound: u32| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            u32::try_from(state % u64::from(bound)).unwrap_or(0)
        };
        for capacity in 0..24 {
            for _ in 0..16 {
                let mut terms = Source::new(capacity);
                let mut model = Vec::new();
                let room = usize::try_from(capacity).unwrap_or(0);
                for _ in 0..64 {
                    let at = next(capacity + 2);
                    let known = model
                        .get(usize::try_from(at).unwrap_or(usize::MAX))
                        .copied();
                    let full = model.len() >= room;
                    let id = u32::try_from(model.len()).unwrap_or(u32::MAX);
                    match next(5) {
                        0 => {
                            let wanted = match known {
                                None => Err(Code::from(Fail::Invalid)),
                                Some(_) if full => Err(Code::from(Fail::Nodes)),
                                Some(_) => Ok(id),
                            };
                            assert_eq!(terms.alias(at), wanted);
                            if wanted.is_ok() {
                                model.extend(known);
                            }
                        }
                        1 => {
                            let added = terms.push_export(&levels, ExportNode::Alias(ExportId(at)));
                            let fits = known.is_some() && !full;
                            assert_eq!(added, fits.then_some(ExportId(id)));
                            if fits {
                                model.extend(known);
                            }
                        }
                        2 => {
                            let term = terms.shape(Node::BVar(at));
                            let added = term.and_then(|term| terms.append(term));
                            assert_eq!(added.is_ok(), !full);
                            model.extend(added);
                        }
                        3 => {
                            let id = LitId(next(8));
                            for literal in [Literal::Nat(id), Literal::Str(id), Literal::Bytes(id)]
                            {
                                let node = ExportNode::Lit(literal);
                                assert_eq!(terms.push_export(&levels, node), None);
                            }
                            let fresh = ExportNode::Lit(Literal::Nat(LitId(1 << 31)));
                            assert_eq!(terms.push_export(&levels, fresh), None);
                            let node = ExportNode::Const(NameId(0), ConstArgsId(at + 1));
                            assert_eq!(terms.push_export(&levels, node), None);
                        }
                        _ => {
                            let added = terms.push_export(&levels, ExportNode::BVar(at));
                            assert_eq!(added, (!full).then_some(ExportId(id)));
                            if added.is_some() {
                                model.extend(terms.exported(id));
                            }
                        }
                    }
                    assert_eq!(terms.export_len(), model.len());
                    assert!(terms.base_len() <= terms.export_len());
                    assert!(terms.export_len() <= room);
                    for (at, &term) in (0..).zip(&model) {
                        assert_eq!(terms.exported(at), Some(term));
                    }
                }
            }
        }
    }
}
