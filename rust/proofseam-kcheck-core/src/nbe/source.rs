use alloc::string::String;
use alloc::vec::Vec;

use super::copies::origins::Origins;
use super::fail::{Code, Fail};
use super::table::{Interner, hash1, hash2, index, pair};
use super::term::{Base, Measured, Meta, Node, SCRATCH, Term, TermId, admit, spare};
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
    exports: Option<Vec<TermId>>,
    base: Base,
    origins: Origins,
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
            origins: Origins::default(),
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

    pub(super) fn forgo_outlines(&mut self) {
        self.origins.give_up();
    }

    pub(super) fn seal(&mut self) {
        self.origins.settle(&mut self.base);
        self.origins.seal();
        #[cfg(feature = "verify-caches")]
        self.origins.audit(&self.base);
    }

    #[must_use]
    pub const fn origins(&self) -> &Origins {
        &self.origins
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
    pub const fn export_len(&self) -> usize {
        match &self.exports {
            None => self.base.len(),
            Some(exports) => exports.len(),
        }
    }

    #[must_use]
    pub const fn room(&self) -> usize {
        self.max_nodes.saturating_sub(self.export_len())
    }

    #[must_use]
    #[inline]
    pub fn exported(&self, id: u32) -> Option<TermId> {
        self.exports.as_ref().map_or_else(
            || (index(id) < self.base.len()).then_some(TermId(id)),
            |exports| exports.get(index(id)).copied(),
        )
    }

    pub fn alias(&mut self, id: u32) -> Result<u32, Code> {
        let at = self.exported(id).ok_or(Fail::Invalid)?;
        let next = self.admit(self.export_len())?;
        let len = u32::try_from(self.base.len()).map_err(|_| Fail::Nodes)?;
        let mut exports = self.exports.take().unwrap_or_default();
        let known = exports.len();
        let first = if known == 0 { index(len) } else { 0 };
        let room = spare(&mut exports, first.saturating_add(1));
        if room.is_some() {
            exports.extend((0..len).take(first).map(TermId));
            exports.push(at);
        }
        self.exports = Some(exports).filter(|exports| !exports.is_empty());
        room.ok_or(Fail::Nodes)?;
        Ok(next)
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
        let id = self.admit(self.base.len())?;
        if let Some(exports) = &mut self.exports {
            spare(exports, 1).ok_or(Fail::Nodes)?;
        }
        self.base.push(&term).ok_or(Fail::Nodes)?;
        let origins = &mut self.origins;
        self.base.enlist(origins, id).ok_or(Fail::Invalid)?;
        if self.origins.full() {
            self.origins.settle(&mut self.base);
        }
        if let Some(exports) = &mut self.exports {
            exports.push(TermId(id));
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
        let known = match node {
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
        self.keep(Node::app(self.exported(function.0)?, self.exported(arg.0)?))
    }

    #[inline(never)]
    fn bind<const OUTLINED: bool>(&mut self, base: &mut Base, found: Binding) -> Option<()> {
        let parts = (found.ty, found.body, found.is_forall);
        base.bind::<OUTLINED>(&mut self.meta, &mut self.origins, parts)
    }

    #[inline]
    pub fn append_run(&mut self, most: usize, records: &mut impl Records) -> Option<usize> {
        let most = most.min(self.room());
        if self.exports.is_some() {
            return self.append_mapped(most, records);
        }
        if self.origins.live() {
            self.append_all::<true>(most, records)
        } else {
            self.append_all::<false>(most, records)
        }
    }

    #[inline]
    fn append_all<const OUTLINED: bool>(
        &mut self,
        most: usize,
        records: &mut impl Records,
    ) -> Option<usize> {
        let mut base = core::mem::take(&mut self.base);
        let mut count = 0_usize;
        let mut whole = Some(());
        while count < most {
            if count.is_multiple_of(GATHERED) {
                whole = base.open(GATHERED.min(most.wrapping_sub(count)));
                if whole.is_none() {
                    break;
                }
                base.gather(records.ahead(GATHERED));
                if OUTLINED && self.origins.full() {
                    self.origins.settle(&mut base);
                }
            }
            let at = base.len();
            whole = if let Some(parts) = records.application(at) {
                base.apply::<OUTLINED>(&mut self.meta, &mut self.origins, parts)
            } else if let Some(binding) = records.binding(at) {
                self.bind::<OUTLINED>(&mut base, binding)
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
        for count in 0..most {
            let at = self.export_len();
            if let Some((f, x)) = records.application(at) {
                self.push_app(ExportId(f), ExportId(x))?;
            } else if let Some(found) = records.binding(at) {
                let (ty, body) = (ExportId(found.ty), ExportId(found.body));
                if found.is_forall {
                    self.push_forall(ty, body)?;
                } else {
                    self.push_lam(ty, body)?;
                }
            } else {
                return Some(count);
            }
        }
        Some(most)
    }

    pub fn push_lam(&mut self, ty: ExportId, body: ExportId) -> Option<ExportId> {
        self.keep(Node::lam(self.exported(ty.0)?, self.exported(body.0)?))
    }

    pub fn push_forall(&mut self, ty: ExportId, body: ExportId) -> Option<ExportId> {
        self.keep(Node::pi(self.exported(ty.0)?, self.exported(body.0)?))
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
            ExportNode::Let(ty, value, body) => Node::Let(
                self.exported(ty.0)?,
                self.exported(value.0)?,
                self.exported(body.0)?,
            ),
            ExportNode::Proj(name, idx, value) => Node::Proj {
                name,
                idx,
                value: self.exported(value.0)?,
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
        spare(&mut self.nats, 1).ok_or(Fail::Nodes)?;
        self.known_nats.ready().ok_or(Fail::Nodes)?;
        self.meta.charge(value.as_limbs().len().saturating_mul(8))?;
        let id = self.admit(self.nats.len())?;
        self.known_nats.add(hash, id).ok_or(Fail::Nodes)?;
        self.nats.push(value);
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
        let mut text = String::new();
        text.try_reserve_exact(value.len())
            .map_err(|_| Fail::Nodes)?;
        text.push_str(value);
        spare(&mut self.strings, 1).ok_or(Fail::Nodes)?;
        self.known_strings.ready().ok_or(Fail::Nodes)?;
        self.meta.charge(value.len())?;
        let id = self.admit(self.strings.len())?;
        self.known_strings.add(hash, id).ok_or(Fail::Nodes)?;
        self.strings.push(text);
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
