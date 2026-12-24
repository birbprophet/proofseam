use super::table::index;
use super::term::{Node, Term, TermId, Terms};
use crate::expr::{ConstArgsId, ExportId, ExportNode, ExprId, LitId, Literal};
use crate::level::{LevelArena, LevelId};
use crate::nat::Nat;

#[derive(Clone, Copy, Debug)]
pub struct Binding {
    pub is_forall: bool,
    pub ty: u32,
    pub body: u32,
}

pub trait Records {
    fn application(&mut self, at: usize) -> Option<(u32, u32)>;
    fn binding(&mut self, at: usize) -> Option<Binding>;
}

impl Terms {
    #[must_use]
    pub fn source(max_export: u32, max_scratch: u32) -> Self {
        Self::new(max_export, max_scratch, true)
    }

    #[must_use]
    pub fn owns(&self, at: TermId) -> bool {
        at.is_base() && index(at.0) < self.base_len()
    }

    #[must_use]
    pub const fn export_len(&self) -> usize {
        self.exported_len()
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
        self.exported(id.0).is_some_and(|at| self.get(at).closed())
    }

    #[inline]
    fn export(&mut self, term: Term) -> Option<ExportId> {
        let id = u32::try_from(self.export_len()).ok()?;
        self.append(term).ok()?;
        Some(ExportId(id))
    }

    fn keep(&mut self, node: Node) -> Option<ExportId> {
        let known = match node {
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => self.refer(a) && self.refer(b),
            Node::Let(a, b, c) => self.refer(a) && self.refer(b) && self.refer(c),
            Node::Proj { value, .. } => self.refer(value),
            Node::Nat(id) => TermId(id).is_base(),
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
        self.keep(Node::App(self.exported(function.0)?, self.exported(arg.0)?))
    }

    #[inline]
    pub fn append_run(&mut self, most: usize, records: &mut impl Records) -> Option<usize> {
        let room = self.capacity().saturating_sub(self.export_len());
        let most = most.min(room);
        if self.has_exports() {
            return self.append_mapped(most, records);
        }
        let mut base = self.lend_base();
        let mut count = 0_usize;
        let mut whole = true;
        while count < most {
            let term = if let Some((f, x)) = records.application(base.len()) {
                self.applied(&mut base, f, x)
            } else if let Some(binding) = records.binding(base.len()) {
                self.bound_term(&mut base, binding)
            } else {
                break;
            };
            let Some(term) = term else {
                whole = false;
                break;
            };
            base.push(term);
            count = count.wrapping_add(1);
        }
        self.return_base(base);
        whole.then_some(count)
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
        self.keep(Node::Lam(self.exported(ty.0)?, self.exported(body.0)?))
    }

    pub fn push_forall(&mut self, ty: ExportId, body: ExportId) -> Option<ExportId> {
        self.keep(Node::Pi(self.exported(ty.0)?, self.exported(body.0)?))
    }

    pub fn push_export(&mut self, levels: &LevelArena, node: ExportNode) -> Option<ExportId> {
        let node = match node {
            ExportNode::App(function, arg) => return self.push_app(function, arg),
            ExportNode::Lam(ty, body) => return self.push_lam(ty, body),
            ExportNode::Forall(ty, body) => return self.push_forall(ty, body),
            ExportNode::Alias(inner) => return self.alias(inner.0).ok().map(ExportId),
            ExportNode::Sort(level) => {
                let term = self.describe(levels, Node::Sort(level)).ok()?;
                return self.export(term);
            }
            ExportNode::Const(name, ConstArgsId(args)) => {
                let node = Node::Const { name, levels: args };
                let term = self.describe(levels, node).ok()?;
                return self.export(term);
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
        self.level_list(args).ok().map(ConstArgsId)
    }

    pub fn intern_nat(&mut self, value: Nat) -> Option<Literal> {
        let id = self.base_nat(value).ok()?;
        Some(Literal::Nat(LitId(id)))
    }

    pub fn intern_text(&mut self, text: &str) -> Option<LitId> {
        self.string(text).ok().map(LitId)
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::super::fail::{Code, Fail};
    use super::super::term::{Node, Terms};
    use crate::expr::{ConstArgsId, ExportId, ExportNode, LitId, Literal};
    use crate::level::{LevelArena, NameId};
    use crate::nat::Nat;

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
                let mut terms = Terms::source(capacity, capacity);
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
                            let nat = terms.nat(Nat::from_u64(0)).map(LitId);
                            if let Ok(nat) = nat {
                                let node = ExportNode::Lit(Literal::Nat(nat));
                                assert_eq!(terms.push_export(&levels, node), None);
                            }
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
