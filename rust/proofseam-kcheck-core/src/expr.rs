use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use crate::level::{LevelId, NameId};
use crate::nat::Nat;
use crate::table::{HashMixer, InternTable, can_allocate_id};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ExprId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct FVarId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct LitId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ConstArgsId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
#[repr(u8)]
pub enum BinderInfo {
    Default = 0,
    Implicit = 1,
    StrictImplicit = 2,
    InstImplicit = 3,
}

impl BinderInfo {
    const fn tag(self) -> u8 {
        match self {
            Self::Default => 0,
            Self::Implicit => 1,
            Self::StrictImplicit => 2,
            Self::InstImplicit => 3,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Literal {
    Nat(LitId),
    Str(LitId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Expr {
    BVar(u32),
    FVar(FVarId),
    Sort(LevelId),
    Const {
        name: NameId,
        levels: ConstArgsId,
    },
    App {
        fn_expr: ExprId,
        arg_expr: ExprId,
    },
    Lam {
        name: NameId,
        ty: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    },
    Forall {
        name: NameId,
        ty: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    },
    Let {
        name: NameId,
        ty: ExprId,
        val: ExprId,
        body: ExprId,
        non_dep: bool,
    },
    Lit(Literal),
    Proj {
        type_name: NameId,
        idx: u32,
        struct_expr: ExprId,
    },
    MData {
        expr: ExprId,
    },
}

const _: () = assert!(core::mem::size_of::<Expr>() <= 24);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ExprMeta {
    loose_mask: u32,
    has_high: bool,
    has_fvar: bool,
}

impl ExprMeta {
    const CLOSED: Self = Self {
        loose_mask: 0,
        has_high: false,
        has_fvar: false,
    };

    const FVAR: Self = Self {
        loose_mask: 0,
        has_high: false,
        has_fvar: true,
    };

    const fn is_closed(self) -> bool {
        self.loose_mask == 0 && !self.has_high
    }

    const fn merge(self, other: Self) -> Self {
        Self {
            loose_mask: self.loose_mask | other.loose_mask,
            has_high: self.has_high || other.has_high,
            has_fvar: self.has_fvar || other.has_fvar,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ExprArena {
    nodes: Vec<Expr>,
    meta: Vec<ExprMeta>,
    high_bvars: BTreeMap<ExprId, Vec<u32>>,
    intern: InternTable,
    level_lists: Vec<Vec<LevelId>>,
    level_list_intern: InternTable,
    nat_lits: Vec<Nat>,
    nat_lit_intern: InternTable,
    str_lits: Vec<String>,
    str_lit_intern: InternTable,
}

impl Default for ExprArena {
    fn default() -> Self {
        Self::new()
    }
}

impl ExprArena {
    #[must_use]
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            meta: Vec::new(),
            high_bvars: BTreeMap::new(),
            intern: InternTable::new(),
            level_lists: Vec::new(),
            level_list_intern: InternTable::new(),
            nat_lits: Vec::new(),
            nat_lit_intern: InternTable::new(),
            str_lits: Vec::new(),
            str_lit_intern: InternTable::new(),
        }
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.nodes.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[must_use]
    pub fn get(&self, id: ExprId) -> Option<Expr> {
        let idx = usize::try_from(id.0).ok()?;
        self.nodes.get(idx).copied()
    }

    #[must_use]
    pub fn get_levels(&self, id: ConstArgsId) -> Option<&[LevelId]> {
        let idx = usize::try_from(id.0).ok()?;
        self.level_lists.get(idx).map(Vec::as_slice)
    }

    #[must_use]
    pub fn get_nat_lit(&self, id: LitId) -> Option<&Nat> {
        let idx = usize::try_from(id.0).ok()?;
        self.nat_lits.get(idx)
    }

    #[must_use]
    pub fn get_str_lit(&self, id: LitId) -> Option<&str> {
        let idx = usize::try_from(id.0).ok()?;
        self.str_lits.get(idx).map(String::as_str)
    }

    #[must_use]
    pub fn is_closed(&self, id: ExprId) -> bool {
        self.get_meta(id).is_some_and(ExprMeta::is_closed)
    }

    #[must_use]
    pub fn loose_bvar_mask(&self, id: ExprId) -> Option<u32> {
        self.get_meta(id).map(|m| m.loose_mask)
    }

    #[must_use]
    pub fn has_high_bvar(&self, id: ExprId) -> bool {
        self.get_meta(id).is_some_and(|m| m.has_high)
    }

    #[must_use]
    pub fn has_fvar(&self, id: ExprId) -> bool {
        self.get_meta(id).is_some_and(|m| m.has_fvar)
    }

    #[must_use]
    pub fn has_loose_bvar_ge(&self, id: ExprId, min_idx: u32) -> bool {
        let Some(meta) = self.get_meta(id) else {
            return false;
        };
        if meta.is_closed() {
            return false;
        }
        if min_idx < 32 {
            let mask = u32::MAX.wrapping_shl(min_idx);
            if (meta.loose_mask & mask) != 0 {
                return true;
            }
            return meta.has_high;
        }
        if !meta.has_high {
            return false;
        }
        self.high_bvars
            .get(&id)
            .is_some_and(|list| list.last().is_some_and(|&max_bvar| max_bvar >= min_idx))
    }

    #[must_use]
    pub fn has_loose_bvar(&self, id: ExprId, idx: u32) -> bool {
        let Some(meta) = self.get_meta(id) else {
            return false;
        };
        if idx < 32 {
            return (meta.loose_mask & 1_u32.wrapping_shl(idx)) != 0;
        }
        if !meta.has_high {
            return false;
        }
        self.high_bvars
            .get(&id)
            .is_some_and(|list| list.binary_search(&idx).is_ok())
    }

    pub fn bvar(&mut self, idx: u32) -> Option<ExprId> {
        let (meta, high) = if idx < 32 {
            (
                ExprMeta {
                    loose_mask: 1_u32.wrapping_shl(idx),
                    has_high: false,
                    has_fvar: false,
                },
                None,
            )
        } else {
            (
                ExprMeta {
                    loose_mask: 0,
                    has_high: true,
                    has_fvar: false,
                },
                Some(alloc::vec![idx]),
            )
        };
        self.intern_expr(Expr::BVar(idx), meta, high)
    }

    pub fn fvar(&mut self, id: FVarId) -> Option<ExprId> {
        self.intern_expr(Expr::FVar(id), ExprMeta::FVAR, None)
    }

    pub fn sort(&mut self, level: LevelId) -> Option<ExprId> {
        self.intern_expr(Expr::Sort(level), ExprMeta::CLOSED, None)
    }

    pub fn const_expr(&mut self, name: NameId, levels: &[LevelId]) -> Option<ExprId> {
        let levels_id = self.intern_level_list(levels)?;
        self.intern_expr(
            Expr::Const {
                name,
                levels: levels_id,
            },
            ExprMeta::CLOSED,
            None,
        )
    }

    pub fn app(&mut self, fn_expr: ExprId, arg_expr: ExprId) -> Option<ExprId> {
        let fn_meta = self.get_meta(fn_expr)?;
        let arg_meta = self.get_meta(arg_expr)?;
        let meta = fn_meta.merge(arg_meta);
        let high = merge_high(
            self.high_bvars.get(&fn_expr).map(Vec::as_slice),
            self.high_bvars.get(&arg_expr).map(Vec::as_slice),
        );
        self.intern_expr(Expr::App { fn_expr, arg_expr }, meta, high)
    }

    pub fn lam(
        &mut self,
        name: NameId,
        ty: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    ) -> Option<ExprId> {
        let (meta, high) = self.combine_binder(ty, body)?;
        self.intern_expr(
            Expr::Lam {
                name,
                ty,
                body,
                binder_info,
            },
            meta,
            high,
        )
    }

    pub fn forall(
        &mut self,
        name: NameId,
        ty: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    ) -> Option<ExprId> {
        let (meta, high) = self.combine_binder(ty, body)?;
        self.intern_expr(
            Expr::Forall {
                name,
                ty,
                body,
                binder_info,
            },
            meta,
            high,
        )
    }

    pub fn let_expr(
        &mut self,
        name: NameId,
        ty: ExprId,
        val: ExprId,
        body: ExprId,
        non_dep: bool,
    ) -> Option<ExprId> {
        let ty_meta = self.get_meta(ty)?;
        let val_meta = self.get_meta(val)?;
        let (body_meta, body_high) = self.shift_binder(body)?;
        let outer_high = merge_high(
            self.high_bvars.get(&ty).map(Vec::as_slice),
            self.high_bvars.get(&val).map(Vec::as_slice),
        );
        let high = merge_high(outer_high.as_deref(), body_high.as_deref());
        let meta = ty_meta.merge(val_meta).merge(body_meta);
        self.intern_expr(
            Expr::Let {
                name,
                ty,
                val,
                body,
                non_dep,
            },
            meta,
            high,
        )
    }

    pub fn nat_lit(&mut self, value: Nat) -> Option<ExprId> {
        let lit_id = self.intern_nat_lit(value)?;
        self.intern_expr(Expr::Lit(Literal::Nat(lit_id)), ExprMeta::CLOSED, None)
    }

    pub fn str_lit(&mut self, value: String) -> Option<ExprId> {
        let lit_id = self.intern_str_lit(value)?;
        self.intern_expr(Expr::Lit(Literal::Str(lit_id)), ExprMeta::CLOSED, None)
    }

    pub fn proj(&mut self, type_name: NameId, idx: u32, struct_expr: ExprId) -> Option<ExprId> {
        let meta = self.get_meta(struct_expr)?;
        let high = self.high_bvars.get(&struct_expr).cloned();
        self.intern_expr(
            Expr::Proj {
                type_name,
                idx,
                struct_expr,
            },
            meta,
            high,
        )
    }

    pub fn mdata(&mut self, expr: ExprId) -> Option<ExprId> {
        let meta = self.get_meta(expr)?;
        let high = self.high_bvars.get(&expr).cloned();
        self.intern_expr(Expr::MData { expr }, meta, high)
    }

    fn get_meta(&self, id: ExprId) -> Option<ExprMeta> {
        let idx = usize::try_from(id.0).ok()?;
        self.meta.get(idx).copied()
    }

    fn shift_binder(&self, body: ExprId) -> Option<(ExprMeta, Option<Vec<u32>>)> {
        let body_meta = self.get_meta(body)?;
        let mut mask = body_meta.loose_mask.wrapping_shr(1);
        if !body_meta.has_high {
            return Some((
                ExprMeta {
                    loose_mask: mask,
                    has_high: false,
                    has_fvar: body_meta.has_fvar,
                },
                None,
            ));
        }
        let mut shifted_high = Vec::new();
        if let Some(high) = self.high_bvars.get(&body) {
            for &idx in high {
                let shifted = idx.saturating_sub(1);
                if shifted < 32 {
                    mask |= 1_u32.wrapping_shl(shifted);
                } else {
                    shifted_high.push(shifted);
                }
            }
        }
        let has_high = !shifted_high.is_empty();
        let high_opt = has_high.then_some(shifted_high);
        Some((
            ExprMeta {
                loose_mask: mask,
                has_high,
                has_fvar: body_meta.has_fvar,
            },
            high_opt,
        ))
    }

    fn combine_binder(&self, ty: ExprId, body: ExprId) -> Option<(ExprMeta, Option<Vec<u32>>)> {
        let ty_meta = self.get_meta(ty)?;
        let (body_meta, body_high) = self.shift_binder(body)?;
        let high = merge_high(
            self.high_bvars.get(&ty).map(Vec::as_slice),
            body_high.as_deref(),
        );
        Some((ty_meta.merge(body_meta), high))
    }

    fn intern_expr(
        &mut self,
        node: Expr,
        meta: ExprMeta,
        high: Option<Vec<u32>>,
    ) -> Option<ExprId> {
        let hash = hash_expr(node);
        let nodes = &self.nodes;
        if let Some(existing) = self.intern.find(hash, |id| {
            usize::try_from(id)
                .ok()
                .and_then(|idx| nodes.get(idx))
                .copied()
                == Some(node)
        }) {
            return Some(ExprId(existing));
        }
        if !can_allocate_id(self.nodes.len()) {
            return None;
        }
        let id = u32::try_from(self.nodes.len()).ok()?;
        let expr_id = ExprId(id);
        self.nodes.push(node);
        self.meta.push(meta);
        let nodes_ref = &self.nodes;
        if !self.intern.insert(id, hash, |existing| {
            usize::try_from(existing)
                .ok()
                .and_then(|idx| nodes_ref.get(idx))
                .copied()
                .map_or(0, hash_expr)
        }) {
            self.nodes.pop();
            self.meta.pop();
            return None;
        }
        if let Some(list) = high {
            self.high_bvars.insert(expr_id, list);
        }
        Some(expr_id)
    }

    fn intern_level_list(&mut self, levels: &[LevelId]) -> Option<ConstArgsId> {
        let hash = hash_level_list(levels);
        let lists = &self.level_lists;
        if let Some(existing) = self.level_list_intern.find(hash, |id| {
            usize::try_from(id)
                .ok()
                .and_then(|idx| lists.get(idx))
                .map(Vec::as_slice)
                == Some(levels)
        }) {
            return Some(ConstArgsId(existing));
        }
        if !can_allocate_id(self.level_lists.len()) {
            return None;
        }
        let id = u32::try_from(self.level_lists.len()).ok()?;
        self.level_lists.push(levels.to_vec());
        let lists_ref = &self.level_lists;
        if !self.level_list_intern.insert(id, hash, |existing| {
            usize::try_from(existing)
                .ok()
                .and_then(|idx| lists_ref.get(idx))
                .map_or(0, |v| hash_level_list(v.as_slice()))
        }) {
            self.level_lists.pop();
            return None;
        }
        Some(ConstArgsId(id))
    }

    fn intern_nat_lit(&mut self, value: Nat) -> Option<LitId> {
        let hash = hash_nat(&value);
        let lits = &self.nat_lits;
        if let Some(existing) = self.nat_lit_intern.find(hash, |id| {
            usize::try_from(id).ok().and_then(|i| lits.get(i)) == Some(&value)
        }) {
            return Some(LitId(existing));
        }
        if !can_allocate_id(self.nat_lits.len()) {
            return None;
        }
        let id = u32::try_from(self.nat_lits.len()).ok()?;
        self.nat_lits.push(value);
        let lits_ref = &self.nat_lits;
        if !self.nat_lit_intern.insert(id, hash, |existing| {
            usize::try_from(existing)
                .ok()
                .and_then(|i| lits_ref.get(i))
                .map_or(0, hash_nat)
        }) {
            self.nat_lits.pop();
            return None;
        }
        Some(LitId(id))
    }

    fn intern_str_lit(&mut self, value: String) -> Option<LitId> {
        let hash = hash_str(&value);
        let lits = &self.str_lits;
        if let Some(existing) = self.str_lit_intern.find(hash, |id| {
            usize::try_from(id)
                .ok()
                .and_then(|i| lits.get(i))
                .map(String::as_str)
                == Some(value.as_str())
        }) {
            return Some(LitId(existing));
        }
        if !can_allocate_id(self.str_lits.len()) {
            return None;
        }
        let id = u32::try_from(self.str_lits.len()).ok()?;
        self.str_lits.push(value);
        let lits_ref = &self.str_lits;
        if !self.str_lit_intern.insert(id, hash, |existing| {
            usize::try_from(existing)
                .ok()
                .and_then(|i| lits_ref.get(i))
                .map_or(0, |s| hash_str(s.as_str()))
        }) {
            self.str_lits.pop();
            return None;
        }
        Some(LitId(id))
    }
}

fn merge_high(lhs: Option<&[u32]>, rhs: Option<&[u32]>) -> Option<Vec<u32>> {
    match (lhs, rhs) {
        (None, None) => None,
        (Some(a), None) => Some(a.to_vec()),
        (None, Some(b)) => Some(b.to_vec()),
        (Some(a), Some(b)) => {
            let mut merged = Vec::with_capacity(a.len().saturating_add(b.len()));
            let mut i = 0_usize;
            let mut j = 0_usize;
            while i < a.len() && j < b.len() {
                let Some(&va) = a.get(i) else { break };
                let Some(&vb) = b.get(j) else { break };
                match va.cmp(&vb) {
                    core::cmp::Ordering::Less => {
                        merged.push(va);
                        i = i.saturating_add(1);
                    }
                    core::cmp::Ordering::Greater => {
                        merged.push(vb);
                        j = j.saturating_add(1);
                    }
                    core::cmp::Ordering::Equal => {
                        merged.push(va);
                        i = i.saturating_add(1);
                        j = j.saturating_add(1);
                    }
                }
            }
            if let Some(rest) = a.get(i..) {
                merged.extend_from_slice(rest);
            }
            if let Some(rest) = b.get(j..) {
                merged.extend_from_slice(rest);
            }
            (!merged.is_empty()).then_some(merged)
        }
    }
}

fn hash_expr(node: Expr) -> u64 {
    let mut mixer = HashMixer::new(0x4558_5052_u64);
    match node {
        Expr::BVar(idx) => {
            mixer.mix_u8(0);
            mixer.mix_u32(idx);
        }
        Expr::FVar(id) => {
            mixer.mix_u8(11);
            mixer.mix_u32(id.0);
        }
        Expr::Sort(level) => {
            mixer.mix_u8(1);
            mixer.mix_u32(level.0);
        }
        Expr::Const { name, levels } => {
            mixer.mix_u8(2);
            mixer.mix_u32(name.0);
            mixer.mix_u32(levels.0);
        }
        Expr::App { fn_expr, arg_expr } => {
            mixer.mix_u8(3);
            mixer.mix_u32(fn_expr.0);
            mixer.mix_u32(arg_expr.0);
        }
        Expr::Lam {
            name,
            ty,
            body,
            binder_info,
        } => {
            mixer.mix_u8(4);
            mixer.mix_u32(name.0);
            mixer.mix_u32(ty.0);
            mixer.mix_u32(body.0);
            mixer.mix_u8(binder_info.tag());
        }
        Expr::Forall {
            name,
            ty,
            body,
            binder_info,
        } => {
            mixer.mix_u8(5);
            mixer.mix_u32(name.0);
            mixer.mix_u32(ty.0);
            mixer.mix_u32(body.0);
            mixer.mix_u8(binder_info.tag());
        }
        Expr::Let {
            name,
            ty,
            val,
            body,
            non_dep,
        } => {
            mixer.mix_u8(6);
            mixer.mix_u32(name.0);
            mixer.mix_u32(ty.0);
            mixer.mix_u32(val.0);
            mixer.mix_u32(body.0);
            mixer.mix_u8(u8::from(non_dep));
        }
        Expr::Lit(Literal::Nat(lit)) => {
            mixer.mix_u8(7);
            mixer.mix_u32(lit.0);
        }
        Expr::Lit(Literal::Str(lit)) => {
            mixer.mix_u8(8);
            mixer.mix_u32(lit.0);
        }
        Expr::Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            mixer.mix_u8(9);
            mixer.mix_u32(type_name.0);
            mixer.mix_u32(idx);
            mixer.mix_u32(struct_expr.0);
        }
        Expr::MData { expr } => {
            mixer.mix_u8(10);
            mixer.mix_u32(expr.0);
        }
    }
    mixer.finish()
}

fn hash_level_list(levels: &[LevelId]) -> u64 {
    let mut mixer = HashMixer::new(0x4c49_5354_u64);
    mixer.mix_u64(u64::try_from(levels.len()).unwrap_or(u64::MAX));
    for lvl in levels {
        mixer.mix_u32(lvl.0);
    }
    mixer.finish()
}

fn hash_nat(value: &Nat) -> u64 {
    let mut mixer = HashMixer::new(0x4e41_544c_u64);
    for &limb in value.as_limbs() {
        mixer.mix_u64(limb);
    }
    mixer.finish()
}

fn hash_str(value: &str) -> u64 {
    let mut mixer = HashMixer::new(0x5354_524c_u64);
    mixer.mix_bytes(value.as_bytes());
    mixer.finish()
}

#[cfg(test)]
mod tests {
    use super::{BinderInfo, Expr, ExprArena};
    use crate::level::{LevelId, NameId};
    use crate::nat::Nat;

    #[test]
    fn expr_node_fits_in_24_bytes() {
        assert!(core::mem::size_of::<Expr>() <= 24);
    }

    #[test]
    fn hash_consing_deduplicates_exprs_and_literals() -> Result<(), &'static str> {
        let mut arena = ExprArena::new();
        let s0_a = arena.sort(LevelId(0)).ok_or("sort a failed")?;
        let s0_b = arena.sort(LevelId(0)).ok_or("sort b failed")?;
        assert_eq!(s0_a, s0_b);

        let c_a = arena
            .const_expr(NameId(1), &[LevelId(0), LevelId(1)])
            .ok_or("const a failed")?;
        let c_b = arena
            .const_expr(NameId(1), &[LevelId(0), LevelId(1)])
            .ok_or("const b failed")?;
        let c_c = arena
            .const_expr(NameId(1), &[LevelId(1), LevelId(0)])
            .ok_or("const c failed")?;
        assert_eq!(c_a, c_b);
        assert_ne!(c_a, c_c);

        let n_a = arena.nat_lit(Nat::from_u64(99)).ok_or("nat a failed")?;
        let n_b = arena.nat_lit(Nat::from_u64(99)).ok_or("nat b failed")?;
        assert_eq!(n_a, n_b);

        let str_a = arena.str_lit("ok".into()).ok_or("str a failed")?;
        let str_b = arena.str_lit("ok".into()).ok_or("str b failed")?;
        assert_eq!(str_a, str_b);

        let app_a = arena.app(c_a, n_a).ok_or("app a failed")?;
        let app_b = arena.app(c_b, n_b).ok_or("app b failed")?;
        assert_eq!(app_a, app_b);
        Ok(())
    }

    #[test]
    fn loose_bvar_bitmask_and_high_bvar_accuracy() -> Result<(), &'static str> {
        let mut arena = ExprArena::new();
        let sort0 = arena.sort(LevelId(0)).ok_or("sort failed")?;
        let b0 = arena.bvar(0).ok_or("b0 failed")?;
        let b1 = arena.bvar(1).ok_or("b1 failed")?;
        let b31 = arena.bvar(31).ok_or("b31 failed")?;
        let b32 = arena.bvar(32).ok_or("b32 failed")?;
        let b35 = arena.bvar(35).ok_or("b35 failed")?;

        assert!(arena.is_closed(sort0));
        assert!(!arena.is_closed(b0));
        assert_eq!(arena.loose_bvar_mask(b0), Some(1));
        assert_eq!(arena.loose_bvar_mask(b1), Some(2));
        assert_eq!(arena.loose_bvar_mask(b31), Some(1_u32 << 31));
        assert_eq!(arena.loose_bvar_mask(b32), Some(0));
        assert!(arena.has_high_bvar(b32));
        assert!(arena.has_loose_bvar(b32, 32));
        assert!(!arena.has_loose_bvar(b32, 33));

        let id_fn = arena
            .lam(NameId(1), sort0, b0, BinderInfo::Default)
            .ok_or("lam failed")?;
        assert!(arena.is_closed(id_fn));
        assert_eq!(arena.loose_bvar_mask(id_fn), Some(0));

        let body_0_1 = arena.app(b0, b1).ok_or("app failed")?;
        assert_eq!(arena.loose_bvar_mask(body_0_1), Some(0b11));
        let lam_open = arena
            .forall(NameId(1), sort0, body_0_1, BinderInfo::Default)
            .ok_or("forall failed")?;
        assert!(!arena.is_closed(lam_open));
        assert_eq!(arena.loose_bvar_mask(lam_open), Some(0b01));

        let let_expr = arena
            .let_expr(NameId(1), b1, sort0, body_0_1, false)
            .ok_or("let failed")?;
        assert_eq!(arena.loose_bvar_mask(let_expr), Some(0b11));

        let high_pair = arena.app(b32, b35).ok_or("high pair failed")?;
        let shifted = arena
            .lam(NameId(1), sort0, high_pair, BinderInfo::Default)
            .ok_or("shifted failed")?;
        assert!(!arena.is_closed(shifted));
        assert_eq!(arena.loose_bvar_mask(shifted), Some(1_u32 << 31));
        assert!(arena.has_high_bvar(shifted));
        assert!(arena.has_loose_bvar(shifted, 31));
        assert!(arena.has_loose_bvar(shifted, 34));
        assert!(!arena.has_loose_bvar(shifted, 32));
        assert!(!arena.has_loose_bvar(shifted, 35));

        let shifted_b32_only = arena
            .lam(NameId(1), sort0, b32, BinderInfo::Default)
            .ok_or("shifted 32 failed")?;
        assert_eq!(arena.loose_bvar_mask(shifted_b32_only), Some(1_u32 << 31));
        assert!(!arena.has_high_bvar(shifted_b32_only));
        Ok(())
    }
}
