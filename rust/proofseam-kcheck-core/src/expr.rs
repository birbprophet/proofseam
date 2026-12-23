use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, Ordering};

use crate::level::{LevelId, NameId};
use crate::nat::Nat;
use crate::table::{Entry, HashMixer, InternTable, hash_words, pair_key};

mod export;

pub use export::{ExportId, ExportNode, Proof};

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

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Literal {
    Nat(LitId),
    Str(LitId),
    Bytes(LitId),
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

const FVAR_BIT: u32 = 1;
const LEVEL_BIT: u32 = 2;
const RANGE_SHIFT: u32 = 2;
const RANGE_MAX: u32 = u32::MAX >> RANGE_SHIFT;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct ExprMeta(u32);

impl ExprMeta {
    const fn new(range: u32, flags: u32) -> Self {
        let range = if range > RANGE_MAX { RANGE_MAX } else { range };
        Self(range.wrapping_shl(RANGE_SHIFT) | flags)
    }

    const fn range(self) -> u32 {
        self.0.wrapping_shr(RANGE_SHIFT)
    }

    const fn flags(self) -> u32 {
        self.0 & (FVAR_BIT | LEVEL_BIT)
    }

    const fn has(self, flag: u32) -> bool {
        self.0 & flag != 0
    }

    const fn merge(self, other: Self) -> Self {
        let range = if self.range() > other.range() {
            self.range()
        } else {
            other.range()
        };
        Self::new(range, self.flags() | other.flags())
    }

    const fn unbind(self) -> Self {
        if self.range() == RANGE_MAX {
            return self;
        }
        Self::new(self.range().saturating_sub(1), self.flags())
    }

    const fn reaches(self, idx: u32) -> bool {
        self.range() > idx || self.range() == RANGE_MAX
    }
}

static NEXT_EPOCH: AtomicU64 = AtomicU64::new(0);

fn next_epoch(counter: &AtomicU64) -> Option<u64> {
    counter
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |epoch| {
            epoch.checked_add(1)
        })
        .ok()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExprMark {
    epoch: u64,
    nodes: usize,
    level_lists: usize,
    nat_lits: usize,
    str_lits: usize,
    payload: usize,
    exports: usize,
}

#[derive(Debug)]
pub struct ExprArena {
    pub(crate) subst: crate::subst::Scratch,
    nodes: Vec<Expr>,
    meta: Vec<ExprMeta>,
    intern: InternTable,
    scoped: InternTable,
    scope: Option<usize>,
    opened: Option<ExprMark>,
    export: export::ExportStore,
    level_lists: Vec<Vec<LevelId>>,
    level_list_intern: InternTable,
    nat_lits: Vec<Nat>,
    nat_lit_intern: InternTable,
    str_lits: Vec<String>,
    str_lit_intern: InternTable,
    max_nodes: u32,
    payload: usize,
    pub(crate) fuel: u64,
}

impl Clone for ExprArena {
    fn clone(&self) -> Self {
        let mut copy = Self {
            subst: self.subst.clone(),
            nodes: self.nodes.clone(),
            meta: self.meta.clone(),
            intern: self.intern.clone(),
            scoped: InternTable::new(),
            scope: None,
            opened: None,
            export: self.export.clone(),
            level_lists: self.level_lists.clone(),
            level_list_intern: self.level_list_intern.clone(),
            nat_lits: self.nat_lits.clone(),
            nat_lit_intern: self.nat_lit_intern.clone(),
            str_lits: self.str_lits.clone(),
            str_lit_intern: self.str_lit_intern.clone(),
            max_nodes: self.max_nodes,
            payload: self.payload,
            fuel: self.fuel,
        };
        if self.scope.is_some() {
            let _ = copy.index_nodes();
            copy.export.commit_session();
        }
        copy
    }
}

impl Default for ExprArena {
    fn default() -> Self {
        Self::new()
    }
}

impl ExprArena {
    #[must_use]
    pub fn new() -> Self {
        Self::with_max_nodes(crate::limits::DEFAULT_MAX_NODES)
    }

    #[must_use]
    pub fn with_max_nodes(max_nodes: u32) -> Self {
        Self {
            max_nodes,
            payload: 0,
            fuel: u64::MAX,
            subst: crate::subst::Scratch::default(),
            nodes: Vec::new(),
            meta: Vec::new(),
            intern: InternTable::new(),
            scoped: InternTable::new(),
            scope: None,
            opened: None,
            export: export::ExportStore::default(),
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
    pub fn is_full(&self) -> bool {
        u32::try_from(self.nodes.len()).map_or(true, |len| len >= self.max_nodes)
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

    fn index_nodes(&mut self) -> Option<()> {
        for (at, &node) in self.nodes.iter().enumerate() {
            let known = self.nodes.get(..=at)?;
            let entry = self.intern.entry_hashed(known, &node, hash_expr(node))?;
            if let Entry::Vacant(slot) = entry {
                self.intern.occupy(slot, u32::try_from(at).ok()?)?;
            }
        }
        Some(())
    }

    pub fn open_scope(&mut self) -> ExprMark {
        let epoch = next_epoch(&NEXT_EPOCH);
        let mark = ExprMark {
            epoch: epoch.unwrap_or(u64::MAX),
            nodes: self.nodes.len(),
            level_lists: self.level_lists.len(),
            nat_lits: self.nat_lits.len(),
            str_lits: self.str_lits.len(),
            payload: self.payload,
            exports: self.export_len(),
        };
        if epoch.is_some() {
            self.scope = Some(mark.nodes);
            self.opened = Some(mark);
        }
        mark
    }

    const fn extends(&self, mark: &ExprMark) -> bool {
        self.nodes.len() >= mark.nodes
            && self.level_lists.len() >= mark.level_lists
            && self.nat_lits.len() >= mark.nat_lits
            && self.str_lits.len() >= mark.str_lits
            && self.payload >= mark.payload
            && self.export_len() == mark.exports
    }

    pub fn close_scope(&mut self, mark: ExprMark) -> Option<()> {
        if self.opened != Some(mark) || !self.extends(&mark) {
            return None;
        }
        if self.scope.take() != Some(mark.nodes) {
            return None;
        }
        self.scoped.clear(self.nodes.len().checked_sub(mark.nodes)?);
        self.nodes.truncate(mark.nodes);
        self.meta.truncate(mark.nodes);
        self.level_list_intern.rollback::<_, [LevelId]>(
            &mut self.level_lists,
            mark.level_lists,
            hash_level_list,
        )?;
        self.nat_lit_intern
            .rollback(&mut self.nat_lits, mark.nat_lits, hash_nat)?;
        self.str_lit_intern
            .rollback::<_, str>(&mut self.str_lits, mark.str_lits, hash_str)?;
        self.payload = mark.payload;
        self.export.end_session(mark.nodes)
    }

    pub(crate) const fn refuel(&mut self, fuel: u64) {
        self.fuel = fuel;
    }

    pub(crate) const fn burn(&mut self) -> bool {
        let Some(fuel) = self.fuel.checked_sub(1) else {
            return false;
        };
        self.fuel = fuel;
        true
    }

    fn charge(&mut self, bytes: usize) -> Option<()> {
        let payload = self.payload.checked_add(bytes)?;
        if payload > crate::limits::payload_limit(self.max_nodes) {
            return None;
        }
        self.payload = payload;
        Some(())
    }

    #[must_use]
    pub fn is_closed(&self, id: ExprId) -> bool {
        self.get_meta(id).is_some_and(|meta| meta.range() == 0)
    }

    #[must_use]
    pub fn has_fvar(&self, id: ExprId) -> bool {
        self.get_meta(id).is_some_and(|meta| meta.has(FVAR_BIT))
    }

    #[must_use]
    pub fn may_have_level_param(&self, id: ExprId) -> bool {
        self.get_meta(id).is_none_or(|meta| meta.has(LEVEL_BIT))
    }

    #[must_use]
    pub fn has_loose_bvar_ge(&self, id: ExprId, min_idx: u32) -> bool {
        self.get_meta(id).is_some_and(|meta| meta.reaches(min_idx))
    }

    #[must_use]
    pub fn has_loose_bvar(&self, id: ExprId, idx: u32) -> bool {
        let mut todo = vec![(id, idx)];
        let mut seen = BTreeSet::new();
        while let Some((cur, idx)) = todo.pop() {
            if !self.has_loose_bvar_ge(cur, idx) || !seen.insert((cur, idx)) {
                continue;
            }
            match self.get(cur) {
                Some(Expr::BVar(found)) if found == idx => return true,
                Some(Expr::App { fn_expr, arg_expr }) => {
                    todo.extend([(fn_expr, idx), (arg_expr, idx)]);
                }
                Some(Expr::Lam { ty, body, .. } | Expr::Forall { ty, body, .. }) => {
                    todo.push((ty, idx));
                    todo.extend(idx.checked_add(1).map(|next| (body, next)));
                }
                Some(Expr::Let { ty, val, body, .. }) => {
                    todo.extend([(ty, idx), (val, idx)]);
                    todo.extend(idx.checked_add(1).map(|next| (body, next)));
                }
                Some(Expr::Proj { struct_expr, .. } | Expr::MData { expr: struct_expr }) => {
                    todo.push((struct_expr, idx));
                }
                _ => {}
            }
        }
        false
    }

    pub fn bvar(&mut self, idx: u32) -> Option<ExprId> {
        self.intern_expr(Expr::BVar(idx))
    }

    pub fn fvar(&mut self, id: FVarId) -> Option<ExprId> {
        self.intern_expr(Expr::FVar(id))
    }

    pub fn sort(&mut self, level: LevelId) -> Option<ExprId> {
        self.intern_expr(Expr::Sort(level))
    }

    pub fn const_expr(&mut self, name: NameId, levels: &[LevelId]) -> Option<ExprId> {
        let levels = self.intern_levels(levels)?;
        self.intern_expr(Expr::Const { name, levels })
    }

    #[inline]
    pub fn intern_levels(&mut self, levels: &[LevelId]) -> Option<ConstArgsId> {
        let levels =
            match self
                .level_list_intern
                .entry(&self.level_lists, levels, hash_level_list)?
            {
                Entry::Occupied(id) => id,
                Entry::Vacant(slot) => {
                    self.charge(levels.len().saturating_mul(4).saturating_add(24))?;
                    self.level_list_intern
                        .insert(slot, &mut self.level_lists, levels.to_vec())?
                }
            };
        Some(ConstArgsId(levels))
    }

    pub fn app(&mut self, fn_expr: ExprId, arg_expr: ExprId) -> Option<ExprId> {
        self.intern_expr(Expr::App { fn_expr, arg_expr })
    }

    pub fn lam(
        &mut self,
        name: NameId,
        ty: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    ) -> Option<ExprId> {
        self.intern_expr(Expr::Lam {
            name,
            ty,
            body,
            binder_info,
        })
    }

    pub fn forall(
        &mut self,
        name: NameId,
        ty: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    ) -> Option<ExprId> {
        self.intern_expr(Expr::Forall {
            name,
            ty,
            body,
            binder_info,
        })
    }

    pub fn let_expr(
        &mut self,
        name: NameId,
        ty: ExprId,
        val: ExprId,
        body: ExprId,
        non_dep: bool,
    ) -> Option<ExprId> {
        self.intern_expr(Expr::Let {
            name,
            ty,
            val,
            body,
            non_dep,
        })
    }

    pub fn nat_lit(&mut self, value: Nat) -> Option<ExprId> {
        let literal = self.intern_nat(value)?;
        self.intern_expr(Expr::Lit(literal))
    }

    pub fn intern_nat(&mut self, value: Nat) -> Option<Literal> {
        let id = match self
            .nat_lit_intern
            .entry(&self.nat_lits, &value, hash_nat)?
        {
            Entry::Occupied(id) => id,
            Entry::Vacant(slot) => {
                self.charge(value.as_limbs().len().saturating_mul(8))?;
                self.nat_lit_intern
                    .insert(slot, &mut self.nat_lits, value)?
            }
        };
        Some(Literal::Nat(LitId(id)))
    }

    pub fn str_lit(&mut self, value: String) -> Option<ExprId> {
        self.intern_str(value.into())
    }

    pub fn intern_str(&mut self, value: alloc::borrow::Cow<'_, str>) -> Option<ExprId> {
        let id = self.intern_text(value)?;
        self.intern_expr(Expr::Lit(Literal::Str(id)))
    }

    pub fn bytes_lit(&mut self, hex: alloc::borrow::Cow<'_, str>) -> Option<ExprId> {
        if !is_byte_hex(&hex) {
            return None;
        }
        let id = self.intern_text(hex)?;
        self.intern_expr(Expr::Lit(Literal::Bytes(id)))
    }

    pub fn intern_text(&mut self, value: alloc::borrow::Cow<'_, str>) -> Option<LitId> {
        let id = match self
            .str_lit_intern
            .entry(&self.str_lits, value.as_ref(), hash_str)?
        {
            Entry::Occupied(id) => id,
            Entry::Vacant(slot) => {
                self.charge(value.len())?;
                self.str_lit_intern
                    .insert(slot, &mut self.str_lits, value.into_owned())?
            }
        };
        Some(LitId(id))
    }

    pub fn proj(&mut self, type_name: NameId, idx: u32, struct_expr: ExprId) -> Option<ExprId> {
        self.intern_expr(Expr::Proj {
            type_name,
            idx,
            struct_expr,
        })
    }

    pub fn mdata(&mut self, expr: ExprId) -> Option<ExprId> {
        self.intern_expr(Expr::MData { expr })
    }

    fn get_meta(&self, id: ExprId) -> Option<ExprMeta> {
        let idx = usize::try_from(id.0).ok()?;
        self.meta.get(idx).copied()
    }

    fn node_meta(&self, node: Expr) -> Option<ExprMeta> {
        Some(match node {
            Expr::BVar(idx) => ExprMeta::new(idx.saturating_add(1), 0),
            Expr::FVar(_) => ExprMeta::new(0, FVAR_BIT),
            Expr::Lit(_) => ExprMeta::default(),
            Expr::Sort(level) => ExprMeta::new(0, if level.0 == 0 { 0 } else { LEVEL_BIT }),
            Expr::Const { levels, .. } => {
                let empty = self.get_levels(levels)?.is_empty();
                ExprMeta::new(0, if empty { 0 } else { LEVEL_BIT })
            }
            Expr::App { fn_expr, arg_expr } => {
                self.get_meta(fn_expr)?.merge(self.get_meta(arg_expr)?)
            }
            Expr::Lam { ty, body, .. } | Expr::Forall { ty, body, .. } => {
                self.get_meta(ty)?.merge(self.get_meta(body)?.unbind())
            }
            Expr::Let { ty, val, body, .. } => self
                .get_meta(ty)?
                .merge(self.get_meta(val)?)
                .merge(self.get_meta(body)?.unbind()),
            Expr::Proj { struct_expr, .. } | Expr::MData { expr: struct_expr } => {
                self.get_meta(struct_expr)?
            }
        })
    }

    fn intern_expr(&mut self, node: Expr) -> Option<ExprId> {
        let base = self.scope.unwrap_or_default();
        let hash = hash_expr(node);
        if self.scope.is_some() && !is_scoped(node, base) {
            let known = self.intern.find(hash, |id| {
                self.get(ExprId(id)).is_some_and(|known| known == node)
            });
            if let Some(id) = known {
                return Some(ExprId(id));
            }
        }
        let table = if self.scope.is_some() {
            &mut self.scoped
        } else {
            &mut self.intern
        };
        let entry = table.entry_hashed(self.nodes.get(base..)?, &node, hash)?;
        let slot = match entry {
            Entry::Occupied(id) => {
                return id.checked_add(u32::try_from(base).ok()?).map(ExprId);
            }
            Entry::Vacant(slot) => slot,
        };
        let id = u32::try_from(self.nodes.len()).ok()?;
        if id >= self.max_nodes {
            return None;
        }
        let meta = self.node_meta(node)?;
        let table = if self.scope.is_some() {
            &mut self.scoped
        } else {
            &mut self.intern
        };
        table.occupy(slot, id.checked_sub(u32::try_from(base).ok()?)?)?;
        self.nodes.push(node);
        self.meta.push(meta);
        Some(ExprId(id))
    }
}

fn index_of(id: u32) -> Option<usize> {
    usize::try_from(id).ok()
}

#[must_use]
pub fn is_byte_hex(text: &str) -> bool {
    text.len().is_multiple_of(2) && text.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_scoped(node: Expr, base: usize) -> bool {
    let fresh = |id: ExprId| usize::try_from(id.0).is_ok_and(|id| id >= base);
    match node {
        Expr::FVar(_) => true,
        Expr::App { fn_expr, arg_expr } => fresh(fn_expr) || fresh(arg_expr),
        Expr::Lam { ty, body, .. } | Expr::Forall { ty, body, .. } => fresh(ty) || fresh(body),
        Expr::Let { ty, val, body, .. } => fresh(ty) || fresh(val) || fresh(body),
        Expr::Proj { struct_expr, .. } | Expr::MData { expr: struct_expr } => fresh(struct_expr),
        Expr::BVar(_) | Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => false,
    }
}

fn hash_expr(node: Expr) -> u64 {
    let (tag, a, b, c) = match node {
        Expr::BVar(idx) => (0, idx, 0, 0),
        Expr::Sort(level) => (1, level.0, 0, 0),
        Expr::Const { name, levels } => (2, name.0, levels.0, 0),
        Expr::App { fn_expr, arg_expr } => (3, fn_expr.0, arg_expr.0, 0),
        Expr::Lam { ty, body, .. } => (4, ty.0, body.0, 0),
        Expr::Forall { ty, body, .. } => (5, ty.0, body.0, 0),
        Expr::Let { ty, val, body, .. } => (6, ty.0, val.0, body.0),
        Expr::Lit(Literal::Nat(lit)) => (7, lit.0, 0, 0),
        Expr::Lit(Literal::Str(lit)) => (8, lit.0, 0, 0),
        Expr::Lit(Literal::Bytes(lit)) => (12, lit.0, 0, 0),
        Expr::Proj {
            type_name,
            idx,
            struct_expr,
        } => (9, type_name.0, idx, struct_expr.0),
        Expr::MData { expr } => (10, expr.0, 0, 0),
        Expr::FVar(id) => (11, id.0, 0, 0),
    };
    hash_words(pair_key(a, b), pair_key(tag, c))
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
    use core::sync::atomic::AtomicU64;

    use super::{BinderInfo, Expr, ExprArena, ExprId, next_epoch};
    use crate::level::{LevelId, NameId};
    use crate::nat::Nat;

    fn loose(arena: &ExprArena, id: ExprId) -> alloc::vec::Vec<u32> {
        (0..40)
            .filter(|&idx| arena.has_loose_bvar(id, idx))
            .collect()
    }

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
    fn loose_bvar_queries_are_exact() -> Result<(), &'static str> {
        let mut arena = ExprArena::new();
        let sort0 = arena.sort(LevelId(0)).ok_or("sort failed")?;
        let b0 = arena.bvar(0).ok_or("b0 failed")?;
        let b1 = arena.bvar(1).ok_or("b1 failed")?;
        let b31 = arena.bvar(31).ok_or("b31 failed")?;
        let b32 = arena.bvar(32).ok_or("b32 failed")?;
        let b35 = arena.bvar(35).ok_or("b35 failed")?;

        assert!(arena.is_closed(sort0));
        assert!(!arena.is_closed(b0));
        assert_eq!(loose(&arena, b0), [0]);
        assert_eq!(loose(&arena, b1), [1]);
        assert_eq!(loose(&arena, b31), [31]);
        assert_eq!(loose(&arena, b32), [32]);

        let id_fn = arena
            .lam(NameId(1), sort0, b0, BinderInfo::Default)
            .ok_or("lam failed")?;
        assert!(arena.is_closed(id_fn));
        assert_eq!(loose(&arena, id_fn), []);

        let body_0_1 = arena.app(b0, b1).ok_or("app failed")?;
        assert_eq!(loose(&arena, body_0_1), [0, 1]);
        let lam_open = arena
            .forall(NameId(1), sort0, body_0_1, BinderInfo::Default)
            .ok_or("forall failed")?;
        assert!(!arena.is_closed(lam_open));
        assert_eq!(loose(&arena, lam_open), [0]);

        let let_expr = arena
            .let_expr(NameId(1), b1, sort0, body_0_1, false)
            .ok_or("let failed")?;
        assert_eq!(loose(&arena, let_expr), [0, 1]);

        let high_pair = arena.app(b32, b35).ok_or("high pair failed")?;
        let shifted = arena
            .lam(NameId(1), sort0, high_pair, BinderInfo::Default)
            .ok_or("shifted failed")?;
        assert!(!arena.is_closed(shifted));
        assert_eq!(loose(&arena, shifted), [31, 34]);

        let shifted_b32_only = arena
            .lam(NameId(1), sort0, b32, BinderInfo::Default)
            .ok_or("shifted 32 failed")?;
        assert_eq!(loose(&arena, shifted_b32_only), [31]);
        let maximal = arena.bvar(u32::MAX).ok_or("maximal")?;
        assert!(!arena.is_closed(maximal));
        assert!(arena.has_loose_bvar(maximal, u32::MAX));
        assert!(!arena.has_loose_bvar(maximal, 0));
        Ok(())
    }

    #[test]
    fn rollback_and_node_limit_fail_closed() -> Result<(), &'static str> {
        let mut arena = ExprArena::with_max_nodes(4);
        let b0 = arena.bvar(0).ok_or("b0")?;
        for _ in 0..3 {
            let mark = arena.open_scope();
            let b1 = arena.bvar(1).ok_or("b1")?;
            assert_eq!(b1.0, 1);
            arena.app(b0, b1).ok_or("app")?;
            arena.nat_lit(Nat::from_u64(9)).ok_or("lit")?;
            assert_eq!(arena.bvar(7), None);
            assert_eq!(arena.bvar(0), Some(b0));
            arena.close_scope(mark).ok_or("scope")?;
            assert_eq!(arena.len(), 1);
        }
        assert_eq!(arena.str_lit("payload".repeat(9)), None);
        Ok(())
    }

    #[test]
    fn epochs_never_repeat_at_any_distance_from_exhaustion() {
        for left in 0..64_u64 {
            let start = u64::MAX.saturating_sub(left);
            let counter = AtomicU64::new(start);
            let issued: alloc::vec::Vec<_> = (0..left.saturating_add(8))
                .map(|_| next_epoch(&counter))
                .collect();
            let expected: alloc::vec::Vec<_> =
                (start..u64::MAX).map(Some).chain([None; 8]).collect();
            assert_eq!(issued, expected);
        }
    }
}
