use alloc::collections::{BTreeSet, VecDeque};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::level::{LevelId, NameId};
use crate::nat::Nat;
use crate::table::{Entry, HashMixer, InternTable};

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
}

#[derive(Clone, Copy, Debug, Eq, Hash)]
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

impl PartialEq for Expr {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::BVar(a), Self::BVar(b)) => a == b,
            (Self::FVar(a), Self::FVar(b)) => a == b,
            (Self::Sort(a), Self::Sort(b)) => a == b,
            (
                Self::Const {
                    name: an,
                    levels: al,
                },
                Self::Const {
                    name: bn,
                    levels: bl,
                },
            ) => an == bn && al == bl,
            (
                Self::App {
                    fn_expr: af,
                    arg_expr: aa,
                },
                Self::App {
                    fn_expr: bf,
                    arg_expr: ba,
                },
            ) => af == bf && aa == ba,
            (
                Self::Lam {
                    name: an,
                    ty: at,
                    body: ab,
                    binder_info: ai,
                },
                Self::Lam {
                    name: bn,
                    ty: bt,
                    body: bb,
                    binder_info: bi,
                },
            )
            | (
                Self::Forall {
                    name: an,
                    ty: at,
                    body: ab,
                    binder_info: ai,
                },
                Self::Forall {
                    name: bn,
                    ty: bt,
                    body: bb,
                    binder_info: bi,
                },
            ) => an == bn && at == bt && ab == bb && ai == bi,
            (
                Self::Let {
                    name: an,
                    ty: at,
                    val: av,
                    body: ab,
                    non_dep: ad,
                },
                Self::Let {
                    name: bn,
                    ty: bt,
                    val: bv,
                    body: bb,
                    non_dep: bd,
                },
            ) => an == bn && at == bt && av == bv && ab == bb && ad == bd,
            (Self::Lit(a), Self::Lit(b)) => a == b,
            (
                Self::Proj {
                    type_name: an,
                    idx: ai,
                    struct_expr: as_,
                },
                Self::Proj {
                    type_name: bn,
                    idx: bi,
                    struct_expr: bs,
                },
            ) => an == bn && ai == bi && as_ == bs,
            (Self::MData { expr: a }, Self::MData { expr: b }) => a == b,
            _ => false,
        }
    }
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

#[derive(Clone, Copy, Debug)]
pub struct ExprMark {
    nodes: usize,
    level_lists: usize,
    nat_lits: usize,
    str_lits: usize,
    payload: usize,
    level_payload: usize,
}

#[derive(Clone, Debug)]
pub struct ExprArena {
    pub(crate) whnf_cache: crate::table::Cache,
    pub(crate) core_cache: crate::table::Cache,
    pub(crate) cheap_cache: crate::table::Cache,
    pub(crate) checked_types: crate::table::Cache,
    pub(crate) inferred_types: crate::table::Cache,
    pub(crate) equal: crate::table::Cache,
    pub(crate) unequal: crate::table::Cache,
    pub(crate) instances: crate::table::Cache,
    pub(crate) level_check_visited: crate::subst::VisitedBits,
    pub(crate) level_check_levels_visited: crate::subst::VisitedBits,
    pub(crate) level_check_stack: Vec<ExprId>,
    pub(crate) level_check_levels: Vec<LevelId>,
    pub(crate) level_args_scratch: Vec<LevelId>,
    pub(crate) param_ids_scratch: Vec<NameId>,
    pub(crate) global_checked: crate::table::Cache,
    pub(crate) global_inferred: crate::table::Cache,
    pub(crate) global_whnf: crate::table::Cache,
    pub(crate) global_core: crate::table::Cache,
    pub(crate) global_cheap: crate::table::Cache,
    pub(crate) global_defeq: crate::table::Cache,
    pub(crate) global_instances: crate::table::Cache,
    pub(crate) instance_entries: Vec<(Vec<NameId>, ExprId)>,
    pub(crate) global_instance_entries: Vec<(Vec<NameId>, ExprId)>,
    pub(crate) pending_promotions: VecDeque<(u64, Vec<NameId>, ExprId)>,
    level_payload: usize,
    pub(crate) subst: crate::subst::Scratch,
    nodes: Vec<Expr>,
    meta: Vec<ExprMeta>,
    intern: InternTable,
    scoped: InternTable,
    scope: Option<usize>,
    scope_base: u32,
    level_lists_base: u32,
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
            whnf_cache: crate::table::Cache::new(),
            core_cache: crate::table::Cache::new(),
            cheap_cache: crate::table::Cache::new(),
            checked_types: crate::table::Cache::new(),
            inferred_types: crate::table::Cache::new(),
            equal: crate::table::Cache::new(),
            unequal: crate::table::Cache::new(),
            instances: crate::table::Cache::new(),
            level_check_visited: crate::subst::VisitedBits::default(),
            level_check_levels_visited: crate::subst::VisitedBits::default(),
            level_check_stack: Vec::new(),
            level_check_levels: Vec::new(),
            level_args_scratch: Vec::new(),
            param_ids_scratch: Vec::new(),
            global_checked: crate::table::Cache::new(),
            global_inferred: crate::table::Cache::new(),
            global_whnf: crate::table::Cache::new(),
            global_core: crate::table::Cache::new(),
            global_cheap: crate::table::Cache::new(),
            global_defeq: crate::table::Cache::new(),
            global_instances: crate::table::Cache::new(),
            instance_entries: Vec::new(),
            global_instance_entries: Vec::new(),
            pending_promotions: VecDeque::new(),
            level_payload: 0,
            subst: crate::subst::Scratch::default(),
            nodes: Vec::new(),
            meta: Vec::new(),
            intern: InternTable::new(),
            scoped: InternTable::new(),
            scope: None,
            scope_base: u32::MAX,
            level_lists_base: u32::MAX,
            level_lists: Vec::new(),
            level_list_intern: InternTable::new(),
            nat_lits: Vec::new(),
            nat_lit_intern: InternTable::new(),
            str_lits: Vec::new(),
            str_lit_intern: InternTable::new(),
        }
    }

    #[inline]
    pub(crate) const fn global_base(&self) -> u32 {
        self.scope_base
    }

    #[inline]
    pub(crate) const fn is_global_levels(&self, id: ConstArgsId) -> bool {
        id.0 < self.level_lists_base
    }

    pub(crate) fn clear_local_caches(&mut self) {
        self.instance_entries.clear();
        for cache in [
            &mut self.whnf_cache,
            &mut self.core_cache,
            &mut self.cheap_cache,
            &mut self.checked_types,
            &mut self.inferred_types,
            &mut self.equal,
            &mut self.unequal,
            &mut self.instances,
        ] {
            cache.clear();
        }
    }

    pub(crate) fn clear_global_caches(&mut self) {
        self.clear_local_caches();
        for cache in [
            &mut self.global_checked,
            &mut self.global_inferred,
            &mut self.global_whnf,
            &mut self.global_core,
            &mut self.global_cheap,
            &mut self.global_defeq,
            &mut self.global_instances,
        ] {
            cache.clear();
        }
        self.global_instance_entries.clear();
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
    #[inline(always)]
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

    pub fn open_scope(&mut self) -> ExprMark {
        self.scope_base = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.level_lists_base =
            u32::try_from(self.level_lists.len()).unwrap_or(u32::MAX);
        self.scope = Some(self.nodes.len());
        self.pending_promotions.clear();
        ExprMark {
            nodes: self.nodes.len(),
            level_lists: self.level_lists.len(),
            nat_lits: self.nat_lits.len(),
            str_lits: self.str_lits.len(),
            payload: self.payload,
            level_payload: self.level_payload,
        }
    }

    pub fn close_scope(&mut self, mark: ExprMark) -> Option<()> {
        if self.scope.take() != Some(mark.nodes) {
            return None;
        }
        let _ = self.nodes.len().checked_sub(mark.nodes)?;
        let pending = core::mem::take(&mut self.pending_promotions);
        let mut promoted_roots: Vec<(u64, Vec<NameId>, ExprId)> = Vec::new();
        let mut raw_nodes: Vec<Expr> = Vec::new();
        let mut raw_metas: Vec<ExprMeta> = Vec::new();
        let mut old_ids: Vec<u32> = Vec::new();
        let base = u32::try_from(mark.nodes).ok()?;
        if !pending.is_empty() {
            let mut reachable: BTreeSet<u32> = BTreeSet::new();
            let mut stack: Vec<ExprId> = Vec::new();
            for item in &pending {
                let root = item.2;
                if root.0 >= base {
                    stack.push(root);
                }
            }
            while let Some(id) = stack.pop() {
                if !reachable.insert(id.0) {
                    continue;
                }
                let node = self.get(id)?;
                let mut push_child = |child: ExprId| {
                    if child.0 >= base {
                        stack.push(child);
                    }
                };
                match node {
                    Expr::App { fn_expr, arg_expr } => {
                        push_child(fn_expr);
                        push_child(arg_expr);
                    }
                    Expr::Lam { ty, body, .. } | Expr::Forall { ty, body, .. } => {
                        push_child(ty);
                        push_child(body);
                    }
                    Expr::Let { ty, val, body, .. } => {
                        push_child(ty);
                        push_child(val);
                        push_child(body);
                    }
                    Expr::Proj { struct_expr, .. } | Expr::MData { expr: struct_expr } => {
                        push_child(struct_expr);
                    }
                    _ => {}
                }
            }
            old_ids = reachable.into_iter().collect();
            raw_nodes.reserve(old_ids.len());
            raw_metas.reserve(old_ids.len());
            for &old in &old_ids {
                let old_idx = usize::try_from(old).ok()?;
                raw_nodes.push(self.get(ExprId(old))?);
                raw_metas.push(*self.meta.get(old_idx)?);
            }
        }
        self.scoped.clear_tracked()?;
        self.nodes.truncate(mark.nodes);
        self.meta.truncate(mark.nodes);
        let mut new_ids: Vec<u32> = Vec::new();
        if !old_ids.is_empty() {
            new_ids.resize(old_ids.len(), u32::MAX);
            for (rank, &old) in old_ids.iter().enumerate() {
                let raw = *raw_nodes.get(rank)?;
                let meta = *raw_metas.get(rank)?;
                let remap = |child: ExprId| -> Option<ExprId> {
                    if child.0 < base {
                        return Some(child);
                    }
                    if child.0 >= old {
                        return None;
                    }
                    let pos = old_ids.binary_search(&child.0).ok()?;
                    let mapped = *new_ids.get(pos)?;
                    Some(ExprId(mapped))
                };
                let rewritten = match raw {
                    Expr::App { fn_expr, arg_expr } => Expr::App {
                        fn_expr: remap(fn_expr)?,
                        arg_expr: remap(arg_expr)?,
                    },
                    Expr::Lam {
                        name,
                        ty,
                        body,
                        binder_info,
                    } => Expr::Lam {
                        name,
                        ty: remap(ty)?,
                        body: remap(body)?,
                        binder_info,
                    },
                    Expr::Forall {
                        name,
                        ty,
                        body,
                        binder_info,
                    } => Expr::Forall {
                        name,
                        ty: remap(ty)?,
                        body: remap(body)?,
                        binder_info,
                    },
                    Expr::Let {
                        name,
                        ty,
                        val,
                        body,
                        non_dep,
                    } => Expr::Let {
                        name,
                        ty: remap(ty)?,
                        val: remap(val)?,
                        body: remap(body)?,
                        non_dep,
                    },
                    Expr::Proj {
                        type_name,
                        idx,
                        struct_expr,
                    } => Expr::Proj {
                        type_name,
                        idx,
                        struct_expr: remap(struct_expr)?,
                    },
                    Expr::MData { expr } => Expr::MData {
                        expr: remap(expr)?,
                    },
                    other => other,
                };
                let hash = hash_expr(rewritten);
                let id = if let Some(existing) =
                    self.intern.find_expr(&self.nodes, hash, rewritten)
                {
                    existing
                } else {
                    let next = u32::try_from(self.nodes.len()).ok()?;
                    if next >= self.max_nodes {
                        return None;
                    }
                    self.nodes.push(rewritten);
                    self.meta.push(meta);
                    self.intern.insert_existing_node(&self.nodes, hash)?;
                    next
                };
                *new_ids.get_mut(rank)? = id;
            }
            for (key, params_ids, root) in pending {
                let new_root = if root.0 < base {
                    root
                } else {
                    let pos = old_ids.binary_search(&root.0).ok()?;
                    ExprId(*new_ids.get(pos)?)
                };
                promoted_roots.push((key, params_ids, new_root));
            }
        }
        for (key, params_ids, root) in promoted_roots {
            if let Ok(idx) = u32::try_from(self.global_instance_entries.len()) {
                self.global_instance_entries.push((params_ids, root));
                self.global_instances.insert(key, idx);
            }
        }
        self.nat_lit_intern
            .rollback(&mut self.nat_lits, mark.nat_lits, hash_nat)?;
        self.str_lit_intern
            .rollback::<_, str>(&mut self.str_lits, mark.str_lits, hash_str)?;
        let kept_levels = self.level_payload.saturating_sub(mark.level_payload);
        self.payload = mark.payload.saturating_add(kept_levels);
        self.scope_base = u32::MAX;
        self.level_lists_base = u32::MAX;
        Some(())
    }

    pub(crate) const fn refuel(&mut self, fuel: u64) {
        self.fuel = fuel;
    }

    #[inline]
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
    #[inline(always)]
    pub fn is_closed(&self, id: ExprId) -> bool {
        self.get_meta(id).is_some_and(|meta| meta.range() == 0)
    }

    #[must_use]
    #[inline(always)]
    pub fn has_fvar(&self, id: ExprId) -> bool {
        self.get_meta(id).is_some_and(|meta| meta.has(FVAR_BIT))
    }

    #[must_use]
    #[inline(always)]
    pub fn may_have_level_param(&self, id: ExprId) -> bool {
        self.get_meta(id).is_none_or(|meta| meta.has(LEVEL_BIT))
    }

    #[must_use]
    #[inline(always)]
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

    #[inline]
    pub fn bvar(&mut self, idx: u32) -> Option<ExprId> {
        self.intern_expr(Expr::BVar(idx))
    }

    pub fn fvar(&mut self, id: FVarId) -> Option<ExprId> {
        self.intern_expr(Expr::FVar(id))
    }

    #[inline]
    pub fn sort(&mut self, level: LevelId) -> Option<ExprId> {
        self.intern_expr(Expr::Sort(level))
    }

    #[inline]
    pub fn const_expr(&mut self, name: NameId, levels: &[LevelId]) -> Option<ExprId> {
        let levels =
            match self
                .level_list_intern
                .entry(&self.level_lists, levels, hash_level_list)?
            {
                Entry::Occupied(id) => id,
                Entry::Vacant(slot) => {
                    let bytes = levels.len().saturating_mul(4).saturating_add(24);
                    self.charge(bytes)?;
                    self.level_payload = self.level_payload.saturating_add(bytes);
                    self.level_list_intern
                        .insert(slot, &mut self.level_lists, levels.to_vec())?
                }
            };
        self.intern_expr(Expr::Const {
            name,
            levels: ConstArgsId(levels),
        })
    }

    #[inline]
    pub fn app(&mut self, fn_expr: ExprId, arg_expr: ExprId) -> Option<ExprId> {
        self.intern_expr(Expr::App { fn_expr, arg_expr })
    }

    #[inline]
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

    #[inline]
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

    #[inline]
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
        self.intern_expr(Expr::Lit(Literal::Nat(LitId(id))))
    }

    pub fn str_lit(&mut self, value: String) -> Option<ExprId> {
        self.intern_str(value.into())
    }

    pub fn intern_str(&mut self, value: alloc::borrow::Cow<'_, str>) -> Option<ExprId> {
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
        self.intern_expr(Expr::Lit(Literal::Str(LitId(id))))
    }

    #[inline]
    pub fn proj(&mut self, type_name: NameId, idx: u32, struct_expr: ExprId) -> Option<ExprId> {
        self.intern_expr(Expr::Proj {
            type_name,
            idx,
            struct_expr,
        })
    }

    #[inline]
    pub fn mdata(&mut self, expr: ExprId) -> Option<ExprId> {
        self.intern_expr(Expr::MData { expr })
    }

    #[inline(always)]
    fn get_meta(&self, id: ExprId) -> Option<ExprMeta> {
        let idx = usize::try_from(id.0).ok()?;
        self.meta.get(idx).copied()
    }

    #[inline(always)]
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

    #[inline(always)]
    fn intern_expr(&mut self, node: Expr) -> Option<ExprId> {
        let base = self.scope.unwrap_or_default();
        let scoped = self.scope.is_some();
        let hash = hash_expr(node);
        if scoped && !is_scoped(node, base) {
            if let Some(id) = self.intern.find_expr(&self.nodes, hash, node) {
                return Some(ExprId(id));
            }
        }
        let entry = if scoped {
            self.scoped
                .entry_expr(&self.nodes, base, hash, node, true)?
        } else {
            self.intern
                .entry_expr(&self.nodes, base, hash, node, false)?
        };
        let slot = match entry {
            Entry::Occupied(id) => return Some(ExprId(id)),
            Entry::Vacant(slot) => slot,
        };
        let id = u32::try_from(self.nodes.len()).ok()?;
        if id >= self.max_nodes {
            return None;
        }
        let meta = self.node_meta(node)?;
        let table = if scoped {
            &mut self.scoped
        } else {
            &mut self.intern
        };
        if scoped {
            table.occupy_tracked(slot, id)?;
        } else {
            table.occupy(slot, id)?;
        }
        self.nodes.push(node);
        self.meta.push(meta);
        Some(ExprId(id))
    }
}

#[inline(always)]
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

#[inline(always)]
pub(crate) fn hash_expr(node: Expr) -> u64 {
    let (tag, a, b, c) = match node {
        Expr::BVar(idx) => (0_u32, idx, 0, 0),
        Expr::Sort(level) => (1, level.0, 0, 0),
        Expr::Const { name, levels } => (2, name.0, levels.0, 0),
        Expr::App { fn_expr, arg_expr } => (3, fn_expr.0, arg_expr.0, 0),
        Expr::Lam { ty, body, .. } => (4, ty.0, body.0, 0),
        Expr::Forall { ty, body, .. } => (5, ty.0, body.0, 0),
        Expr::Let { ty, val, body, .. } => (6, ty.0, val.0, body.0),
        Expr::Lit(Literal::Nat(lit)) => (7, lit.0, 0, 0),
        Expr::Lit(Literal::Str(lit)) => (8, lit.0, 0, 0),
        Expr::Proj {
            type_name,
            idx,
            struct_expr,
        } => (9, type_name.0, idx, struct_expr.0),
        Expr::MData { expr } => (10, expr.0, 0, 0),
        Expr::FVar(id) => (11, id.0, 0, 0),
    };
    let lo = u64::from(a).wrapping_shl(32) | u64::from(b);
    let hi = u64::from(c).wrapping_shl(32) | u64::from(tag);
    let mut h = lo ^ hi.wrapping_mul(0x85eb_ca87_u64);
    h ^= h.wrapping_shr(29);
    h = h.wrapping_mul(0x9e37_79b1_u64);
    h ^ h.wrapping_shr(32)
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
    use super::{BinderInfo, Expr, ExprArena, ExprId};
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
}
