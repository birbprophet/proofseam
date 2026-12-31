use std::collections::{BTreeMap, BTreeSet};

use proofseam_kcheck_core::env::ReducibilityHint;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RawLevel {
    Zero,
    Param(u32),
    Succ(Box<Self>),
    Max(Box<Self>, Box<Self>),
    IMax(Box<Self>, Box<Self>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RawHint {
    Irreducible,
    Regular(u32),
    Abbrev,
}

impl RawHint {
    pub(crate) const fn rank(self) -> (u8, u32) {
        match self {
            Self::Abbrev => (2, 0),
            Self::Regular(h) => (1, h),
            Self::Irreducible => (0, 0),
        }
    }

    pub(crate) const fn gt(self, other: Self) -> bool {
        let (a1, a2) = self.rank();
        let (b1, b2) = other.rank();
        b1 < a1 || (a1 == b1 && b2 < a2)
    }

    pub(crate) const fn to_kernel(self) -> ReducibilityHint {
        match self {
            Self::Irreducible => ReducibilityHint::Opaque,
            Self::Regular(h) => ReducibilityHint::Regular(h),
            Self::Abbrev => ReducibilityHint::Abbrev,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RawExpr {
    BVar(u32),
    FVar(u32),
    Sort(RawLevel),
    App(Box<Self>, Box<Self>),
    Lam(Box<Self>, Box<Self>),
    Forall(Box<Self>, Box<Self>),
    Let(Box<Self>, Box<Self>, Box<Self>),
    MData(Box<Self>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RawBinding {
    pub(crate) id: u32,
    pub(crate) hint: RawHint,
    pub(crate) value: RawExpr,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RawTable {
    pub(crate) threshold: RawHint,
    pub(crate) bindings: Vec<RawBinding>,
}

impl RawTable {
    pub(crate) fn lookup(&self, id: u32) -> Option<(RawHint, &RawExpr)> {
        self.bindings
            .iter()
            .find(|binding| binding.id == id)
            .map(|binding| (binding.hint, &binding.value))
    }

    pub(crate) fn unfold(&self, id: u32) -> Option<&RawExpr> {
        let (hint, val) = self.lookup(id)?;
        hint.gt(self.threshold).then_some(val)
    }

    pub(crate) fn bound_ids(&self) -> BTreeSet<u32> {
        self.bindings.iter().map(|b| b.id).collect()
    }
}

impl RawExpr {
    pub(crate) fn strip_mdata(&self) -> &Self {
        let mut cur = self;
        while let Self::MData(inner) = cur {
            cur = inner;
        }
        cur
    }

    pub(crate) fn has_loose_bvar_ge(&self, cutoff: u32) -> bool {
        match self {
            Self::BVar(idx) => *idx >= cutoff,
            Self::FVar(_) | Self::Sort(_) => false,
            Self::App(f, a) => f.has_loose_bvar_ge(cutoff) || a.has_loose_bvar_ge(cutoff),
            Self::Lam(ty, body) | Self::Forall(ty, body) => {
                ty.has_loose_bvar_ge(cutoff) || body.has_loose_bvar_ge(cutoff.saturating_add(1))
            }
            Self::Let(ty, val, body) => {
                ty.has_loose_bvar_ge(cutoff)
                    || val.has_loose_bvar_ge(cutoff)
                    || body.has_loose_bvar_ge(cutoff.saturating_add(1))
            }
            Self::MData(inner) => inner.has_loose_bvar_ge(cutoff),
        }
    }

    pub(crate) fn lift_loose_bvars(&self, cutoff: u32, amount: u32) -> Self {
        match self {
            Self::BVar(idx) => {
                if *idx >= cutoff {
                    Self::BVar(idx.saturating_add(amount))
                } else {
                    Self::BVar(*idx)
                }
            }
            Self::FVar(id) => Self::FVar(*id),
            Self::Sort(lvl) => Self::Sort(lvl.clone()),
            Self::App(f, a) => Self::App(
                Box::new(f.lift_loose_bvars(cutoff, amount)),
                Box::new(a.lift_loose_bvars(cutoff, amount)),
            ),
            Self::Lam(ty, body) => Self::Lam(
                Box::new(ty.lift_loose_bvars(cutoff, amount)),
                Box::new(body.lift_loose_bvars(cutoff.saturating_add(1), amount)),
            ),
            Self::Forall(ty, body) => Self::Forall(
                Box::new(ty.lift_loose_bvars(cutoff, amount)),
                Box::new(body.lift_loose_bvars(cutoff.saturating_add(1), amount)),
            ),
            Self::Let(ty, val, body) => Self::Let(
                Box::new(ty.lift_loose_bvars(cutoff, amount)),
                Box::new(val.lift_loose_bvars(cutoff, amount)),
                Box::new(body.lift_loose_bvars(cutoff.saturating_add(1), amount)),
            ),
            Self::MData(inner) => Self::MData(Box::new(inner.lift_loose_bvars(cutoff, amount))),
        }
    }

    pub(crate) fn instantiate_at(&self, offset: u32, val: &Self) -> Self {
        match self {
            Self::BVar(idx) => match idx.cmp(&offset) {
                std::cmp::Ordering::Less => Self::BVar(*idx),
                std::cmp::Ordering::Equal => val.lift_loose_bvars(0, offset),
                std::cmp::Ordering::Greater => Self::BVar(idx.saturating_sub(1)),
            },
            Self::FVar(id) => Self::FVar(*id),
            Self::Sort(lvl) => Self::Sort(lvl.clone()),
            Self::App(f, a) => Self::App(
                Box::new(f.instantiate_at(offset, val)),
                Box::new(a.instantiate_at(offset, val)),
            ),
            Self::Lam(ty, body) => Self::Lam(
                Box::new(ty.instantiate_at(offset, val)),
                Box::new(body.instantiate_at(offset.saturating_add(1), val)),
            ),
            Self::Forall(ty, body) => Self::Forall(
                Box::new(ty.instantiate_at(offset, val)),
                Box::new(body.instantiate_at(offset.saturating_add(1), val)),
            ),
            Self::Let(ty, v, body) => Self::Let(
                Box::new(ty.instantiate_at(offset, val)),
                Box::new(v.instantiate_at(offset, val)),
                Box::new(body.instantiate_at(offset.saturating_add(1), val)),
            ),
            Self::MData(inner) => Self::MData(Box::new(inner.instantiate_at(offset, val))),
        }
    }

    pub(crate) fn collect_arities(&self, arities: &mut BTreeMap<u32, u32>) {
        self.collect_arities_with(0, arities);
    }

    pub(crate) fn collect_arities_with(&self, applied: u32, arities: &mut BTreeMap<u32, u32>) {
        match self {
            Self::FVar(id) => {
                let entry = arities.entry(*id).or_insert(0);
                if applied > *entry {
                    *entry = applied;
                }
            }
            Self::BVar(_) | Self::Sort(_) => {}
            Self::App(f, a) => {
                f.collect_arities_with(applied.saturating_add(1), arities);
                a.collect_arities_with(0, arities);
            }
            Self::Lam(ty, body) | Self::Forall(ty, body) => {
                ty.collect_arities_with(0, arities);
                body.collect_arities_with(0, arities);
            }
            Self::Let(ty, val, body) => {
                ty.collect_arities_with(0, arities);
                val.collect_arities_with(0, arities);
                body.collect_arities_with(0, arities);
            }
            Self::MData(inner) => inner.collect_arities_with(applied, arities),
        }
    }

    pub(crate) fn lam_arity(&self) -> u32 {
        match self.strip_mdata() {
            Self::Lam(_, body) => 1_u32.saturating_add(body.lam_arity()),
            Self::Let(_, _, body) => body.lam_arity(),
            _ => 0,
        }
    }
}

pub(crate) fn ref_is_whnf(table: &RawTable, expr: &RawExpr) -> bool {
    match expr {
        RawExpr::Sort(_) | RawExpr::BVar(_) | RawExpr::Lam(_, _) | RawExpr::Forall(_, _) => true,
        RawExpr::FVar(id) => table.unfold(*id).is_none(),
        RawExpr::App(f, _) => !matches!(f.as_ref(), RawExpr::Lam(_, _)) && ref_is_whnf(table, f),
        RawExpr::Let(_, _, _) | RawExpr::MData(_) => false,
    }
}

pub(crate) fn ref_whnf_fuel(table: &RawTable, fuel: u32, expr: &RawExpr) -> Option<RawExpr> {
    let rem = fuel.checked_sub(1)?;
    match expr.strip_mdata() {
        RawExpr::Let(_, val, body) => ref_whnf_fuel(table, rem, &body.instantiate_at(0, val)),
        RawExpr::FVar(id) => table.unfold(*id).map_or_else(
            || Some(RawExpr::FVar(*id)),
            |val| ref_whnf_fuel(table, rem, val),
        ),
        RawExpr::App(f, a) => match ref_whnf_fuel(table, rem, f)? {
            RawExpr::Lam(_, body) => ref_whnf_fuel(table, rem, &body.instantiate_at(0, a)),
            other => Some(RawExpr::App(Box::new(other), a.clone())),
        },
        other => Some(other.clone()),
    }
}

pub(crate) fn ref_is_def_eq_fuel(
    table: &RawTable,
    fuel: u32,
    lhs: &RawExpr,
    rhs: &RawExpr,
) -> bool {
    if fuel == 0 {
        return false;
    }
    if lhs.strip_mdata() == rhs.strip_mdata() {
        return true;
    }
    matches!(
        (ref_whnf_fuel(table, fuel, lhs), ref_whnf_fuel(table, fuel, rhs)),
        (Some(x), Some(y)) if x == y
    )
}
