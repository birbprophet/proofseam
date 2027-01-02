use alloc::vec::Vec;

use super::{Block, Family, FamilyDerived, Result, count, require};
use crate::env::{Declaration, InductiveFlags};
use crate::error::KernelError::{ArenaExhausted, InvalidExpr, InvalidInductive};
use crate::infer::TypeChecker;

impl Family {
    pub(super) fn check_constructors(
        &mut self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
    ) -> Result<FamilyDerived> {
        let is_v320 = matches!(
            block.types.first(),
            Some(Declaration::Inductive {
                flags: InductiveFlags::V320 { .. },
                ..
            })
        );
        for ty in &block.types {
            let Declaration::Inductive { flags, .. } = ty else {
                return Err(InvalidExpr);
            };
            require(
                matches!(flags, InductiveFlags::V320 { .. }) == is_v320,
                "mixed inductive flag formats",
            )?;
        }
        let mut pos = 0;
        let mut recursive = false;
        let mut reflexive = false;
        while pos < self.members.len() {
            let member = self.members.get(pos).ok_or(InvalidExpr)?;
            let name = member.name.clone();
            let base = member.base;
            let decl = block.types.get(pos).copied().or_else(|| tc.env.get(&name));
            let Some(Declaration::Inductive { ctors, .. }) = decl else {
                return Err(InvalidExpr);
            };
            let mut cases = Vec::new();
            for ctor in ctors {
                let c = block
                    .ctors
                    .iter()
                    .copied()
                    .find(|d| d.name() == ctor)
                    .or_else(|| tc.env.get(ctor))
                    .ok_or(InvalidExpr)?;
                let case = self.check_case(tc, block, base, c)?;
                recursive |= !case.calls.is_empty();
                reflexive |= case.calls.iter().any(|call| !call.binders.is_empty());
                cases.push(case);
            }
            self.members.get_mut(pos).ok_or(InvalidExpr)?.cases = cases;
            pos = pos.saturating_add(1);
        }
        require(
            count(self.members.len().saturating_sub(block.types.len()))? == block.nested,
            "nested family count mismatch",
        )?;
        let derived = if is_v320 {
            self.check_v320_flags(tc, block, recursive)?
        } else {
            for ty in &block.types {
                let Declaration::Inductive {
                    is_rec,
                    is_reflexive,
                    ..
                } = ty
                else {
                    return Err(InvalidExpr);
                };
                require(
                    *is_rec == recursive && *is_reflexive == reflexive,
                    "incorrect recursion flags",
                )?;
            }
            FamilyDerived {
                v320: false,
                large: tc.levels.is_nonzero(self.level) || self.singleton(),
                is_k: false,
            }
        };
        if !is_v320 {
            require(
                tc.levels.is_nonzero(self.level)
                    || tc.levels.is_zero_equiv(self.level)
                    || self.singleton(),
                "universe may specialize to Prop",
            )?;
        }
        self.check_primitive_shapes(tc, block)?;
        Ok(derived)
    }

    fn check_v320_flags(
        &self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
        recursive: bool,
    ) -> Result<FamilyDerived> {
        let Some(Declaration::Inductive {
            flags:
                InductiveFlags::V320 {
                    is_impredicative: impredicative,
                    is_k: k_like,
                    has_large_elim: large,
                    ..
                },
            ..
        }) = block.types.first().copied()
        else {
            return Err(InvalidExpr);
        };
        let always_prop = tc.levels.is_always_zero(self.level);
        require(
            !impredicative || always_prop,
            "incorrect impredicativity flag",
        )?;
        self.check_v320_universes(tc, *impredicative)?;
        let mut eta = false;
        for (ty, member) in block.types.iter().zip(&self.members) {
            let Declaration::Inductive {
                is_rec,
                flags:
                    InductiveFlags::V320 {
                        is_impredicative,
                        is_k,
                        has_projections,
                        has_eta,
                        has_large_elim,
                    },
                ..
            } = ty
            else {
                return Err(InvalidExpr);
            };
            require(*is_rec == recursive, "incorrect recursive flag")?;
            require(
                is_impredicative == impredicative,
                "incorrect impredicativity flag",
            )?;
            require(is_k == k_like, "incorrect K-like flag")?;
            require(has_large_elim == large, "incorrect large-elimination flag")?;
            require(
                !has_projections
                    || (member.cases.len() == 1 && member.indices.is_empty() && !impredicative),
                "incorrect projections flag",
            )?;
            require(
                !has_eta || (*has_projections && !recursive),
                "incorrect eta flag",
            )?;
            eta = *has_eta;
        }
        let single = match self.members.as_slice() {
            [member] => Some(member.cases.as_slice()),
            _ => None,
        };
        require(
            !k_like || (always_prop && matches!(single, Some([case]) if case.fields.is_empty())),
            "incorrect K-like flag",
        )?;
        let eliminates = match single {
            Some([]) => true,
            Some([_]) => eta || *k_like,
            _ => false,
        };
        require(
            !large || (!impredicative && (tc.levels.is_nonzero(self.level) || eliminates)),
            "incorrect large-elimination flag",
        )?;
        self.check_v320_nested_members(tc, block.types.len(), *impredicative, *large)?;
        Ok(FamilyDerived {
            v320: true,
            large: *large,
            is_k: *k_like,
        })
    }

    fn check_v320_universes(&self, tc: &mut TypeChecker<'_>, impredicative: bool) -> Result<()> {
        if impredicative {
            return Ok(());
        }
        for member in &self.members {
            for case in &member.cases {
                for &sort in &case.sorts {
                    require(
                        tc.levels.leq(sort, self.level),
                        "field universe exceeds inductive universe",
                    )?;
                }
            }
        }
        Ok(())
    }

    fn check_v320_nested_members(
        &self,
        tc: &TypeChecker<'_>,
        root_len: usize,
        impredicative: bool,
        large: bool,
    ) -> Result<()> {
        for member in self.members.iter().skip(root_len) {
            let Some(Declaration::Inductive {
                flags:
                    InductiveFlags::V320 {
                        is_impredicative: nested_impredicative,
                        is_k: nested_k,
                        has_projections: nested_projections,
                        has_large_elim: nested_large,
                        ..
                    },
                ..
            }) = tc.env.get(&member.name)
            else {
                return Err(InvalidInductive("nested member flag format"));
            };
            require(
                impredicative || !*nested_impredicative,
                "incorrect nested impredicativity flag",
            )?;
            require(
                !large || *nested_large,
                "incorrect nested large-elimination flag",
            )?;
            require(!*nested_k, "incorrect nested K-like flag")?;
            require(
                !(impredicative && *nested_projections),
                "incorrect nested projections flag",
            )?;
        }
        Ok(())
    }

    pub(super) fn canonical_eq(&self, tc: &mut TypeChecker<'_>, block: &Block<'_>) -> Result<bool> {
        let ([u], [alpha, a], [member]) = (
            block.levels.as_slice(),
            self.params.as_slice(),
            self.members.as_slice(),
        ) else {
            return Ok(false);
        };
        let ([index], [refl]) = (member.indices.as_slice(), member.cases.as_slice()) else {
            return Ok(false);
        };
        let sort = tc.exprs.sort(*u).ok_or(ArenaExhausted)?;
        Ok(tc.levels.is_zero_equiv(self.level)
            && tc.infer_type(*alpha)? == sort
            && tc.infer_type(*a)? == *alpha
            && tc.infer_type(*index)? == *alpha
            && refl.name == "Eq.refl"
            && refl.fields.is_empty()
            && refl.result == [*a])
    }

    pub(super) fn canonical_iff(
        &self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
    ) -> Result<bool> {
        let ([], [a, b], [member]) = (
            block.levels.as_slice(),
            self.params.as_slice(),
            self.members.as_slice(),
        ) else {
            return Ok(false);
        };
        let ([], [intro]) = (member.indices.as_slice(), member.cases.as_slice()) else {
            return Ok(false);
        };
        let [forward, backward] = intro.fields.as_slice() else {
            return Ok(false);
        };
        let zero = tc.levels.zero();
        let prop = tc.exprs.sort(zero).ok_or(ArenaExhausted)?;
        let left = tc.local(*a)?;
        let right = tc.local(*b)?;
        let left_to_right = tc.bind(&[left], *b, false)?;
        let right_to_left = tc.bind(&[right], *a, false)?;
        let forward = tc.infer_type(*forward)?;
        let backward = tc.infer_type(*backward)?;
        Ok(tc.levels.is_zero_equiv(self.level)
            && tc.infer_type(*a)? == prop
            && tc.infer_type(*b)? == prop
            && tc.is_def_eq(forward, left_to_right)?
            && tc.is_def_eq(backward, right_to_left)?)
    }

    pub(super) fn canonical_nonempty(
        &self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
    ) -> Result<bool> {
        let ([u], [alpha], [member]) = (
            block.levels.as_slice(),
            self.params.as_slice(),
            self.members.as_slice(),
        ) else {
            return Ok(false);
        };
        let ([], [intro]) = (member.indices.as_slice(), member.cases.as_slice()) else {
            return Ok(false);
        };
        let [value] = intro.fields.as_slice() else {
            return Ok(false);
        };
        let sort = tc.exprs.sort(*u).ok_or(ArenaExhausted)?;
        Ok(tc.levels.is_zero_equiv(self.level)
            && tc.infer_type(*alpha)? == sort
            && tc.infer_type(*value)? == *alpha)
    }

    fn check_primitive_shapes(&self, tc: &mut TypeChecker<'_>, block: &Block<'_>) -> Result<()> {
        for member in self.members.iter().take(block.types.len()) {
            if !matches!(member.name.as_str(), "Nat" | "Bool") {
                continue;
            }
            let zero = tc.levels.zero();
            let one = tc.levels.succ(zero).ok_or(ArenaExhausted)?;
            require(
                self.members.len() == 1
                    && self.params.is_empty()
                    && member.indices.is_empty()
                    && block.levels.is_empty()
                    && tc.levels.is_equiv(self.level, one),
                "invalid primitive family",
            )?;
            let [first, second] = member.cases.as_slice() else {
                return Err(InvalidInductive("invalid primitive constructors"));
            };
            let valid = if member.name == "Nat" {
                first.name == "Nat.zero"
                    && second.name == "Nat.succ"
                    && matches!(second.fields.as_slice(), [n] if tc.infer_type(*n)? == member.base)
            } else {
                first.name == "Bool.false" && second.name == "Bool.true" && second.fields.is_empty()
            };
            require(
                first.fields.is_empty() && valid,
                "invalid primitive constructors",
            )?;
        }
        Ok(())
    }

    const fn singleton(&self) -> bool {
        let [member] = self.members.as_slice() else {
            return false;
        };
        match member.cases.as_slice() {
            [] => true,
            [case] => case.singleton,
            _ => false,
        }
    }
}
