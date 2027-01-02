use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::{Block, Family, FamilyRules, Member, Result, count, require};
use crate::check::DeclarationRules;
use crate::env::Declaration;
use crate::error::KernelError::{InvalidExpr, InvalidInductive};
use crate::expr::Expr;
use crate::infer::TypeChecker;

impl<'a> Block<'a> {
    pub(super) fn read(tc: &mut TypeChecker<'_>, decls: &'a [Declaration]) -> Result<Self> {
        let mut types = Vec::new();
        let mut ctors = Vec::new();
        let mut recs = Vec::new();
        let mut seen = BTreeSet::new();
        for decl in decls {
            let ids = tc.validate_decl_header(decl.header())?;
            require(seen.insert(decl.name()), "duplicate declaration")?;
            match decl {
                Declaration::Inductive {
                    is_unsafe: false,
                    header,
                    ..
                } => {
                    tc.ensure_sort_of(header.ty)?;
                    types.push(decl);
                }
                Declaration::Constructor {
                    is_unsafe: false, ..
                } => ctors.push(decl),
                Declaration::Recursor {
                    is_unsafe: false,
                    rules,
                    ..
                } => {
                    tc.check_recursor_rules(decl.name(), rules, &ids)?;
                    recs.push(decl);
                }
                _ => return Err(InvalidInductive("unsafe or unrelated declaration")),
            }
        }
        let Some(Declaration::Inductive {
            header, num_nested, ..
        }) = types.first()
        else {
            return Err(InvalidInductive("empty family"));
        };
        let all = types.iter().map(|d| String::from(d.name())).collect();
        let levels = tc.universe_params(&header.level_params)?;
        for ty in &types {
            tc.pending
                .insert(String::from(ty.name()), ty.header().clone());
        }
        Ok(Self {
            types,
            ctors,
            recs,
            all,
            levels,
            nested: *num_nested,
        })
    }

    pub(super) fn open(&self, tc: &mut TypeChecker<'_>) -> Result<Family> {
        let Some(Declaration::Inductive {
            header, num_params, ..
        }) = self.types.first()
        else {
            return Err(InvalidExpr);
        };
        let (params, _) = tc.telescope(header.ty, *num_params)?;
        let mut level = None;
        let mut members = Vec::new();
        let mut constructors = self.ctors.iter();
        for ty in &self.types {
            let Declaration::Inductive {
                header: h,
                all,
                num_indices,
                num_params: p,
                num_nested,
                ctors,
                ..
            } = ty
            else {
                return Err(InvalidExpr);
            };
            require(
                all == &self.all
                    && h.level_params == header.level_params
                    && p == num_params
                    && *num_nested == self.nested,
                "inconsistent mutual family",
            )?;
            let head = tc.mk_const_expr(&h.name, &self.levels)?;
            let base = tc.rebuild_app(head, &params)?;
            let tail = tc.infer_type(base)?;
            let (indices, sort) = tc.telescope(tail, *num_indices)?;
            let Some(Expr::Sort(u)) = tc.exprs.get(sort) else {
                return Err(InvalidInductive("invalid index telescope"));
            };
            require(
                tc.levels.is_equiv(*level.get_or_insert(u), u),
                "inconsistent result universes",
            )?;
            for (pos, name) in ctors.iter().enumerate() {
                let Some(Declaration::Constructor {
                    header: c,
                    induct,
                    cidx,
                    num_params: cp,
                    ..
                }) = constructors.next()
                else {
                    return Err(InvalidInductive("missing constructor"));
                };
                require(
                    c.name == *name
                        && *induct == h.name
                        && *cidx == count(pos)?
                        && cp == p
                        && c.level_params == h.level_params,
                    "constructor metadata mismatch",
                )?;
                tc.ensure_sort_of(c.ty)?;
            }
            members.push(Member {
                name: h.name.clone(),
                rec: format!("{}.rec", h.name),
                base,
                indices,
                cases: Vec::new(),
            });
        }
        require(constructors.next().is_none(), "extra constructor")?;
        Ok(Family {
            params,
            level: level.ok_or(InvalidExpr)?,
            members,
        })
    }
}
