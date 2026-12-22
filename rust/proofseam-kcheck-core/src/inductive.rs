use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::check::{KernelError, TypeChecker, isolated};
use crate::env::{Declaration, DeclarationHeader, Environment, InductiveFlags, RecursorRule};
use crate::expr::{BinderInfo, Expr, ExprArena, ExprId};
use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::subst::{abstract_fvars, instantiate_level_params, instantiate1};

use KernelError::{ArenaExhausted, InvalidExpr, InvalidInductive};

type Result<T> = core::result::Result<T, KernelError>;

fn count(n: usize) -> Result<u32> {
    u32::try_from(n).map_err(|_| ArenaExhausted)
}

const fn require(valid: bool, reason: &'static str) -> Result<()> {
    if valid {
        Ok(())
    } else {
        Err(InvalidInductive(reason))
    }
}

pub fn check_and_insert_inductive(
    env: &mut Environment,
    names: &mut NameTable,
    levels: &mut LevelArena,
    exprs: &mut ExprArena,
    declarations: Vec<Declaration>,
) -> Result<()> {
    let primitive = isolated(names, levels, exprs, |names, levels, exprs| {
        check_family(
            &mut TypeChecker::new(env, names, levels, exprs),
            &declarations,
        )
    })?;
    for decl in declarations {
        let name_id = names.lookup(decl.name());
        let idx = env.insert_get_index(decl)?;
        if let Some(id) = name_id {
            names.set_decl_index(id, idx);
        }
    }
    if let Some(name) = primitive {
        env.add_primitive(name);
    }
    Ok(())
}

fn check_family(
    tc: &mut TypeChecker<'_>,
    declarations: &[Declaration],
) -> Result<Option<&'static str>> {
    let block = Block::read(tc, declarations)?;
    let mut family = block.open(tc)?;
    let flags = family.check_constructors(tc, &block)?;
    let rec = block
        .recs
        .first()
        .ok_or(InvalidInductive("missing recursors"))?;
    let derived = family.derive(tc, &block, &rec.header().level_params, flags)?;
    require(
        derived.len() == block.recs.len(),
        "missing or extra recursor",
    )?;
    for expected in derived {
        let provided = block
            .recs
            .iter()
            .find(|d| d.name() == expected.name())
            .ok_or(InvalidInductive("incorrect recursor name"))?;
        tc.check_recursor(provided, expected)?;
    }
    let primitive = match block.all.as_slice() {
        [name] if name == "Nat" => Some("Nat"),
        [name] if name == "Bool" => Some("Bool"),
        [name] if name == "Eq" && family.canonical_eq(tc, &block)? => Some("Eq"),
        [name] if name == "Iff" && family.canonical_iff(tc, &block)? => Some("Iff"),
        [name] if name == "Nonempty" && family.canonical_nonempty(tc, &block)? => Some("Nonempty"),
        _ => None,
    };
    tc.finish()?;
    Ok(primitive)
}

#[cfg(test)]
pub(crate) fn add_test_family(
    env: &mut Environment,
    names: &mut NameTable,
    levels: &mut LevelArena,
    exprs: &mut ExprArena,
    mut decls: Vec<Declaration>,
) -> Result<()> {
    let mut tc = TypeChecker::new(env, names, levels, exprs);
    let block = Block::read(&mut tc, &decls)?;
    let mut family = block.open(&mut tc)?;
    let flags = family.check_constructors(&mut tc, &block)?;
    let mut params = block
        .types
        .first()
        .ok_or(InvalidExpr)?
        .header()
        .level_params
        .clone();
    if tc.levels.is_nonzero(family.level) || family.singleton() {
        params.insert(0, String::from("elim"));
    }
    let generated = family.derive(&mut tc, &block, &params, flags)?;
    decls.extend(generated);
    check_and_insert_inductive(env, names, levels, exprs, decls)
}

struct Block<'a> {
    types: Vec<&'a Declaration>,
    ctors: Vec<&'a Declaration>,
    recs: Vec<&'a Declaration>,
    all: Vec<String>,
    levels: Vec<LevelId>,
    nested: u32,
}

struct Family {
    params: Vec<ExprId>,
    level: LevelId,
    members: Vec<Member>,
}

struct Member {
    name: String,
    rec: String,
    base: ExprId,
    indices: Vec<ExprId>,
    cases: Vec<Case>,
}

struct Case {
    name: String,
    fields: Vec<ExprId>,
    sorts: Vec<LevelId>,
    domains: Vec<ExprId>,
    mentions: bool,
    result: Vec<ExprId>,
    value: ExprId,
    calls: Vec<Call>,
    singleton: bool,
}

#[derive(Clone, Copy)]
struct FamilyDerived {
    v320: bool,
    large: bool,
    is_k: bool,
}

struct Call {
    target: usize,
    binders: Vec<ExprId>,
    args: Vec<ExprId>,
}

impl<'a> Block<'a> {
    fn read(tc: &mut TypeChecker<'_>, decls: &'a [Declaration]) -> Result<Self> {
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

    fn open(&self, tc: &mut TypeChecker<'_>) -> Result<Family> {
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

impl TypeChecker<'_> {
    fn universe_params(&mut self, names: &[String]) -> Result<Vec<LevelId>> {
        names
            .iter()
            .map(|s| {
                let id = self.names.intern(s).ok_or(ArenaExhausted)?;
                self.levels.param(id).ok_or(ArenaExhausted)
            })
            .collect()
    }

    pub(crate) fn local(&mut self, ty: ExprId) -> Result<ExprId> {
        let id = self
            .lctx
            .push_cdecl(NameId(0), ty, BinderInfo::Default)
            .ok_or(ArenaExhausted)?;
        self.exprs.fvar(id).ok_or(ArenaExhausted)
    }

    fn binder_local(&mut self, mut domain: ExprId) -> Result<ExprId> {
        loop {
            let (head, args) = self.unwind_app(domain)?;
            let Some(Expr::Const { name, .. }) = self.exprs.get(head) else {
                break;
            };
            let inner = match (self.names.get(name), args.as_slice()) {
                (Some("outParam" | "semiOutParam"), [inner])
                | (Some("optParam" | "autoParam"), [inner, _]) => *inner,
                _ => break,
            };
            if !self.is_def_eq(domain, inner)? {
                break;
            }
            domain = inner;
        }
        self.local(domain)
    }

    fn telescope(&mut self, mut ty: ExprId, arity: u32) -> Result<(Vec<ExprId>, ExprId)> {
        let mut vars = Vec::new();
        for _ in 0..arity {
            self.tick()?;
            ty = self.whnf(ty)?;
            let Some(Expr::Forall { ty: dom, body, .. }) = self.exprs.get(ty) else {
                return Err(InvalidInductive("truncated telescope"));
            };
            let var = self.binder_local(dom)?;
            vars.push(var);
            ty = instantiate1(self.exprs, body, var)?;
        }
        Ok((vars, self.whnf(ty)?))
    }

    pub(crate) fn bind(&mut self, vars: &[ExprId], body: ExprId, lambda: bool) -> Result<ExprId> {
        let mut fvars = Vec::with_capacity(vars.len());
        for &v in vars {
            let Some(Expr::FVar(f)) = self.exprs.get(v) else {
                return Err(InvalidExpr);
            };
            fvars.push(f);
        }
        let mut body = abstract_fvars(self.exprs, body, &fvars)?;
        while let Some(f) = fvars.pop() {
            let ty = self.lctx.get(f).ok_or(InvalidExpr)?.ty();
            let ty = abstract_fvars(self.exprs, ty, &fvars)?;
            body = if lambda {
                self.exprs.lam(NameId(0), ty, body, BinderInfo::Default)
            } else {
                self.exprs.forall(NameId(0), ty, body, BinderInfo::Default)
            }
            .ok_or(ArenaExhausted)?;
        }
        Ok(body)
    }

    fn mentions_family(&mut self, root: ExprId) -> Result<bool> {
        let mut todo = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            self.tick()?;
            match self.exprs.get(id).ok_or(InvalidExpr)? {
                Expr::Const { name, .. } => {
                    if self
                        .pending
                        .contains_key(self.names.get(name).ok_or(InvalidExpr)?)
                    {
                        return Ok(true);
                    }
                }
                Expr::Forall { ty, body, .. } | Expr::Lam { ty, body, .. } => {
                    todo.extend([ty, body]);
                }
                Expr::Let { ty, val, body, .. } => todo.extend([ty, val, body]),
                Expr::App { fn_expr, arg_expr } => todo.extend([fn_expr, arg_expr]),
                Expr::Proj { struct_expr, .. } | Expr::MData { expr: struct_expr } => {
                    todo.push(struct_expr);
                }
                Expr::Lit(_) | Expr::BVar(_) | Expr::FVar(_) | Expr::Sort(_) => {}
            }
        }
        Ok(false)
    }

    fn has_impredicative_nested(&mut self, root: ExprId) -> Result<bool> {
        let mut todo = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(id) = todo.pop() {
            let id = self.whnf(id)?;
            if !seen.insert(id) {
                continue;
            }
            self.tick()?;
            let node = self.exprs.get(id).ok_or(InvalidExpr)?;
            match node {
                Expr::App { fn_expr, arg_expr } => {
                    let (head, args) = self.unwind_app(id)?;
                    if let Some(Expr::Const { name, .. }) = self.exprs.get(head) {
                        let key = self.names.get(name).ok_or(InvalidExpr)?;
                        let impredicative = matches!(
                            self.env.get(key),
                            Some(Declaration::Inductive {
                                flags: InductiveFlags::V320 {
                                    is_impredicative: true,
                                    ..
                                },
                                ..
                            })
                        );
                        if impredicative {
                            for &arg in &args {
                                if self.mentions_family(arg)? {
                                    return Ok(true);
                                }
                            }
                        }
                    }
                    todo.extend([fn_expr, arg_expr]);
                }
                Expr::Forall { ty, body, .. } | Expr::Lam { ty, body, .. } => {
                    todo.extend([ty, body]);
                }
                Expr::Let { ty, val, body, .. } => todo.extend([ty, val, body]),
                Expr::Proj { struct_expr, .. } | Expr::MData { expr: struct_expr } => {
                    todo.push(struct_expr);
                }
                Expr::Lit(_)
                | Expr::BVar(_)
                | Expr::FVar(_)
                | Expr::Sort(_)
                | Expr::Const { .. } => {}
            }
        }
        Ok(false)
    }

    fn check_free(&mut self, term: ExprId) -> Result<()> {
        require(
            !self.mentions_family(term)?,
            "non-positive occurrence in domain or index",
        )
    }

    fn split_family_app(&mut self, term: ExprId, arity: usize) -> Result<(ExprId, Vec<ExprId>)> {
        let (head, args) = self.unwind_app(term)?;
        let Some(Expr::Const { name, .. }) = self.exprs.get(head) else {
            return Err(InvalidInductive("expected inductive application"));
        };
        let key = self.names.get(name).ok_or(InvalidExpr)?;
        let n = if let Some(Declaration::Inductive { num_params, .. }) = self.env.get(key) {
            *num_params
        } else if self.pending.contains_key(key) {
            count(arity)?
        } else {
            return Err(InvalidInductive(
                "non-positive occurrence under unknown type former",
            ));
        };
        let (params, indices) = args
            .split_at_checked(usize::try_from(n).map_err(|_| InvalidExpr)?)
            .ok_or(InvalidInductive("missing parameters"))?;
        for &idx in indices {
            self.check_free(idx)?;
        }
        Ok((self.rebuild_app(head, params)?, indices.to_vec()))
    }
}

impl Family {
    fn check_constructors(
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

    fn has_nested_impredicative(&self, tc: &mut TypeChecker<'_>) -> Result<bool> {
        for member in &self.members {
            for case in &member.cases {
                for &domain in &case.domains {
                    let domain = tc.whnf(domain)?;
                    if tc.has_impredicative_nested(domain)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    fn has_large_field(&self, tc: &mut TypeChecker<'_>) -> bool {
        for member in &self.members {
            for case in &member.cases {
                for &sort in &case.sorts {
                    if !tc.levels.leq(sort, self.level) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn check_v320_flags(
        &self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
        recursive: bool,
    ) -> Result<FamilyDerived> {
        let root_len = block.types.len();
        let always_prop = tc.levels.is_always_zero(self.level);
        let nested = always_prop && self.has_nested_impredicative(tc)?;
        let large_field = always_prop && !nested && self.has_large_field(tc);
        let impredicative = always_prop && (nested || large_field);
        let is_k = root_len == 1
            && !impredicative
            && always_prop
            && self
                .members
                .first()
                .is_some_and(|m| matches!(m.cases.as_slice(), [case] if case.fields.is_empty()));
        let mut projections = Vec::with_capacity(root_len);
        for member in self.members.iter().take(root_len) {
            projections
                .push(member.cases.len() == 1 && !impredicative && member.indices.is_empty());
        }
        let has_eta = root_len == 1
            && projections.first().is_some_and(|&value| value)
            && self
                .members
                .first()
                .is_some_and(|m| m.cases.iter().all(|case| !case.mentions));
        let has_large_elim = if tc.levels.is_nonzero(self.level) {
            true
        } else if self.members.len() != 1 || impredicative {
            false
        } else {
            self.members
                .first()
                .is_some_and(|m| m.cases.is_empty() || has_eta || is_k)
        };
        self.check_v320_universes(tc, impredicative)?;
        for (idx, ty) in block.types.iter().enumerate() {
            let Declaration::Inductive {
                is_rec,
                flags:
                    InductiveFlags::V320 {
                        is_impredicative,
                        is_k: claimed_k,
                        has_projections,
                        has_eta: claimed_eta,
                        has_large_elim: claimed_large,
                    },
                ..
            } = ty
            else {
                return Err(InvalidExpr);
            };
            let expected_projections = projections.get(idx).copied().unwrap_or(false);
            require(*is_rec == recursive, "incorrect recursive flag")?;
            require(
                *is_impredicative == impredicative,
                "incorrect impredicativity flag",
            )?;
            require(*claimed_k == is_k, "incorrect K-like flag")?;
            require(
                *has_projections == expected_projections,
                "incorrect projections flag",
            )?;
            require(*claimed_eta == has_eta, "incorrect eta flag")?;
            require(
                *claimed_large == has_large_elim,
                "incorrect large-elimination flag",
            )?;
        }
        self.check_v320_nested_members(tc, root_len, impredicative)?;
        Ok(FamilyDerived {
            v320: true,
            large: has_large_elim,
            is_k,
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
    ) -> Result<()> {
        for member in self.members.iter().skip(root_len) {
            let Some(Declaration::Inductive {
                flags:
                    InductiveFlags::V320 {
                        is_k: nested_k,
                        has_projections: nested_projections,
                        ..
                    },
                ..
            }) = tc.env.get(&member.name)
            else {
                return Err(InvalidInductive("nested member flag format"));
            };
            require(!*nested_k, "incorrect nested K-like flag")?;
            require(
                !(impredicative && *nested_projections),
                "incorrect nested projections flag",
            )?;
        }
        Ok(())
    }

    fn canonical_eq(&self, tc: &mut TypeChecker<'_>, block: &Block<'_>) -> Result<bool> {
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

    fn canonical_iff(&self, tc: &mut TypeChecker<'_>, block: &Block<'_>) -> Result<bool> {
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

    fn canonical_nonempty(&self, tc: &mut TypeChecker<'_>, block: &Block<'_>) -> Result<bool> {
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
            let one = tc.levels.succ(tc.levels.zero()).ok_or(ArenaExhausted)?;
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

    fn discover_nested(
        &mut self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
        root: ExprId,
    ) -> Result<()> {
        let mut todo = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            tc.tick()?;
            let node = tc.exprs.get(id).ok_or(InvalidExpr)?;
            match node {
                Expr::App { .. } => {
                    let mut head = id;
                    let mut args = Vec::new();
                    let mut first = true;
                    loop {
                        if first {
                            first = false;
                        } else {
                            tc.tick()?;
                        }
                        match tc.exprs.get(head).ok_or(InvalidExpr)? {
                            Expr::App { fn_expr, arg_expr } => {
                                args.push(arg_expr);
                                head = fn_expr;
                            }
                            Expr::MData { expr: inner } => head = inner,
                            _ => break,
                        }
                    }
                    args.reverse();
                    let nested_params = if let Some(Expr::Const { name, .. }) = tc.exprs.get(head) {
                        let key = String::from(tc.names.get(name).ok_or(InvalidExpr)?);
                        match tc.env.get(&key) {
                            Some(Declaration::Inductive { num_params, .. }) => Some(*num_params),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some(num_params) = nested_params {
                        let n = usize::try_from(num_params).map_err(|_| InvalidExpr)?;
                        if let Some(params) = args.get(..n) {
                            let mut mentions = false;
                            for &param in params {
                                if tc.mentions_family(param)? {
                                    mentions = true;
                                    break;
                                }
                            }
                            if mentions {
                                let base = tc.rebuild_app(head, params)?;
                                self.nested_member(tc, block, base)?;
                                continue;
                            }
                        }
                    }
                    for &arg in args.iter().rev() {
                        todo.push(arg);
                    }
                    todo.push(head);
                }
                Expr::Forall { ty, body, .. } | Expr::Lam { ty, body, .. } => {
                    todo.push(body);
                    todo.push(ty);
                }
                Expr::Let { ty, val, body, .. } => {
                    todo.push(body);
                    todo.push(val);
                    todo.push(ty);
                }
                Expr::Proj { struct_expr, .. } | Expr::MData { expr: struct_expr } => {
                    todo.push(struct_expr);
                }
                Expr::Lit(_)
                | Expr::BVar(_)
                | Expr::FVar(_)
                | Expr::Sort(_)
                | Expr::Const { .. } => {}
            }
        }
        Ok(())
    }

    fn check_case(
        &mut self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
        base: ExprId,
        ctor: &Declaration,
    ) -> Result<Case> {
        let Declaration::Constructor {
            header, num_fields, ..
        } = ctor
        else {
            return Err(InvalidExpr);
        };
        let (head, params) = tc.unwind_app(base)?;
        let Some(Expr::Const { levels, .. }) = tc.exprs.get(head) else {
            return Err(InvalidExpr);
        };
        let us = tc.exprs.get_levels(levels).ok_or(InvalidExpr)?.to_vec();
        let constant = tc.mk_const_expr(&header.name, &us)?;
        let app = tc.rebuild_app(constant, &params)?;
        let ids = header
            .level_params
            .iter()
            .map(|s| tc.names.intern(s).ok_or(ArenaExhausted))
            .collect::<Result<Vec<_>>>()?;
        let mut ty = instantiate_level_params(tc.levels, tc.exprs, header.ty, &ids, &us)?;
        for param in params {
            let pi = tc.whnf(ty)?;
            let Some(Expr::Forall { ty: dom, body, .. }) = tc.exprs.get(pi) else {
                return Err(InvalidInductive("constructor missing parameter"));
            };
            let expected = tc.infer_type(param)?;
            require(
                tc.is_def_eq(dom, expected)?,
                "constructor parameter type mismatch",
            )?;
            ty = instantiate1(tc.exprs, body, param)?;
        }
        let (fields, ret) = tc.telescope(ty, *num_fields)?;
        let (target, result) = tc.split_family_app(ret, self.params.len())?;
        require(
            target == base,
            "wrong constructor result or nonuniform parameters",
        )?;
        let mut calls = Vec::new();
        let mut sorts = Vec::with_capacity(fields.len());
        let mut domains = Vec::with_capacity(fields.len());
        let mut mentions = false;
        let mut singleton = true;
        for &field in &fields {
            let domain = tc.infer_type(field)?;
            self.discover_nested(tc, block, domain)?;
            let u = tc.ensure_sort_of(domain)?;
            let proof = tc.levels.is_zero_equiv(u);
            require(
                tc.levels.is_zero_equiv(self.level) || tc.levels.leq(u, self.level),
                "field universe exceeds inductive universe",
            )?;
            singleton &= proof || result.contains(&field);
            domains.push(domain);
            sorts.push(u);
            if tc.mentions_family(domain)? {
                mentions = true;
                calls.push(self.positive_call(tc, block, field, domain)?);
            }
        }
        let value = tc.rebuild_app(app, &fields)?;
        Ok(Case {
            name: header.name.clone(),
            fields,
            sorts,
            domains,
            mentions,
            result,
            value,
            calls,
            singleton,
        })
    }

    fn positive_call(
        &mut self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
        field: ExprId,
        domain: ExprId,
    ) -> Result<Call> {
        let mut binders = Vec::new();
        let mut ty = tc.whnf(domain)?;
        while let Some(Expr::Forall { ty: dom, body, .. }) = tc.exprs.get(ty) {
            tc.check_free(dom)?;
            let v = tc.binder_local(dom)?;
            binders.push(v);
            let next = instantiate1(tc.exprs, body, v)?;
            ty = tc.whnf(next)?;
        }
        let (base, mut args) = tc.split_family_app(ty, self.params.len())?;
        let target = if let Some(i) = self.members.iter().position(|m| m.base == base) {
            i
        } else {
            self.nested_member(tc, block, base)?
        };
        require(
            self.members.get(target).ok_or(InvalidExpr)?.indices.len() == args.len(),
            "recursive index count mismatch",
        )?;
        args.push(tc.rebuild_app(field, &binders)?);
        Ok(Call {
            target,
            binders,
            args,
        })
    }

    fn nested_member(
        &mut self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
        base: ExprId,
    ) -> Result<usize> {
        let (head, params) = tc.unwind_app(base)?;
        let Expr::Const { name, levels } = tc.exprs.get(head).ok_or(InvalidExpr)? else {
            return Err(InvalidExpr);
        };
        let level_args = tc.exprs.get_levels(levels).ok_or(InvalidExpr)?.to_vec();
        let key = String::from(tc.names.get(name).ok_or(InvalidExpr)?);
        let Some(Declaration::Inductive {
            num_params,
            num_indices,
            all,
            ..
        }) = tc.env.get(&key)
        else {
            return Err(InvalidInductive("nonuniform recursive application"));
        };
        let num_params = *num_params;
        let root_indices = *num_indices;
        let member_names = all.clone();
        require(
            count(params.len())? == num_params,
            "nested family parameter mismatch",
        )?;
        let first = String::from(block.all.first().ok_or(InvalidExpr)?);
        let mut target = None;
        for member_name in member_names {
            let num_indices = if member_name == key {
                root_indices
            } else {
                let Some(Declaration::Inductive {
                    num_params: sibling_params,
                    num_indices,
                    ..
                }) = tc.env.get(&member_name)
                else {
                    return Err(InvalidInductive("nested member not inductive"));
                };
                require(
                    *sibling_params == num_params,
                    "nested family parameter mismatch",
                )?;
                *num_indices
            };
            let sibling_head = tc.mk_const_expr(&member_name, &level_args)?;
            let sibling_base = tc.rebuild_app(sibling_head, &params)?;
            if let Some(pos) = self
                .members
                .iter()
                .position(|m| m.name == member_name && m.base == sibling_base)
            {
                if member_name == key {
                    target = Some(pos);
                }
                continue;
            }
            let pos = self.members.len();
            let n = pos.saturating_sub(block.types.len()).saturating_add(1);
            require(
                count(n)? <= block.nested && pos < block.recs.len(),
                "unexpected nested inductive",
            )?;
            let closed = tc.bind(&self.params, sibling_base, true)?;
            require(
                !tc.exprs.has_fvar(closed),
                "nested parameter captures a local field",
            )?;
            let tail = tc.infer_type(sibling_base)?;
            let (indices, sort) = tc.telescope(tail, num_indices)?;
            for &index in &indices {
                let domain = tc.infer_type(index)?;
                tc.check_free(domain)?;
            }
            let Some(Expr::Sort(u)) = tc.exprs.get(sort) else {
                return Err(InvalidExpr);
            };
            require(
                tc.levels.is_equiv(u, self.level),
                "nested universe mismatch",
            )?;
            self.members.push(Member {
                name: member_name.clone(),
                rec: format!("{first}.rec_{n}"),
                base: sibling_base,
                indices,
                cases: Vec::new(),
            });
            if member_name == key {
                target = Some(pos);
            }
        }
        target.ok_or(InvalidInductive("nested member missing"))
    }
}

struct Recursors {
    prefix: Vec<ExprId>,
    motives: Vec<ExprId>,
    minors: Vec<ExprId>,
    functions: Vec<ExprId>,
}

impl Family {
    fn derive(
        &self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
        universes: &[String],
        flags: FamilyDerived,
    ) -> Result<Vec<Declaration>> {
        let large = flags.large;
        let params = &block
            .types
            .first()
            .ok_or(InvalidExpr)?
            .header()
            .level_params;
        require(
            universes.get(usize::from(large)..) == Some(params.as_slice()),
            "forbidden large elimination or wrong elimination level",
        )?;
        let levels = tc.universe_params(universes)?;
        let elim = if large {
            *levels.first().ok_or(InvalidExpr)?
        } else {
            tc.levels.zero()
        };
        let sort = tc.exprs.sort(elim).ok_or(ArenaExhausted)?;
        let recs = self.synthesize(tc, &levels, sort)?;
        let mut minors = recs.minors.iter();
        let mut result = Vec::new();
        for (member, &motive) in self.members.iter().zip(&recs.motives) {
            let k = if flags.v320 {
                flags.is_k
            } else {
                self.members.len() == 1
                    && tc.levels.is_zero_equiv(self.level)
                    && matches!(member.cases.as_slice(),[case] if case.fields.is_empty())
            };
            let tail = member.major_type(tc, Some(motive), sort)?;
            let ty = tc.bind(&recs.prefix, tail, false)?;
            let mut rules = Vec::new();
            for case in &member.cases {
                let minor = *minors.next().ok_or(InvalidExpr)?;
                if !flags.v320 || large {
                    rules.push(recs.rule(tc, minor, case)?);
                }
            }
            result.push(Declaration::Recursor {
                header: DeclarationHeader {
                    name: member.rec.clone(),
                    level_params: universes.to_vec(),
                    ty,
                },
                is_unsafe: false,
                all: block.all.clone(),
                num_params: count(self.params.len())?,
                num_indices: count(member.indices.len())?,
                num_motives: count(recs.motives.len())?,
                num_minors: count(recs.minors.len())?,
                rules,
                k,
            });
        }
        Ok(result)
    }

    fn synthesize(
        &self,
        tc: &mut TypeChecker<'_>,
        levels: &[LevelId],
        sort: ExprId,
    ) -> Result<Recursors> {
        let mut motives = Vec::new();
        for member in &self.members {
            let ty = member.major_type(tc, None, sort)?;
            motives.push(tc.local(ty)?);
        }
        let mut minors = Vec::new();
        for (member, &motive) in self.members.iter().zip(&motives) {
            for case in &member.cases {
                let mut vars = case.fields.clone();
                for call in &case.calls {
                    let ih = call.apply(tc, &motives, false)?;
                    vars.push(tc.local(ih)?);
                }
                let indexed = tc.rebuild_app(motive, &case.result)?;
                let body = tc.exprs.app(indexed, case.value).ok_or(ArenaExhausted)?;
                let ty = tc.bind(&vars, body, false)?;
                minors.push(tc.local(ty)?);
            }
        }
        let mut prefix = self.params.clone();
        prefix.extend(&motives);
        prefix.extend(&minors);
        let mut functions = Vec::new();
        for member in &self.members {
            let head = tc.mk_const_expr(&member.rec, levels)?;
            functions.push(tc.rebuild_app(head, &prefix)?);
        }
        Ok(Recursors {
            prefix,
            motives,
            minors,
            functions,
        })
    }
}

impl Member {
    fn major_type(
        &self,
        tc: &mut TypeChecker<'_>,
        motive: Option<ExprId>,
        sort: ExprId,
    ) -> Result<ExprId> {
        let ty = tc.rebuild_app(self.base, &self.indices)?;
        let major = tc.local(ty)?;
        let mut vars = self.indices.clone();
        vars.push(major);
        let body = if let Some(m) = motive {
            tc.rebuild_app(m, &vars)?
        } else {
            sort
        };
        tc.bind(&vars, body, false)
    }
}

impl Call {
    fn apply(
        &self,
        tc: &mut TypeChecker<'_>,
        functions: &[ExprId],
        lambda: bool,
    ) -> Result<ExprId> {
        let f = *functions.get(self.target).ok_or(InvalidExpr)?;
        let result = tc.rebuild_app(f, &self.args)?;
        tc.bind(&self.binders, result, lambda)
    }
}

impl Recursors {
    fn rule(&self, tc: &mut TypeChecker<'_>, minor: ExprId, case: &Case) -> Result<RecursorRule> {
        let mut body = tc.rebuild_app(minor, &case.fields)?;
        for call in &case.calls {
            let arg = call.apply(tc, &self.functions, true)?;
            body = tc.exprs.app(body, arg).ok_or(ArenaExhausted)?;
        }
        let mut vars = self.prefix.clone();
        vars.extend(&case.fields);
        let rhs = tc.bind(&vars, body, true)?;
        Ok(RecursorRule {
            ctor: case.name.clone(),
            nfields: count(case.fields.len())?,
            rhs,
        })
    }
}

impl TypeChecker<'_> {
    fn check_recursor(&mut self, actual: &Declaration, mut expected: Declaration) -> Result<()> {
        let (
            Declaration::Recursor { header, rules, .. },
            Declaration::Recursor {
                header: wanted,
                rules: cases,
                ..
            },
        ) = (actual, &mut expected)
        else {
            return Err(InvalidExpr);
        };
        self.exact(header.ty, wanted.ty, "recursor signature mismatch")?;
        wanted.ty = header.ty;
        for (rule, case) in rules.iter().zip(cases) {
            require(
                rule.ctor == case.ctor && rule.nfields == case.nfields,
                "rule constructor or arity mismatch",
            )?;
            self.exact(rule.rhs, case.rhs, "recursor rule mismatch")?;
            case.rhs = rule.rhs;
        }
        require(*actual == expected, "recursor metadata mismatch")
    }

    fn exact(&mut self, actual: ExprId, expected: ExprId, reason: &'static str) -> Result<()> {
        let mut todo = vec![(actual, expected)];
        let mut seen = BTreeSet::new();
        while let Some((a, b)) = todo.pop() {
            if a == b || !seen.insert((a, b)) {
                continue;
            }
            self.tick()?;
            let left = self.exprs.get(self.strip_mdata(a)?).ok_or(InvalidExpr)?;
            let right = self.exprs.get(self.strip_mdata(b)?).ok_or(InvalidExpr)?;
            match (left, right) {
                (Expr::Lam { ty, body, .. }, Expr::Lam { ty: t, body: v, .. })
                | (Expr::Forall { ty, body, .. }, Expr::Forall { ty: t, body: v, .. }) => {
                    todo.extend([(ty, t), (body, v)]);
                }
                (
                    Expr::App {
                        fn_expr: f,
                        arg_expr: x,
                    },
                    Expr::App {
                        fn_expr: g,
                        arg_expr: y,
                    },
                ) => todo.extend([(f, g), (x, y)]),
                (Expr::Const { name: n, levels: u }, Expr::Const { name: m, levels: v }) => {
                    require(n == m && self.is_def_eq_levels(u, v)?, reason)?;
                }
                (Expr::Sort(u), Expr::Sort(v)) => require(self.levels.is_equiv(u, v), reason)?,
                (
                    Expr::Proj {
                        type_name: n,
                        idx: i,
                        struct_expr: lhs,
                    },
                    Expr::Proj {
                        type_name: m,
                        idx: j,
                        struct_expr: rhs,
                    },
                ) if n == m && i == j => todo.push((lhs, rhs)),
                (
                    Expr::Let { ty, val, body, .. },
                    Expr::Let {
                        ty: t,
                        val: w,
                        body: v,
                        ..
                    },
                ) => todo.extend([(ty, t), (val, w), (body, v)]),
                _ => require(left == right, reason)?,
            }
        }
        Ok(())
    }
}
