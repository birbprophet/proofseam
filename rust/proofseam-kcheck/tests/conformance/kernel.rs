use proofseam_kcheck_core::check::{KernelError, KernelError::ArenaExhausted};
use proofseam_kcheck_core::env::{Declaration, DeclarationHeader, Environment, RecursorRule};
use proofseam_kcheck_core::expr::{BinderInfo, ExprArena, ExprId, FVarId};
use proofseam_kcheck_core::inductive::check_and_insert_inductive;
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::subst::abstract1;

use super::{Result, Snapshot};

#[derive(Default)]
pub(crate) struct Kernel {
    pub(crate) names: NameTable,
    pub(crate) levels: LevelArena,
    pub(crate) exprs: ExprArena,
    pub(crate) env: Environment,
    pub(crate) next_var: u32,
    pub(crate) small_elim: bool,
}

#[derive(Clone, Copy)]
pub(crate) struct Var {
    pub(crate) id: FVarId,
    pub(crate) term: ExprId,
    pub(crate) ty: ExprId,
}

pub(crate) struct Field {
    pub(crate) ty: ExprId,
    pub(crate) index: bool,
    pub(crate) recursive: Option<Vec<ExprId>>,
}

pub(crate) struct Case {
    pub(crate) name: String,
    pub(crate) fields: Vec<Var>,
    pub(crate) calls: Vec<(Var, Vec<Var>)>,
    pub(crate) minor: Var,
}

pub(crate) fn header(name: &str, ty: ExprId) -> DeclarationHeader {
    DeclarationHeader {
        name: name.into(),
        level_params: vec![],
        ty,
    }
}

impl Kernel {
    pub(crate) fn constant(&mut self, name: &str, levels: &[LevelId]) -> Result<ExprId> {
        let id = self.names.intern(name).ok_or(ArenaExhausted)?;
        Ok(self.exprs.const_expr(id, levels).ok_or(ArenaExhausted)?)
    }

    pub(crate) fn apps(
        &mut self,
        mut f: ExprId,
        args: impl IntoIterator<Item = ExprId>,
    ) -> Result<ExprId> {
        for arg in args {
            f = self.exprs.app(f, arg).ok_or(ArenaExhausted)?;
        }
        Ok(f)
    }

    pub(crate) fn var(&mut self, ty: ExprId) -> Result<Var> {
        let id = FVarId(self.next_var);
        self.next_var = self.next_var.checked_add(1).ok_or(ArenaExhausted)?;
        let term = self.exprs.fvar(id).ok_or(ArenaExhausted)?;
        Ok(Var { id, term, ty })
    }

    pub(crate) fn pi(&mut self, ty: ExprId, body: ExprId) -> Result<ExprId> {
        Ok(self
            .exprs
            .forall(NameId(0), ty, body, BinderInfo::Default)
            .ok_or(ArenaExhausted)?)
    }

    pub(crate) fn bind(&mut self, vars: &[Var], mut body: ExprId, lambda: bool) -> Result<ExprId> {
        for v in vars.iter().rev() {
            body = abstract1(&mut self.exprs, body, v.id)?;
            body = if lambda {
                self.exprs
                    .lam(NameId(0), v.ty, body, BinderInfo::Default)
                    .ok_or(ArenaExhausted)?
            } else {
                self.pi(v.ty, body)?
            };
        }
        Ok(body)
    }

    pub(crate) fn case(
        &mut self,
        name: String,
        fields: &[Field],
        family: ExprId,
        motive: Var,
    ) -> Result<(Case, ExprId)> {
        let ctor = self.constant(&name, &[])?;
        let mut value = ctor;
        let mut result = family;
        let mut target = motive.term;
        let mut vars = Vec::new();
        let mut calls = Vec::new();
        let mut hypotheses = Vec::new();
        for field in fields {
            let v = self.var(field.ty)?;
            vars.push(v);
            value = self.apps(value, [v.term])?;
            if field.index {
                result = self.apps(result, [v.term])?;
                target = self.apps(target, [v.term])?;
            }
            if let Some(domains) = &field.recursive {
                let args = domains
                    .iter()
                    .map(|ty| self.var(*ty))
                    .collect::<Result<Vec<_>>>()?;
                let child = self.apps(v.term, args.iter().map(|arg| arg.term))?;
                let ih = self.apps(motive.term, [child])?;
                let ty = self.bind(&args, ih, false)?;
                hypotheses.push(self.var(ty)?);
                calls.push((v, args));
            }
        }
        let ctor_ty = self.bind(&vars, result, false)?;
        let goal = self.apps(target, [value])?;
        let tail = self.bind(&hypotheses, goal, false)?;
        let minor_ty = self.bind(&vars, tail, false)?;
        let minor = self.var(minor_ty)?;
        Ok((
            Case {
                name,
                fields: vars,
                calls,
                minor,
            },
            ctor_ty,
        ))
    }

    pub(crate) fn rule(
        &mut self,
        case: &Case,
        rec: ExprId,
        params: &[Var],
    ) -> Result<RecursorRule> {
        let mut body = self.apps(case.minor.term, case.fields.iter().map(|v| v.term))?;
        for (field, args) in &case.calls {
            let child = self.apps(field.term, args.iter().map(|v| v.term))?;
            let call = self.apps(rec, [child])?;
            let ih = self.bind(args, call, true)?;
            body = self.apps(body, [ih])?;
        }
        let rhs = self.bind(&case.fields, body, true)?;
        Ok(RecursorRule {
            ctor: case.name.clone(),
            nfields: case.fields.len().try_into()?,
            rhs: self.bind(params, rhs, true)?,
        })
    }

    pub(crate) fn block(
        &mut self,
        name: &str,
        prop: bool,
        ctors: Vec<(String, Vec<Field>)>,
    ) -> Result<Vec<Declaration>> {
        let zero = self.levels.zero();
        let sort = if prop {
            zero
        } else {
            self.levels.succ(zero).ok_or(ArenaExhausted)?
        };
        let mut ty = self.exprs.sort(sort).ok_or(ArenaExhausted)?;
        let family = self.constant(name, &[])?;
        let mut major_ty = family;
        let mut indices = Vec::new();
        if let Some((_, fields)) = ctors.first() {
            for field in fields.iter().filter(|f| f.index) {
                let index = self.var(field.ty)?;
                indices.push(index);
                major_ty = self.apps(major_ty, [index.term])?;
                ty = self.pi(field.ty, ty)?;
            }
        }
        let num_indices = u32::try_from(indices.len())?;
        let major = self.var(major_ty)?;
        indices.push(major);
        let u = self.names.intern("u").ok_or(ArenaExhausted)?;
        let (elim, level_params, levels) = if self.small_elim {
            (zero, vec![], vec![])
        } else {
            let elim = self.levels.param(u).ok_or(ArenaExhausted)?;
            (elim, vec!["u".into()], vec![elim])
        };
        let universe = self.exprs.sort(elim).ok_or(ArenaExhausted)?;
        let motive_ty = self.bind(&indices, universe, false)?;
        let motive = self.var(motive_ty)?;
        let mut params = vec![motive];
        let mut cases = Vec::new();
        let mut decls = vec![Declaration::Inductive {
            header: header(name, ty),
            is_unsafe: false,
            num_params: 0,
            num_indices,
            num_nested: 0,
            all: vec![name.into()],
            ctors: ctors.iter().map(|(n, _)| n.clone()).collect(),
            is_rec: ctors
                .iter()
                .any(|(_, fs)| fs.iter().any(|f| f.recursive.is_some())),
            is_reflexive: ctors.iter().any(|(_, fs)| {
                fs.iter()
                    .any(|f| f.recursive.as_ref().is_some_and(|d| !d.is_empty()))
            }),
            flags: proofseam_kcheck_core::env::InductiveFlags::V310,
        }];
        for (ctor, fields) in ctors {
            let (case, ctor_ty) = self.case(ctor, &fields, family, motive)?;
            decls.push(Declaration::Constructor {
                header: header(&case.name, ctor_ty),
                is_unsafe: false,
                induct: name.into(),
                cidx: cases.len().try_into()?,
                num_params: 0,
                num_fields: fields.len().try_into()?,
            });
            params.push(case.minor);
            cases.push(case);
        }
        let rec_name = format!("{name}.rec");
        let head = self.constant(&rec_name, &levels)?;
        let rec = self.apps(head, params.iter().map(|v| v.term))?;
        let rules = cases
            .iter()
            .map(|case| self.rule(case, rec, &params))
            .collect::<Result<Vec<_>>>()?;
        let target = self.apps(motive.term, indices.iter().map(|v| v.term))?;
        let tail = self.bind(&indices, target, false)?;
        let signature = self.bind(&params, tail, false)?;
        decls.push(Declaration::Recursor {
            header: DeclarationHeader {
                name: rec_name,
                level_params,
                ty: signature,
            },
            is_unsafe: false,
            all: vec![name.into()],
            num_params: 0,
            num_indices,
            num_motives: 1,
            num_minors: cases.len().try_into()?,
            rules,
            k: prop && matches!(cases.as_slice(), [c] if c.fields.is_empty()),
        });
        Ok(decls)
    }

    pub(crate) fn snapshot(&self) -> Snapshot {
        Snapshot::take(&self.env, &self.names, &self.levels, &self.exprs)
    }

    pub(crate) fn assert_unchanged(&self, before: &Snapshot, label: &str) {
        before.assert_unchanged(&self.env, &self.names, &self.levels, &self.exprs, label);
    }

    pub(crate) fn check(
        &mut self,
        block: Vec<Declaration>) -> std::result::Result<(,
    ), KernelError> {
        let before = self.snapshot();
        let verdict = check_and_insert_inductive(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            block,
        );
        if verdict.is_err() {
            self.assert_unchanged(&before, "inductive block");
        }
        verdict
    }

    pub(crate) fn add_nat(&mut self) -> Result<()> {
        let ty = self.constant("Nat", &[])?;
        let pred = Field {
            ty,
            index: false,
            recursive: Some(vec![]),
        };
        let block = self.block(
            "Nat",
            false,
            vec![("Nat.zero".into(), vec![]), ("Nat.succ".into(), vec![pred])],
        )?;
        Ok(self.check(block)?)
    }
}
