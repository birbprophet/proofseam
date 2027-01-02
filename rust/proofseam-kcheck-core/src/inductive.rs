mod block;
mod cases;
mod flags;

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::check::isolated;
use crate::env::{Declaration, DeclarationHeader, Environment, RecursorRule};
use crate::error::KernelError;
use crate::expr::{Expr, ExprArena, ExprId};
use crate::infer::TypeChecker;
use crate::level::{LevelArena, LevelId, NameTable};
use crate::subst::instantiate1;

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
        env.insert(decl)?;
    }
    if let Some(name) = primitive {
        env.primitives.insert(name);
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

trait FamilyRules {
    fn binder_local(&mut self, domain: ExprId) -> Result<ExprId>;
    fn telescope(&mut self, ty: ExprId, arity: u32) -> Result<(Vec<ExprId>, ExprId)>;
    fn mentions_family(&mut self, root: ExprId) -> Result<bool>;
    fn check_free(&mut self, term: ExprId) -> Result<()>;
    fn split_family_app(&mut self, term: ExprId, arity: usize) -> Result<(ExprId, Vec<ExprId>)>;
    fn check_recursor(&mut self, actual: &Declaration, expected: Declaration) -> Result<()>;
    fn exact(&mut self, actual: ExprId, expected: ExprId, reason: &'static str) -> Result<()>;
}

impl FamilyRules for TypeChecker<'_> {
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
