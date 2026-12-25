mod mirror;

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::io::{ErrorKind, Write};
use std::path::Path;
use std::process::{Command, Stdio};

use proofseam_kcheck_core::check::{
    CacheEvictionPolicy, KernelError, TypeChecker, check_and_insert_decl,
};
use proofseam_kcheck_core::env::{
    Declaration, DeclarationHeader, Environment, ReducibilityHint, Safety,
};
use proofseam_kcheck_core::expr::{BinderInfo, ExprArena, ExprId, FVarId, Proof};
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;
use proofseam_kcheck_core::subst::LocalContext;

#[path = "support/snapshot.rs"]
mod snapshot;

use snapshot::Snapshot;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const GOLDEN_VECTORS: &str = include_str!("../vectors/session-boundary.ndjson");
const ORACLE_SEED: u32 = 175;
const SEED_COUNT: u32 = 64;
const MAX_SEED_COUNT: u32 = 1024;

fn seed_count(default: u32) -> Result<u32> {
    assert!(default > 0 && default <= MAX_SEED_COUNT);
    match std::env::var("PROOFSEAM_KCHECK_SEEDS") {
        Ok(raw) => {
            let parsed = raw
                .trim()
                .parse::<u32>()
                .map_err(|err| format!("invalid PROOFSEAM_KCHECK_SEEDS={raw:?}: {err}"))?;
            if parsed == 0 || parsed > MAX_SEED_COUNT {
                return Err(format!(
                    "PROOFSEAM_KCHECK_SEEDS must be in 1..={MAX_SEED_COUNT}, got {parsed}"
                )
                .into());
            }
            Ok(parsed)
        }
        Err(std::env::VarError::NotPresent) => Ok(default),
        Err(err) => Err(format!("unreadable PROOFSEAM_KCHECK_SEEDS: {err}").into()),
    }
}

fn live_oracle(seed: u32) -> Result<Option<String>> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let build = match Command::new("lake")
        .current_dir(&dir)
        .args(["build", "proofseam.kcheck.session"])
        .status()
    {
        Ok(status) => status,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(err.into()),
    };
    assert!(build.success(), "Lean session oracle build failed: {build}");
    let mut child = Command::new("lake")
        .current_dir(dir)
        .args(["env", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let script = format!(
        "import proofseam.kcheck.session\n#eval (Proofseam.KCheck.Session.vectors {seed}).forM IO.println\n"
    );
    child
        .stdin
        .take()
        .ok_or("missing Lean stdin")?
        .write_all(script.as_bytes())?;
    let output = child.wait_with_output()?;
    let rows = String::from_utf8(output.stdout)?;
    assert!(
        output.status.success(),
        "Lean session oracle failed: {rows}"
    );
    Ok(Some(rows))
}

struct SessionRow<'a> {
    domain: &'a str,
    verdict: bool,
    payload: &'a str,
}

fn parse_row(line: &str) -> Result<SessionRow<'_>> {
    let inner = line
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or("malformed JSONL row")?;
    let (domain_raw, rest) = inner.split_once(',').ok_or("missing domain separator")?;
    let (verdict_raw, payload_raw) = rest.split_once(',').ok_or("missing verdict separator")?;
    let domain = domain_raw
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or("malformed domain string")?;
    let verdict = match verdict_raw {
        "true" => true,
        "false" => false,
        other => return Err(format!("invalid boolean verdict: {other}").into()),
    };
    let payload = payload_raw
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or("malformed payload string")?;
    Ok(SessionRow {
        domain,
        verdict,
        payload,
    })
}

#[derive(Default)]
struct State {
    accepted: Vec<Declaration>,
    names: NameTable,
    levels: LevelArena,
    exprs: ExprArena,
    env: Environment,
}

const fn is_limit(verdict: &mirror::Verdict) -> bool {
    matches!(
        verdict,
        Err(KernelError::StepLimitExceeded
            | KernelError::DepthLimitExceeded
            | KernelError::ArenaExhausted)
    )
}

impl State {
    fn with_limits(limits: Limits) -> Self {
        Self {
            accepted: Vec::new(),
            names: NameTable::new(),
            levels: LevelArena::new(),
            exprs: ExprArena::new(),
            env: Environment::with_limits(AxiomPolicy::standard(), limits),
        }
    }

    fn level_nat(&mut self, n: u32) -> Result<LevelId> {
        let mut cur = self.levels.zero();
        for _ in 0..n {
            cur = self.levels.succ(cur).ok_or(KernelError::ArenaExhausted)?;
        }
        Ok(cur)
    }

    fn level_param(&mut self, name: &str) -> Result<LevelId> {
        let id = self.names.intern(name).ok_or(KernelError::ArenaExhausted)?;
        Ok(self.levels.param(id).ok_or(KernelError::ArenaExhausted)?)
    }

    fn sort(&mut self, lvl: LevelId) -> Result<ExprId> {
        Ok(self.exprs.sort(lvl).ok_or(KernelError::ArenaExhausted)?)
    }

    fn constant(&mut self, name: &str, lvls: &[LevelId]) -> Result<ExprId> {
        let id = self.names.intern(name).ok_or(KernelError::ArenaExhausted)?;
        Ok(self
            .exprs
            .const_expr(id, lvls)
            .ok_or(KernelError::ArenaExhausted)?)
    }

    fn app(&mut self, f: ExprId, a: ExprId) -> Result<ExprId> {
        Ok(self.exprs.app(f, a).ok_or(KernelError::ArenaExhausted)?)
    }

    fn lam(&mut self, dom: ExprId, body: ExprId) -> Result<ExprId> {
        Ok(self
            .exprs
            .lam(NameId(0), dom, body, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?)
    }

    fn pi(&mut self, dom: ExprId, body: ExprId) -> Result<ExprId> {
        Ok(self
            .exprs
            .forall(NameId(0), dom, body, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?)
    }

    fn bvar(&mut self, idx: u32) -> Result<ExprId> {
        Ok(self.exprs.bvar(idx).ok_or(KernelError::ArenaExhausted)?)
    }

    fn check_insert(&mut self, decl: Declaration) -> std::result::Result<(), KernelError> {
        let source = mirror::Source {
            names: &self.names,
            levels: &self.levels,
            exprs: &self.exprs,
            locals: &BTreeMap::new(),
        };
        let mirrored = mirror::admit(
            &source,
            &self.accepted,
            &decl,
            &AxiomPolicy::standard(),
            Limits::DEFAULT,
        )?;
        let before = self.snapshot();
        let label = String::from(decl.name());
        let verdict = check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decl.clone(),
        );
        if !is_limit(&verdict) {
            assert_eq!(
                verdict.is_ok(),
                mirrored.is_ok(),
                "{label}: {verdict:?} against {mirrored:?}"
            );
        }
        if verdict.is_ok() {
            self.accepted.push(decl);
        } else {
            self.assert_unchanged(&before, &label);
        }
        verdict
    }

    fn snapshot(&self) -> Snapshot {
        Snapshot::take(&self.env, &self.names, &self.levels, &self.exprs)
    }

    fn assert_unchanged(&self, before: &Snapshot, label: &str) {
        before.assert_unchanged(&self.env, &self.names, &self.levels, &self.exprs, label);
    }

    fn decl_names(&self) -> BTreeSet<String> {
        self.env
            .iter()
            .map(|(name, _)| String::from(name))
            .collect()
    }
}

fn mk_header(name: &str, params: &[String], ty: ExprId) -> DeclarationHeader {
    DeclarationHeader {
        name: String::from(name),
        level_params: params.to_vec(),
        ty,
    }
}

fn replay_typing_isolation(payload: &str, expected: bool) -> Result<()> {
    let mut parts = payload.split_ascii_whitespace();
    let kind = parts.next().ok_or("missing typing_isolation kind")?;
    let u: u32 = parts.next().ok_or("missing u")?.parse()?;
    let v: u32 = parts.next().ok_or("missing v")?.parse()?;

    let mut st = State::default();
    let dom_lvl = st.level_nat(u)?;
    let dom_lvl_succ = st.levels.succ(dom_lvl).ok_or(KernelError::ArenaExhausted)?;
    let body_lvl = st.level_nat(v)?;
    let sort_dom = st.sort(dom_lvl)?;
    let sort_dom_succ = st.sort(dom_lvl_succ)?;
    let sort_body = st.sort(body_lvl)?;

    let term = match kind {
        "erased_ill_typed" => {
            let bad_arg = st.app(sort_dom, sort_dom)?;
            let fun = st.lam(sort_dom, sort_body)?;
            st.app(fun, bad_arg)?
        }
        "erased_type_mismatch" => {
            let fun = st.lam(sort_dom, sort_body)?;
            st.app(fun, sort_dom_succ)?
        }
        "well_typed_erased" => {
            let fun = st.lam(sort_dom_succ, sort_body)?;
            st.app(fun, sort_dom)?
        }
        other => return Err(format!("unknown typing_isolation kind: {other}").into()),
    };

    let mut tc = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    let reduced = tc.whnf(term)?;
    assert_eq!(reduced, sort_body);
    assert!(tc.infer_type(reduced).is_ok());
    let cached_typing = tc.infer_type(term);
    assert_eq!(
        cached_typing.is_ok(),
        expected,
        "typing_isolation {payload}"
    );

    let mut fresh_tc = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    let fresh_typing = fresh_tc.infer_type(term);
    assert_eq!(
        fresh_typing.is_ok(),
        expected,
        "fresh typing_isolation {payload}"
    );
    Ok(())
}

fn replay_scope_guard(payload: &str, expected: bool) -> Result<()> {
    let mut parts = payload.split_ascii_whitespace();
    let kind = parts.next().ok_or("missing scope_guard kind")?;
    let decl_u: u32 = parts.next().ok_or("missing decl_u")?.parse()?;
    let used_u: u32 = parts.next().ok_or("missing used_u")?.parse()?;
    let env_const: u32 = parts.next().ok_or("missing env_const")?.parse()?;
    let used_const: u32 = parts.next().ok_or("missing used_const")?.parse()?;

    let mut st = State::default();
    let zero = st.levels.zero();
    let prop = st.sort(zero)?;
    let one = st.level_nat(1)?;
    let type0 = st.sort(one)?;
    if env_const != 0 {
        let base_name = format!("C{env_const}");
        st.check_insert(Declaration::Definition {
            header: mk_header(&base_name, &[], type0),
            value: prop,
            hints: ReducibilityHint::Regular(1),
            safety: Safety::Safe,
            all: vec![base_name],
        })?;
    }

    let used_u_name = format!("u{used_u}");
    let decl_u_name = format!("u{decl_u}");
    let warm_lvl = st.level_param(&used_u_name)?;
    let warm_sort = st.sort(warm_lvl)?;
    let warm_lvl_succ = st
        .levels
        .succ(warm_lvl)
        .ok_or(KernelError::ArenaExhausted)?;
    let warm_sort_succ = st.sort(warm_lvl_succ)?;

    if env_const != 0 {
        let warm_name = format!("Warm_{kind}_{used_u}");
        st.check_insert(Declaration::Definition {
            header: mk_header(
                &warm_name,
                std::slice::from_ref(&used_u_name),
                warm_sort_succ,
            ),
            value: warm_sort,
            hints: ReducibilityHint::Regular(1),
            safety: Safety::Safe,
            all: vec![warm_name],
        })?;
    }

    let used_const_name = format!("C{used_const}");
    let used_const_expr = st.constant(&used_const_name, &[])?;
    let target_val = st.lam(type0, warm_sort)?;
    let target_app = st.app(target_val, used_const_expr)?;
    let candidate_name = format!("Target_{kind}");
    let res = st.check_insert(Declaration::Definition {
        header: mk_header(
            &candidate_name,
            std::slice::from_ref(&decl_u_name),
            warm_sort_succ,
        ),
        value: target_app,
        hints: ReducibilityHint::Regular(2),
        safety: Safety::Safe,
        all: vec![candidate_name.clone()],
    });
    assert_eq!(res.is_ok(), expected, "scope_guard {payload}: {res:?}");
    if !expected {
        assert!(!st.env.contains(&candidate_name));
    }
    Ok(())
}

fn replay_spec_isolation(payload: &str, expected: bool) -> Result<()> {
    let mut parts = payload.split_ascii_whitespace();
    let kind = parts.next().ok_or("missing spec_isolation kind")?;
    let height: u32 = parts.next().ok_or("missing height")?.parse()?;

    let mut st = State::default();
    let zero = st.levels.zero();
    let one = st.level_nat(1)?;
    let two = st.level_nat(2)?;
    let prop = st.sort(zero)?;
    let type0 = st.sort(one)?;
    let type1 = st.sort(two)?;
    let b0 = st.bvar(0)?;

    let ignore_ty = st.pi(type1, type0)?;
    let ignore_val = st.lam(type1, prop)?;
    st.check_insert(Declaration::Definition {
        header: mk_header("Ignore", &[], ignore_ty),
        value: ignore_val,
        hints: ReducibilityHint::Regular(height),
        safety: Safety::Safe,
        all: vec![String::from("Ignore")],
    })?;

    let id_ty = st.pi(type1, type1)?;
    let id_val = st.lam(type1, b0)?;
    st.check_insert(Declaration::Definition {
        header: mk_header("Id", &[], id_ty),
        value: id_val,
        hints: ReducibilityHint::Regular(height),
        safety: Safety::Safe,
        all: vec![String::from("Id")],
    })?;

    let ignore_c = st.constant("Ignore", &[])?;
    let id_c = st.constant("Id", &[])?;
    let (lhs, rhs) = match kind {
        "ignore_arg_diff" => (st.app(ignore_c, prop)?, st.app(ignore_c, type0)?),
        "id_arg_diff" => (st.app(id_c, prop)?, st.app(id_c, type0)?),
        "id_arg_same" => (st.app(id_c, prop)?, st.app(id_c, prop)?),
        other => return Err(format!("unknown spec_isolation kind: {other}").into()),
    };

    let mut tc = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    let r1 = tc.is_def_eq(lhs, rhs)?;
    let r2 = tc.is_def_eq(lhs, rhs)?;
    let r3 = tc.is_def_eq(rhs, lhs)?;
    assert_eq!(r1, expected, "spec_isolation first call {payload}");
    assert_eq!(r2, expected, "spec_isolation cached call {payload}");
    assert_eq!(r3, expected, "spec_isolation symmetric call {payload}");

    let mut fresh_tc = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    let rf = fresh_tc.is_def_eq(lhs, rhs)?;
    assert_eq!(rf, expected, "spec_isolation fresh call {payload}");
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum EvictPolicy {
    All,
    WhnfOnly,
    TypeOnly,
    SpecOnly,
    KeepEveryOther,
}

impl EvictPolicy {
    const fn to_kernel_policy(self) -> CacheEvictionPolicy {
        match self {
            Self::All => CacheEvictionPolicy::All,
            Self::WhnfOnly => CacheEvictionPolicy::WhnfOnly,
            Self::TypeOnly => CacheEvictionPolicy::TypeOnly,
            Self::SpecOnly => CacheEvictionPolicy::DefEqOnly,
            Self::KeepEveryOther => CacheEvictionPolicy::RetainEvenKeys,
        }
    }
}

fn parse_evict_policy(tag: &str) -> Result<EvictPolicy> {
    match tag {
        "evict_all" => Ok(EvictPolicy::All),
        "evict_whnf" => Ok(EvictPolicy::WhnfOnly),
        "evict_type" => Ok(EvictPolicy::TypeOnly),
        "evict_spec" => Ok(EvictPolicy::SpecOnly),
        "evict_half" => Ok(EvictPolicy::KeepEveryOther),
        other => Err(format!("unknown evict policy: {other}").into()),
    }
}

#[derive(Clone, Debug)]
enum DeclRecipe {
    ValidSortDef {
        name: String,
        param: String,
        height: u32,
    },
    BadSortSelfType {
        name: String,
        param: String,
    },
    UnknownConstRef {
        name: String,
        missing: String,
    },
    UnivParamMismatch {
        name: String,
        declared: String,
        used: String,
    },
    ValidConstRef {
        name: String,
        param: String,
        target: String,
        height: u32,
    },
    BadNonPropTheorem {
        name: String,
    },
    ValidPropTheorem {
        name: String,
    },
    ErasedIllTypedDef {
        name: String,
    },
    UnsafeDef {
        name: String,
    },
    DisallowedAxiom {
        name: String,
    },
    IgnoreConstDef {
        name: String,
        height: u32,
    },
    WrapIgnoreDef {
        name: String,
        ignore_fn: String,
        height: u32,
    },
    SpecDefEqProof {
        name: String,
        ignore_fn: String,
    },
    DeepNestedLam {
        name: String,
        depth: u32,
    },
}

#[derive(Clone, Debug)]
enum StreamEvent {
    CheckDecl(DeclRecipe),
    Evict(EvictPolicy),
}

fn build_poly_decl(
    st: &mut State,
    name: &str,
    declared: &str,
    used: &str,
    target: Option<&str>,
    self_type: bool,
    height: u32,
) -> Result<Declaration> {
    let u = st.level_param(used)?;
    let ty = if self_type {
        st.sort(u)?
    } else {
        let u1 = st.levels.succ(u).ok_or(KernelError::ArenaExhausted)?;
        st.sort(u1)?
    };
    let value = match target {
        Some(const_name) => st.constant(const_name, &[u])?,
        None => st.sort(u)?,
    };
    Ok(Declaration::Definition {
        header: mk_header(name, &[String::from(declared)], ty),
        value,
        hints: ReducibilityHint::Regular(height),
        safety: Safety::Safe,
        all: vec![String::from(name)],
    })
}

fn build_spec_decl(st: &mut State, name: &str, ignore_fn: &str) -> Result<Declaration> {
    let prop = st.sort(st.levels.zero())?;
    let prop_arrow_prop = st.pi(prop, prop)?;
    let f = st.constant(ignore_fn, &[])?;
    let f_a = st.app(f, prop)?;
    let f_b = st.app(f, prop_arrow_prop)?;
    let b0 = st.bvar(0)?;
    let ty = st.pi(f_a, f_b)?;
    let value = st.lam(f_a, b0)?;
    Ok(Declaration::Definition {
        header: mk_header(name, &[], ty),
        value,
        hints: ReducibilityHint::Regular(2),
        safety: Safety::Safe,
        all: vec![String::from(name)],
    })
}

fn build_prop_theorem(st: &mut State, name: &str, prop: ExprId) -> Result<Declaration> {
    let b0 = st.bvar(0)?;
    let b1 = st.bvar(1)?;
    let inner_ty = st.pi(b0, b1)?;
    let ty = st.pi(prop, inner_ty)?;
    let inner_val = st.lam(b0, b0)?;
    let value = st.lam(prop, inner_val)?;
    Ok(Declaration::Theorem {
        header: mk_header(name, &[], ty),
        value: Proof::Term(value),
        all: vec![String::from(name)],
    })
}

fn build_wrap_ignore_decl(
    st: &mut State,
    name: &str,
    ignore_fn: &str,
    type0: ExprId,
    height: u32,
) -> Result<Declaration> {
    let ignore_c = st.constant(ignore_fn, &[])?;
    let b0 = st.bvar(0)?;
    let body = st.app(ignore_c, b0)?;
    Ok(Declaration::Definition {
        header: mk_header(name, &[], st.pi(type0, type0)?),
        value: st.lam(type0, body)?,
        hints: ReducibilityHint::Regular(height),
        safety: Safety::Safe,
        all: vec![String::from(name)],
    })
}

fn build_deep_nested_lam(
    st: &mut State,
    name: &str,
    prop: ExprId,
    type0: ExprId,
    depth: u32,
) -> Result<Declaration> {
    let b0 = st.bvar(0)?;
    let id_type0 = st.lam(type0, b0)?;
    let mut value = prop;
    for _ in 0..depth {
        value = st.app(id_type0, value)?;
    }
    Ok(Declaration::Definition {
        header: mk_header(name, &[], type0),
        value,
        hints: ReducibilityHint::Regular(1),
        safety: Safety::Safe,
        all: vec![String::from(name)],
    })
}

fn build_decl(st: &mut State, recipe: &DeclRecipe) -> Result<Declaration> {
    let zero = st.levels.zero();
    let one = st.level_nat(1)?;
    let prop = st.sort(zero)?;
    let type0 = st.sort(one)?;
    match recipe {
        DeclRecipe::ValidSortDef {
            name,
            param,
            height,
        } => build_poly_decl(st, name, param, param, None, false, *height),
        DeclRecipe::BadSortSelfType { name, param } => {
            build_poly_decl(st, name, param, param, None, true, 1)
        }
        DeclRecipe::UnivParamMismatch {
            name,
            declared,
            used,
        } => build_poly_decl(st, name, declared, used, None, false, 1),
        DeclRecipe::ValidConstRef {
            name,
            param,
            target,
            height,
        } => build_poly_decl(st, name, param, param, Some(target), false, *height),
        DeclRecipe::UnknownConstRef { name, missing } => Ok(Declaration::Definition {
            header: mk_header(name, &[], type0),
            value: st.constant(missing, &[])?,
            hints: ReducibilityHint::Regular(1),
            safety: Safety::Safe,
            all: vec![name.clone()],
        }),
        DeclRecipe::BadNonPropTheorem { name } => Ok(Declaration::Theorem {
            header: mk_header(name, &[], type0),
            value: Proof::Term(prop),
            all: vec![name.clone()],
        }),
        DeclRecipe::ValidPropTheorem { name } => build_prop_theorem(st, name, prop),
        DeclRecipe::ErasedIllTypedDef { name } => {
            let bad = st.app(prop, prop)?;
            let fun = st.lam(prop, prop)?;
            let value = st.app(fun, bad)?;
            Ok(Declaration::Definition {
                header: mk_header(name, &[], type0),
                value,
                hints: ReducibilityHint::Regular(1),
                safety: Safety::Safe,
                all: vec![name.clone()],
            })
        }
        DeclRecipe::UnsafeDef { name } => Ok(Declaration::Definition {
            header: mk_header(name, &[], type0),
            value: prop,
            hints: ReducibilityHint::Regular(1),
            safety: Safety::Unsafe,
            all: vec![name.clone()],
        }),
        DeclRecipe::DisallowedAxiom { name } => Ok(Declaration::Axiom {
            header: mk_header(name, &[], type0),
            is_unsafe: false,
        }),
        DeclRecipe::IgnoreConstDef { name, height } => Ok(Declaration::Definition {
            header: mk_header(name, &[], st.pi(type0, type0)?),
            value: st.lam(type0, prop)?,
            hints: ReducibilityHint::Regular(*height),
            safety: Safety::Safe,
            all: vec![name.clone()],
        }),
        DeclRecipe::WrapIgnoreDef {
            name,
            ignore_fn,
            height,
        } => build_wrap_ignore_decl(st, name, ignore_fn, type0, *height),
        DeclRecipe::SpecDefEqProof { name, ignore_fn } => build_spec_decl(st, name, ignore_fn),
        DeclRecipe::DeepNestedLam { name, depth } => {
            build_deep_nested_lam(st, name, prop, type0, *depth)
        }
    }
}

#[derive(Clone, Copy)]
struct SpecPair {
    wrap_a: ExprId,
    wrap_b: ExprId,
    ign_a: ExprId,
    ign_b: ExprId,
}

fn mk_erased_redex(st: &mut State, sort_expr: ExprId) -> Result<ExprId> {
    let bad_arg = st.app(sort_expr, sort_expr)?;
    let erased_fun = st.lam(sort_expr, sort_expr)?;
    st.app(erased_fun, bad_arg)
}

struct ProbeKit {
    prop: ExprId,
    type0: ExprId,
    type1: ExprId,
    fvar0: ExprId,
    fvar1: ExprId,
    erased_a: (ExprId, ExprId),
    erased_b: (ExprId, ExprId),
    type_a: (ExprId, ExprId),
    type_b: (ExprId, ExprId),
    unequal_a: (ExprId, ExprId),
    unequal_b: (ExprId, ExprId),
    spec_pair: Option<(String, String, SpecPair)>,
}

impl ProbeKit {
    fn build(st: &mut State, events: &[StreamEvent]) -> Result<Self> {
        let zero = st.levels.zero();
        let one = st.level_nat(1)?;
        let two = st.level_nat(2)?;
        let three = st.level_nat(3)?;
        let four = st.level_nat(4)?;
        let prop = st.sort(zero)?;
        let type0 = st.sort(one)?;
        let type1 = st.sort(two)?;
        let type2 = st.sort(three)?;
        let type3 = st.sort(four)?;
        let fvar0 = st
            .exprs
            .fvar(FVarId(0))
            .ok_or(KernelError::ArenaExhausted)?;
        let fvar1 = st
            .exprs
            .fvar(FVarId(1))
            .ok_or(KernelError::ArenaExhausted)?;

        let erased_bad = mk_erased_redex(st, prop)?;
        let erased_alt_0 = mk_erased_redex(st, type0)?;
        let erased_b = if erased_bad.0 & 1 == erased_alt_0.0 & 1 {
            (mk_erased_redex(st, type1)?, type1)
        } else {
            (erased_alt_0, type0)
        };
        let erased_a = (erased_bad, prop);
        assert_ne!(erased_a.0.0 & 1, erased_b.0.0 & 1);

        let (type_a, type_b) = if prop.0 & 1 == type0.0 & 1 {
            ((type1, type2), (type2, type3))
        } else {
            ((prop, type0), (type0, type1))
        };
        assert_ne!(type_a.0.0 & 1, type_b.0.0 & 1);

        let (unequal_a, unequal_b) = if prop.0.max(type0.0) & 1 == type0.0.max(type1.0) & 1 {
            ((prop, type1), (prop, type2))
        } else {
            ((prop, type0), (type0, type1))
        };
        assert_ne!(
            unequal_a.0.0.max(unequal_a.1.0) & 1,
            unequal_b.0.0.max(unequal_b.1.0) & 1
        );

        let mut spec_pair = None;
        for ev in events {
            if let StreamEvent::CheckDecl(DeclRecipe::WrapIgnoreDef {
                name, ignore_fn, ..
            }) = ev
            {
                let prop_arrow_prop = st.pi(prop, prop)?;
                let wrap_c = st.constant(name, &[])?;
                let ign_c = st.constant(ignore_fn, &[])?;
                let wrap_a = st.app(wrap_c, prop)?;
                let wrap_b = st.app(wrap_c, prop_arrow_prop)?;
                let ign_a = st.app(ign_c, prop)?;
                let ign_b_first = st.app(ign_c, prop_arrow_prop)?;
                let ign_b = if wrap_a.0.max(wrap_b.0) & 1 == ign_a.0.max(ign_b_first.0) & 1 {
                    let p2 = st.pi(prop, prop_arrow_prop)?;
                    let p3 = st.pi(prop, p2)?;
                    st.app(ign_c, p3)?
                } else {
                    ign_b_first
                };
                assert_ne!(wrap_a.0.max(wrap_b.0) & 1, ign_a.0.max(ign_b.0) & 1);
                spec_pair = Some((
                    name.clone(),
                    ignore_fn.clone(),
                    SpecPair {
                        wrap_a,
                        wrap_b,
                        ign_a,
                        ign_b,
                    },
                ));
                break;
            }
        }

        Ok(Self {
            prop,
            type0,
            type1,
            fvar0,
            fvar1,
            erased_a,
            erased_b,
            type_a,
            type_b,
            unequal_a,
            unequal_b,
            spec_pair,
        })
    }

    fn active_spec(&self, env: &Environment) -> Option<SpecPair> {
        let (wrap_name, ign_name, pair) = self.spec_pair.as_ref()?;
        if env.contains(wrap_name) && env.contains(ign_name) {
            Some(*pair)
        } else {
            None
        }
    }

    fn full_caches(&self, env: &Environment) -> SessionCaches {
        let mut caches = SessionCaches::default();
        caches.push_whnf(self.erased_a.0, self.erased_a.1);
        caches.push_whnf(self.erased_b.0, self.erased_b.1);
        caches.push_type(self.type_a.0, self.type_a.1);
        caches.push_type(self.type_b.0, self.type_b.1);
        caches.push_def_eq(self.unequal_a.0, self.unequal_a.1, false);
        caches.push_def_eq(self.unequal_b.0, self.unequal_b.1, false);
        if let Some(sp) = self.active_spec(env) {
            caches.push_def_eq(sp.wrap_a, sp.wrap_b, true);
            caches.push_def_eq(sp.ign_a, sp.ign_b, true);
        }
        caches
    }
}

#[derive(Clone, Default)]
struct SessionCaches {
    whnf: Vec<(ExprId, ExprId)>,
    types: Vec<(ExprId, ExprId)>,
    def_eq: Vec<(ExprId, ExprId, bool)>,
}

const fn is_even_expr_key(expr: ExprId) -> bool {
    expr.0 & 1 == 0
}

fn is_even_pair_key(lhs: ExprId, rhs: ExprId) -> bool {
    lhs.0.max(rhs.0) & 1 == 0
}

fn split_by_predicate<T: Copy>(entries: &[T], mut keep: impl FnMut(T) -> bool) -> (Vec<T>, Vec<T>) {
    let mut kept = Vec::new();
    let mut dropped = Vec::new();
    for &item in entries {
        if keep(item) {
            kept.push(item);
        } else {
            dropped.push(item);
        }
    }
    (kept, dropped)
}

impl SessionCaches {
    const fn is_empty(&self) -> bool {
        self.whnf.is_empty() && self.types.is_empty() && self.def_eq.is_empty()
    }

    fn split_eviction(&self, policy: EvictPolicy) -> (Self, Self) {
        match policy {
            EvictPolicy::All => (Self::default(), self.clone()),
            EvictPolicy::WhnfOnly => (
                Self {
                    whnf: Vec::new(),
                    types: self.types.clone(),
                    def_eq: self.def_eq.clone(),
                },
                Self {
                    whnf: self.whnf.clone(),
                    types: Vec::new(),
                    def_eq: Vec::new(),
                },
            ),
            EvictPolicy::TypeOnly => (
                Self {
                    whnf: self.whnf.clone(),
                    types: Vec::new(),
                    def_eq: self.def_eq.clone(),
                },
                Self {
                    whnf: Vec::new(),
                    types: self.types.clone(),
                    def_eq: Vec::new(),
                },
            ),
            EvictPolicy::SpecOnly => (
                Self {
                    whnf: self.whnf.clone(),
                    types: self.types.clone(),
                    def_eq: Vec::new(),
                },
                Self {
                    whnf: Vec::new(),
                    types: Vec::new(),
                    def_eq: self.def_eq.clone(),
                },
            ),
            EvictPolicy::KeepEveryOther => {
                let (w_keep, w_drop) =
                    split_by_predicate(&self.whnf, |(expr, _)| is_even_expr_key(expr));
                let (t_keep, t_drop) =
                    split_by_predicate(&self.types, |(expr, _)| is_even_expr_key(expr));
                let (d_keep, d_drop) =
                    split_by_predicate(&self.def_eq, |(lhs, rhs, _)| is_even_pair_key(lhs, rhs));
                (
                    Self {
                        whnf: w_keep,
                        types: t_keep,
                        def_eq: d_keep,
                    },
                    Self {
                        whnf: w_drop,
                        types: t_drop,
                        def_eq: d_drop,
                    },
                )
            }
        }
    }

    fn push_whnf(&mut self, expr: ExprId, reduced: ExprId) {
        if !self.whnf.contains(&(expr, reduced)) {
            self.whnf.push((expr, reduced));
        }
    }

    fn push_type(&mut self, expr: ExprId, ty: ExprId) {
        if !self.types.contains(&(expr, ty)) {
            self.types.push((expr, ty));
        }
    }

    fn push_def_eq(&mut self, lhs: ExprId, rhs: ExprId, expected: bool) {
        if !self.def_eq.contains(&(lhs, rhs, expected)) {
            self.def_eq.push((lhs, rhs, expected));
        }
    }
}

fn env_with_budget(source: &Environment, max_steps: u64) -> Result<Environment> {
    let mut env = Environment::with_limits(
        AxiomPolicy::standard(),
        Limits {
            max_steps,
            ..Limits::DEFAULT
        },
    );
    for (_, decl) in source.iter() {
        env.insert(decl.clone())?;
    }
    Ok(env)
}

fn populate_cache_entries(
    tc: &mut TypeChecker<'_>,
    entries: &SessionCaches,
) -> std::result::Result<(), KernelError> {
    for &(expr, expected) in &entries.whnf {
        assert_eq!(tc.whnf(expr)?, expected);
    }
    for &(expr, expected) in &entries.types {
        assert_eq!(tc.infer_type(expr)?, expected);
    }
    for &(lhs, rhs, expected) in &entries.def_eq {
        assert_eq!(tc.is_def_eq(lhs, rhs)?, expected);
    }
    Ok(())
}

fn assert_all_cached_zero_step(tc: &mut TypeChecker<'_>, entries: &SessionCaches) -> Result<()> {
    for &(expr, expected) in &entries.whnf {
        assert_eq!(tc.whnf(expr)?, expected);
    }
    for &(expr, expected) in &entries.types {
        assert_eq!(tc.infer_type(expr)?, expected);
    }
    for &(lhs, rhs, expected) in &entries.def_eq {
        assert_eq!(tc.is_def_eq(lhs, rhs)?, expected);
        assert_eq!(tc.is_def_eq(rhs, lhs)?, expected);
    }
    Ok(())
}

fn assert_all_evicted_miss(tc: &mut TypeChecker<'_>, evicted: &SessionCaches) {
    for &(expr, _) in &evicted.whnf {
        assert_eq!(tc.whnf(expr), Err(KernelError::StepLimitExceeded));
    }
    for &(expr, _) in &evicted.types {
        assert_eq!(tc.infer_type(expr), Err(KernelError::StepLimitExceeded));
    }
    for &(lhs, rhs, _) in &evicted.def_eq {
        assert_eq!(tc.is_def_eq(lhs, rhs), Err(KernelError::StepLimitExceeded));
    }
}

fn exact_steps_for_checker<F>(st: &mut State, cap: u64, mut run: F) -> Result<u64>
where
    F: FnMut(&mut TypeChecker<'_>) -> std::result::Result<(), KernelError>,
{
    let mut lo = 1_u64;
    let mut hi = cap;
    let mut found = None;
    while lo <= hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let tight_env = env_with_budget(&st.env, mid)?;
        let mut tc = TypeChecker::new(&tight_env, &mut st.names, &mut st.levels, &mut st.exprs);
        match run(&mut tc) {
            Ok(()) => {
                found = Some(mid);
                hi = mid.saturating_sub(1);
            }
            Err(KernelError::StepLimitExceeded) => {
                lo = mid.saturating_add(1);
            }
            Err(other) => return Err(other.into()),
        }
    }
    let exact = found.ok_or("failed to find exact step boundary")?;
    let below_env = env_with_budget(&st.env, exact.saturating_sub(1))?;
    let mut below_tc = TypeChecker::new(&below_env, &mut st.names, &mut st.levels, &mut st.exprs);
    assert_eq!(run(&mut below_tc), Err(KernelError::StepLimitExceeded));
    Ok(exact)
}

fn verify_selective_eviction_live(
    fresh: &mut State,
    fresh_probes: &ProbeKit,
    policy: EvictPolicy,
) -> Result<()> {
    let before = fresh_probes.full_caches(&fresh.env);
    let (retained, evicted) = before.split_eviction(policy);
    assert!(
        !evicted.is_empty(),
        "policy {policy:?} must evict at least one warmed entry"
    );
    if policy != EvictPolicy::All {
        assert!(
            !retained.is_empty(),
            "selective policy {policy:?} must retain at least one warmed entry"
        );
    }
    let exact_k = exact_steps_for_checker(fresh, 1024, |tc| populate_cache_entries(tc, &before))?;
    let tight_env = env_with_budget(&fresh.env, exact_k)?;
    let mut tc = TypeChecker::new(
        &tight_env,
        &mut fresh.names,
        &mut fresh.levels,
        &mut fresh.exprs,
    );
    populate_cache_entries(&mut tc, &before)?;
    assert_all_cached_zero_step(&mut tc, &before)?;
    tc.evict_caches(policy.to_kernel_policy());
    assert_all_cached_zero_step(&mut tc, &retained)?;
    assert_all_evicted_miss(&mut tc, &evicted);
    assert_all_cached_zero_step(&mut tc, &retained)?;
    if !retained.is_empty() {
        let _ = tc.lctx_mut();
        assert_all_evicted_miss(&mut tc, &retained);
    }
    drop(tc);

    let mut equiv_tc = TypeChecker::new(
        &fresh.env,
        &mut fresh.names,
        &mut fresh.levels,
        &mut fresh.exprs,
    );
    populate_cache_entries(&mut equiv_tc, &before)?;
    equiv_tc.evict_caches(policy.to_kernel_policy());
    populate_cache_entries(&mut equiv_tc, &before)?;
    assert_all_cached_zero_step(&mut equiv_tc, &before)?;
    assert!(equiv_tc.infer_type(fresh_probes.erased_a.0).is_err());
    assert!(equiv_tc.infer_type(fresh_probes.erased_b.0).is_err());
    Ok(())
}

fn verify_single_cache_retention_and_clear<F, G>(
    st: &mut State,
    mut warm: F,
    mut verify_extra: G,
) -> Result<()>
where
    F: FnMut(&mut TypeChecker<'_>) -> std::result::Result<(), KernelError>,
    G: FnMut(&mut TypeChecker<'_>) -> Result<()>,
{
    let exact_k = exact_steps_for_checker(st, 256, &mut warm)?;
    let tight_env = env_with_budget(&st.env, exact_k)?;
    let mut tc = TypeChecker::new(&tight_env, &mut st.names, &mut st.levels, &mut st.exprs);
    warm(&mut tc)?;
    warm(&mut tc)?;
    verify_extra(&mut tc)?;
    let _ = tc.lctx_mut();
    assert_eq!(warm(&mut tc), Err(KernelError::StepLimitExceeded));
    Ok(())
}

#[derive(Clone, Copy)]
struct SevenCacheProbes {
    erased_bad: ExprId,
    erased_alt: ExprId,
    erased_third: ExprId,
    prop: ExprId,
    type0: ExprId,
    type1: ExprId,
    inferred_sort: ExprId,
    eq_pair: (ExprId, ExprId),
    spec_pair: (ExprId, ExprId),
    neq_pair: (ExprId, ExprId),
}

fn warm_all_seven_caches(
    tc: &mut TypeChecker<'_>,
    p: SevenCacheProbes,
) -> std::result::Result<(), KernelError> {
    assert_eq!(tc.whnf(p.erased_bad)?, p.prop);
    assert_eq!(tc.whnf_core(p.erased_alt, false)?, p.type0);
    assert_eq!(tc.whnf_core(p.erased_third, true)?, p.type1);
    assert_eq!(tc.infer_type(p.prop)?, p.type0);
    assert!(!tc.is_prop(p.inferred_sort)?);
    assert!(tc.is_def_eq(p.eq_pair.0, p.eq_pair.1)?);
    assert!(!tc.is_def_eq(p.neq_pair.0, p.neq_pair.1)?);
    Ok(())
}

fn assert_seven_caches_after_evict(
    tc: &mut TypeChecker<'_>,
    p: SevenCacheProbes,
    policy: CacheEvictionPolicy,
) -> Result<()> {
    let whnf_kept = match policy {
        CacheEvictionPolicy::TypeOnly | CacheEvictionPolicy::DefEqOnly => (true, true, true),
        CacheEvictionPolicy::WhnfOnly | CacheEvictionPolicy::All => (false, false, false),
        CacheEvictionPolicy::RetainEvenKeys => (
            is_even_expr_key(p.erased_bad),
            is_even_expr_key(p.erased_alt),
            is_even_expr_key(p.erased_third),
        ),
    };
    let type_kept = match policy {
        CacheEvictionPolicy::WhnfOnly | CacheEvictionPolicy::DefEqOnly => (true, true),
        CacheEvictionPolicy::TypeOnly | CacheEvictionPolicy::All => (false, false),
        CacheEvictionPolicy::RetainEvenKeys => {
            (is_even_expr_key(p.prop), is_even_expr_key(p.inferred_sort))
        }
    };
    let defeq_kept = match policy {
        CacheEvictionPolicy::WhnfOnly | CacheEvictionPolicy::TypeOnly => (true, true),
        CacheEvictionPolicy::DefEqOnly | CacheEvictionPolicy::All => (false, false),
        CacheEvictionPolicy::RetainEvenKeys => (
            is_even_pair_key(p.eq_pair.0, p.eq_pair.1),
            is_even_pair_key(p.neq_pair.0, p.neq_pair.1),
        ),
    };
    if whnf_kept.0 {
        assert_eq!(tc.whnf(p.erased_bad)?, p.prop);
    } else {
        assert_eq!(tc.whnf(p.erased_bad), Err(KernelError::StepLimitExceeded));
    }
    if whnf_kept.1 {
        assert_eq!(tc.whnf_core(p.erased_alt, false)?, p.type0);
    } else {
        assert_eq!(
            tc.whnf_core(p.erased_alt, false),
            Err(KernelError::StepLimitExceeded)
        );
    }
    if whnf_kept.2 {
        assert_eq!(tc.whnf_core(p.erased_third, true)?, p.type1);
    } else {
        assert_eq!(
            tc.whnf_core(p.erased_third, true),
            Err(KernelError::StepLimitExceeded)
        );
    }
    if type_kept.0 {
        assert_eq!(tc.infer_type(p.prop)?, p.type0);
    } else {
        assert_eq!(tc.infer_type(p.prop), Err(KernelError::StepLimitExceeded));
    }
    if type_kept.1 {
        assert!(!tc.is_prop(p.inferred_sort)?);
    } else {
        assert_eq!(
            tc.is_prop(p.inferred_sort),
            Err(KernelError::StepLimitExceeded)
        );
    }
    if defeq_kept.0 {
        assert!(tc.is_def_eq(p.eq_pair.0, p.eq_pair.1)?);
        assert!(tc.is_def_eq(p.eq_pair.1, p.eq_pair.0)?);
    } else {
        assert_eq!(
            tc.is_def_eq(p.eq_pair.0, p.eq_pair.1),
            Err(KernelError::StepLimitExceeded)
        );
    }
    if defeq_kept.1 {
        assert!(!tc.is_def_eq(p.neq_pair.0, p.neq_pair.1)?);
        assert!(!tc.is_def_eq(p.neq_pair.1, p.neq_pair.0)?);
    } else {
        assert_eq!(
            tc.is_def_eq(p.neq_pair.0, p.neq_pair.1),
            Err(KernelError::StepLimitExceeded)
        );
    }
    Ok(())
}

fn verify_seven_caches_selective_policies(st: &mut State, p: SevenCacheProbes) -> Result<()> {
    let exact_k = exact_steps_for_checker(st, 512, |tc| warm_all_seven_caches(tc, p))?;
    for policy in [
        CacheEvictionPolicy::WhnfOnly,
        CacheEvictionPolicy::TypeOnly,
        CacheEvictionPolicy::DefEqOnly,
        CacheEvictionPolicy::RetainEvenKeys,
        CacheEvictionPolicy::All,
    ] {
        let tight_env = env_with_budget(&st.env, exact_k)?;
        let mut tc = TypeChecker::new(&tight_env, &mut st.names, &mut st.levels, &mut st.exprs);
        warm_all_seven_caches(&mut tc, p)?;
        warm_all_seven_caches(&mut tc, p)?;
        tc.evict_caches(policy);
        assert_seven_caches_after_evict(&mut tc, p, policy)?;
        let _ = tc.lctx_mut();
        assert_seven_caches_after_evict(&mut tc, p, CacheEvictionPolicy::All)?;
    }
    Ok(())
}

fn verify_all_seven_caches_live(st: &mut State, p: SevenCacheProbes) -> Result<()> {
    verify_seven_caches_selective_policies(st, p)?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert_eq!(tc.whnf(p.erased_bad)?, p.prop);
            Ok(())
        },
        |tc| {
            assert_eq!(tc.whnf(p.erased_alt), Err(KernelError::StepLimitExceeded));
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert_eq!(tc.whnf_core(p.erased_bad, true)?, p.prop);
            Ok(())
        },
        |tc| {
            assert_eq!(
                tc.whnf_core(p.erased_bad, false),
                Err(KernelError::StepLimitExceeded)
            );
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert_eq!(tc.whnf_core(p.erased_bad, false)?, p.prop);
            Ok(())
        },
        |tc| {
            assert_eq!(tc.whnf_core(p.erased_bad, true)?, p.prop);
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert!(!tc.is_prop(p.prop)?);
            Ok(())
        },
        |tc| {
            assert_eq!(tc.infer_type(p.prop), Err(KernelError::StepLimitExceeded));
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert_eq!(tc.infer_type(p.prop)?, p.type0);
            Ok(())
        },
        |tc| {
            assert!(!tc.is_prop(p.prop)?);
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert!(tc.is_def_eq(p.eq_pair.0, p.eq_pair.1)?);
            Ok(())
        },
        |tc| {
            assert!(tc.is_def_eq(p.eq_pair.1, p.eq_pair.0)?);
            assert_eq!(
                tc.is_def_eq(p.spec_pair.0, p.spec_pair.1),
                Err(KernelError::StepLimitExceeded)
            );
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert!(!tc.is_def_eq(p.neq_pair.0, p.neq_pair.1)?);
            Ok(())
        },
        |tc| {
            assert!(!tc.is_def_eq(p.neq_pair.1, p.neq_pair.0)?);
            Ok(())
        },
    )?;
    Ok(())
}

fn build_fresh_state(accepted: &[&DeclRecipe], limits: Limits) -> Result<State> {
    let mut fresh = State::with_limits(limits);
    for prev in accepted {
        let prev_decl = build_decl(&mut fresh, prev)?;
        fresh.check_insert(prev_decl)?;
    }
    Ok(fresh)
}

fn probe_persistent_caches(
    tc: &mut TypeChecker<'_>,
    env_ref: &Environment,
    probes: &ProbeKit,
    caches: &mut SessionCaches,
) -> Result<()> {
    let full = probes.full_caches(env_ref);
    populate_cache_entries(tc, &full)?;
    assert!(tc.infer_type(probes.erased_a.0).is_err());
    assert!(tc.infer_type(probes.erased_b.0).is_err());
    for &(expr, reduced) in &full.whnf {
        caches.push_whnf(expr, reduced);
    }
    for &(expr, ty) in &full.types {
        caches.push_type(expr, ty);
    }
    for &(lhs, rhs, expected) in &full.def_eq {
        assert_eq!(tc.is_def_eq(rhs, lhs)?, expected);
        caches.push_def_eq(lhs, rhs, expected);
    }
    Ok(())
}

fn probe_lctx_cache_invalidation(tc: &mut TypeChecker<'_>, probes: &ProbeKit) -> Result<()> {
    *tc.lctx_mut() = LocalContext::new();
    let fv0 = tc
        .lctx_mut()
        .push_ldecl(NameId(0), probes.type0, probes.prop, false)
        .ok_or(KernelError::ArenaExhausted)?;
    let fv1 = tc
        .lctx_mut()
        .push_cdecl(NameId(0), probes.prop, BinderInfo::Default)
        .ok_or(KernelError::ArenaExhausted)?;
    assert_eq!(fv0, FVarId(0));
    assert_eq!(fv1, FVarId(1));

    assert_eq!(tc.whnf(probes.fvar0)?, probes.prop);
    assert_eq!(tc.whnf_core(probes.fvar0, true)?, probes.prop);
    assert_eq!(tc.whnf_core(probes.fvar0, false)?, probes.prop);
    assert_eq!(tc.infer_type(probes.fvar0)?, probes.type0);
    assert!(tc.is_prop(probes.fvar1)?);
    assert!(tc.is_def_eq(probes.fvar0, probes.prop)?);
    assert!(!tc.is_def_eq(probes.fvar0, probes.type0)?);

    *tc.lctx_mut() = LocalContext::new();
    let fv0_new = tc
        .lctx_mut()
        .push_ldecl(NameId(0), probes.type1, probes.type0, false)
        .ok_or(KernelError::ArenaExhausted)?;
    let fv1_new = tc
        .lctx_mut()
        .push_cdecl(NameId(0), probes.type0, BinderInfo::Default)
        .ok_or(KernelError::ArenaExhausted)?;
    assert_eq!(fv0_new, FVarId(0));
    assert_eq!(fv1_new, FVarId(1));

    assert_eq!(tc.whnf(probes.fvar0)?, probes.type0);
    assert_eq!(tc.whnf_core(probes.fvar0, true)?, probes.type0);
    assert_eq!(tc.whnf_core(probes.fvar0, false)?, probes.type0);
    assert_eq!(tc.infer_type(probes.fvar0)?, probes.type1);
    assert!(!tc.is_prop(probes.fvar1)?);
    assert!(!tc.is_def_eq(probes.fvar0, probes.prop)?);
    assert!(tc.is_def_eq(probes.fvar0, probes.type0)?);

    tc.lctx_mut().truncate(0);
    assert_eq!(
        tc.infer_type(probes.fvar0),
        Err(KernelError::UnknownFVar { fvar: FVarId(0) })
    );
    Ok(())
}

fn env_decl_names(env: &Environment) -> BTreeSet<String> {
    env.iter().map(|(name, _)| String::from(name)).collect()
}

fn verify_retained_caches_against_fresh(
    tc: &mut TypeChecker<'_>,
    env_ref: &Environment,
    probes: &ProbeKit,
    caches: &SessionCaches,
    fresh: &mut State,
    fresh_probes: &ProbeKit,
) -> Result<()> {
    assert_all_cached_zero_step(tc, caches)?;
    assert_eq!(
        env_decl_names(env_ref),
        fresh.decl_names(),
        "eviction environment names diverged from fresh"
    );
    assert_eq!(
        env_ref.counts(),
        fresh.env.counts(),
        "eviction environment counts diverged from fresh"
    );
    let mut fresh_tc = TypeChecker::new(
        &fresh.env,
        &mut fresh.names,
        &mut fresh.levels,
        &mut fresh.exprs,
    );
    assert_eq!(tc.whnf(probes.erased_a.0)?, probes.erased_a.1);
    assert_eq!(
        fresh_tc.whnf(fresh_probes.erased_a.0)?,
        fresh_probes.erased_a.1
    );
    assert_eq!(tc.whnf(probes.erased_b.0)?, probes.erased_b.1);
    assert_eq!(
        fresh_tc.whnf(fresh_probes.erased_b.0)?,
        fresh_probes.erased_b.1
    );
    assert_eq!(
        tc.infer_type(probes.erased_a.0).is_ok(),
        fresh_tc.infer_type(fresh_probes.erased_a.0).is_ok()
    );
    assert_eq!(tc.infer_type(probes.type_a.0)?, probes.type_a.1);
    assert_eq!(
        fresh_tc.infer_type(fresh_probes.type_a.0)?,
        fresh_probes.type_a.1
    );
    if let (Some(sp), Some(fsp)) = (
        probes.active_spec(env_ref),
        fresh_probes.active_spec(&fresh.env),
    ) {
        assert_eq!(
            tc.is_def_eq(sp.wrap_a, sp.wrap_b)?,
            fresh_tc.is_def_eq(fsp.wrap_a, fsp.wrap_b)?
        );
        assert_eq!(
            tc.is_def_eq(sp.ign_a, sp.ign_b)?,
            fresh_tc.is_def_eq(fsp.ign_a, fsp.ign_b)?
        );
    }
    Ok(())
}

struct StreamOutcome {
    verdicts: Vec<bool>,
    evictions_applied: Vec<EvictPolicy>,
}

fn assert_env_parity(persistent: &State, fresh: &State, label: &str) {
    assert_eq!(
        persistent.decl_names(),
        fresh.decl_names(),
        "{label}: environment names diverged"
    );
    assert_eq!(
        persistent.env.counts(),
        fresh.env.counts(),
        "{label}: environment counts diverged"
    );
}

fn commit_pending_insert<'a>(
    persistent: &mut State,
    step_idx: usize,
    recipe: &'a DeclRecipe,
    decl: Declaration,
    accepted_recipes: &mut Vec<&'a DeclRecipe>,
    limits: Limits,
) -> Result<bool> {
    let decl_name = String::from(decl.name());
    let before = persistent.snapshot();
    let persist_ok = !persistent.levels.exhausted() && persistent.env.insert(decl).is_ok();
    if !persist_ok {
        persistent.assert_unchanged(&before, &decl_name);
    }
    let mut fresh = build_fresh_state(accepted_recipes, limits)?;
    let fresh_decl = build_decl(&mut fresh, recipe)?;
    let fresh_res = fresh.check_insert(fresh_decl);
    let fresh_ok = fresh_res.is_ok();
    assert_eq!(
        persist_ok, fresh_ok,
        "step {step_idx} ({decl_name}): persistent={persist_ok}, fresh={fresh_res:?}"
    );
    assert_env_parity(persistent, &fresh, &format!("step {step_idx}"));
    if persist_ok {
        accepted_recipes.push(recipe);
    }
    Ok(persist_ok)
}

fn prebuild_decls(st: &mut State, events: &[StreamEvent]) -> Result<Vec<Option<Declaration>>> {
    let mut built = Vec::with_capacity(events.len());
    for ev in events {
        match ev {
            StreamEvent::CheckDecl(recipe) => built.push(Some(build_decl(st, recipe)?)),
            StreamEvent::Evict(_) => built.push(None),
        }
    }
    Ok(built)
}

fn assert_rejected_against_fresh(
    env_ref: &Environment,
    accepted_recipes: &[&DeclRecipe],
    recipe: &DeclRecipe,
    limits: Limits,
    cursor: usize,
    decl_name: &str,
    persist_err: &KernelError,
) -> Result<()> {
    let mut fresh = build_fresh_state(accepted_recipes, limits)?;
    let fresh_decl = build_decl(&mut fresh, recipe)?;
    let fresh_res = fresh.check_insert(fresh_decl);
    assert!(
        fresh_res.is_err(),
        "step {cursor} ({decl_name}): persistent={persist_err:?}, fresh={fresh_res:?}"
    );
    assert_eq!(env_ref.counts(), fresh.env.counts());
    Ok(())
}

enum EpochStop<'a> {
    Done,
    Insert(usize, &'a DeclRecipe, Declaration),
    ResetBudget,
}

struct SessionRun<'a> {
    events: &'a [StreamEvent],
    limits: Limits,
    probes: ProbeKit,
    built_decls: Vec<Option<Declaration>>,
    verdicts: Vec<bool>,
    evictions_applied: Vec<EvictPolicy>,
    accepted_recipes: Vec<&'a DeclRecipe>,
    caches: SessionCaches,
    cursor: usize,
}

impl<'a> SessionRun<'a> {
    fn handle_evict(
        &mut self,
        tc: &mut TypeChecker<'_>,
        env_ref: &Environment,
        policy: EvictPolicy,
        epoch_warmed: &mut bool,
    ) -> Result<()> {
        if self.limits == Limits::DEFAULT && !*epoch_warmed {
            probe_persistent_caches(tc, env_ref, &self.probes, &mut self.caches)?;
            *epoch_warmed = true;
        }
        self.evictions_applied.push(policy);
        self.cursor = self.cursor.saturating_add(1);
        if self.limits == Limits::DEFAULT {
            let mut fresh = build_fresh_state(&self.accepted_recipes, self.limits)?;
            let fresh_probes = ProbeKit::build(&mut fresh, self.events)?;
            verify_retained_caches_against_fresh(
                tc,
                env_ref,
                &self.probes,
                &self.caches,
                &mut fresh,
                &fresh_probes,
            )?;
            verify_selective_eviction_live(&mut fresh, &fresh_probes, policy)?;
        }
        tc.evict_caches(policy.to_kernel_policy());
        let (retained, _) = self.caches.split_eviction(policy);
        self.caches = retained;
        if self.limits == Limits::DEFAULT {
            assert_all_cached_zero_step(tc, &self.caches)?;
            *epoch_warmed = !self.caches.is_empty();
        }
        Ok(())
    }

    fn run_epoch(&mut self, persistent: &mut State) -> Result<EpochStop<'a>> {
        let env_ref = &persistent.env;
        let mut tc = TypeChecker::new(
            env_ref,
            &mut persistent.names,
            &mut persistent.levels,
            &mut persistent.exprs,
        );
        self.caches = SessionCaches::default();
        let mut epoch_warmed = false;
        while let Some(ev) = self.events.get(self.cursor) {
            match ev {
                StreamEvent::CheckDecl(recipe) => {
                    let decl = self
                        .built_decls
                        .get_mut(self.cursor)
                        .and_then(Option::take)
                        .ok_or("missing prebuilt declaration")?;
                    let decl_name = String::from(decl.name());
                    let before = format!("{env_ref:?}");
                    let verdict = tc.check_decl(&decl);
                    assert_eq!(format!("{env_ref:?}"), before, "checking {decl_name}");
                    match verdict {
                        Ok(()) => {
                            if self.limits == Limits::DEFAULT {
                                probe_persistent_caches(
                                    &mut tc,
                                    env_ref,
                                    &self.probes,
                                    &mut self.caches,
                                )?;
                                assert_all_cached_zero_step(&mut tc, &self.caches)?;
                                probe_lctx_cache_invalidation(&mut tc, &self.probes)?;
                            }
                            let step_idx = self.cursor;
                            self.cursor = self.cursor.saturating_add(1);
                            return Ok(EpochStop::Insert(step_idx, recipe, decl));
                        }
                        Err(err) => {
                            assert_rejected_against_fresh(
                                env_ref,
                                &self.accepted_recipes,
                                recipe,
                                self.limits,
                                self.cursor,
                                &decl_name,
                                &err,
                            )?;
                            let step_exhausted = matches!(err, KernelError::StepLimitExceeded);
                            if self.limits == Limits::DEFAULT && !step_exhausted {
                                probe_persistent_caches(
                                    &mut tc,
                                    env_ref,
                                    &self.probes,
                                    &mut self.caches,
                                )?;
                                epoch_warmed = true;
                            }
                            self.verdicts.push(false);
                            self.cursor = self.cursor.saturating_add(1);
                            if step_exhausted {
                                return Ok(EpochStop::ResetBudget);
                            }
                        }
                    }
                }
                StreamEvent::Evict(policy) => {
                    self.handle_evict(&mut tc, env_ref, *policy, &mut epoch_warmed)?;
                }
            }
        }
        Ok(EpochStop::Done)
    }
}

fn run_stream_differential(events: &[StreamEvent], limits: Limits) -> Result<StreamOutcome> {
    let mut persistent = State::with_limits(limits);
    let probes = ProbeKit::build(&mut persistent, events)?;
    let built_decls = prebuild_decls(&mut persistent, events)?;
    let mut run = SessionRun {
        events,
        limits,
        probes,
        built_decls,
        verdicts: Vec::new(),
        evictions_applied: Vec::new(),
        accepted_recipes: Vec::new(),
        caches: SessionCaches::default(),
        cursor: 0,
    };

    loop {
        let before = persistent.snapshot();
        let stop = run.run_epoch(&mut persistent)?;
        persistent.assert_unchanged(&before, &format!("epoch before step {}", run.cursor));
        match stop {
            EpochStop::Done => break,
            EpochStop::ResetBudget => {}
            EpochStop::Insert(step_idx, recipe, decl) => {
                let ok = commit_pending_insert(
                    &mut persistent,
                    step_idx,
                    recipe,
                    decl,
                    &mut run.accepted_recipes,
                    limits,
                )?;
                run.verdicts.push(ok);
            }
        }
    }

    Ok(StreamOutcome {
        verdicts: run.verdicts,
        evictions_applied: run.evictions_applied,
    })
}

fn replay_rollback_stream(payload: &str, expected_equiv: bool) -> Result<Vec<EvictPolicy>> {
    assert!(expected_equiv, "Lean oracle reported non-equivalence");
    let mut parts = payload.split_ascii_whitespace();
    let idx: u32 = parts.next().ok_or("missing idx")?.parse()?;
    let u: u32 = parts.next().ok_or("missing u")?.parse()?;
    let v: u32 = parts.next().ok_or("missing v")?.parse()?;
    let evict_tag = parts.next().ok_or("missing evict_tag")?;
    let expected_bits = parts.next().ok_or("missing expected_bits")?;
    let evict_policy = parse_evict_policy(evict_tag)?;

    let u_name = format!("u{u}");
    let v_name = format!("u{v}");
    let d0 = format!("S{idx}_0");
    let d1 = format!("S{idx}_1");
    let d2 = format!("S{idx}_2");
    let d3 = format!("S{idx}_3");
    let d4 = format!("S{idx}_4");
    let d5 = format!("S{idx}_5");
    let missing = format!("Missing_{idx}");

    let events = vec![
        StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
            name: d0.clone(),
            param: u_name.clone(),
            height: 1,
        }),
        StreamEvent::CheckDecl(DeclRecipe::BadSortSelfType {
            name: d1.clone(),
            param: u_name.clone(),
        }),
        StreamEvent::CheckDecl(DeclRecipe::UnknownConstRef { name: d2, missing }),
        StreamEvent::Evict(evict_policy),
        StreamEvent::CheckDecl(DeclRecipe::UnivParamMismatch {
            name: d3,
            declared: v_name,
            used: u_name.clone(),
        }),
        StreamEvent::CheckDecl(DeclRecipe::ValidConstRef {
            name: d1.clone(),
            param: u_name.clone(),
            target: d0.clone(),
            height: 2,
        }),
        StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
            name: d0,
            param: u_name.clone(),
            height: 1,
        }),
        StreamEvent::Evict(EvictPolicy::All),
        StreamEvent::CheckDecl(DeclRecipe::BadNonPropTheorem { name: d4 }),
        StreamEvent::CheckDecl(DeclRecipe::ValidConstRef {
            name: d5,
            param: u_name,
            target: d1,
            height: 3,
        }),
    ];

    let outcome = run_stream_differential(&events, Limits::DEFAULT)?;
    assert_eq!(
        outcome.evictions_applied,
        vec![evict_policy, EvictPolicy::All],
        "rollback_stream {payload}: eviction events did not execute"
    );
    let actual_bits: String = outcome
        .verdicts
        .iter()
        .map(|&ok| if ok { '1' } else { '0' })
        .collect();
    assert_eq!(actual_bits, expected_bits, "rollback_stream {payload}");
    Ok(outcome.evictions_applied)
}

#[test]
fn lean_session_oracle_conformance() -> Result<()> {
    if let Some(live) = live_oracle(ORACLE_SEED)? {
        assert_eq!(
            live, GOLDEN_VECTORS,
            "session-boundary.ndjson drifted from live Lean session oracle"
        );
    }

    let mut counts = (0_usize, 0_usize, 0_usize, 0_usize);
    let mut seen_policies = BTreeSet::new();
    let mut total_evictions = 0_usize;
    for line in GOLDEN_VECTORS.lines() {
        if line.is_empty() {
            continue;
        }
        let row = parse_row(line)?;
        match row.domain {
            "typing_isolation" => {
                replay_typing_isolation(row.payload, row.verdict)?;
                counts.0 = counts.0.saturating_add(1);
            }
            "scope_guard" => {
                replay_scope_guard(row.payload, row.verdict)?;
                counts.1 = counts.1.saturating_add(1);
            }
            "spec_isolation" => {
                replay_spec_isolation(row.payload, row.verdict)?;
                counts.2 = counts.2.saturating_add(1);
            }
            "rollback_stream" => {
                let applied = replay_rollback_stream(row.payload, row.verdict)?;
                total_evictions = total_evictions.saturating_add(applied.len());
                for policy in applied {
                    seen_policies.insert(policy);
                }
                counts.3 = counts.3.saturating_add(1);
            }
            other => return Err(format!("unexpected domain: {other}").into()),
        }
    }
    assert_eq!(counts, (24, 32, 24, 8));
    assert_eq!(total_evictions, 16);
    assert_eq!(seen_policies.len(), 5);
    Ok(())
}

struct Rng(u64);

impl Rng {
    const fn next_u32(&mut self) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        u32::from_le_bytes([
            self.0.to_le_bytes()[4],
            self.0.to_le_bytes()[5],
            self.0.to_le_bytes()[6],
            self.0.to_le_bytes()[7],
        ])
    }
}

fn next_recipe(
    rng: &mut Rng,
    seed: u32,
    step: u32,
    u: &str,
    v: &str,
    ignore_name: &str,
    accepted_targets: &mut Vec<String>,
) -> DeclRecipe {
    let name = format!("D_{seed}_{step}");
    match rng.next_u32() & 15 {
        0..=2 => {
            let target_idx = usize::try_from(rng.next_u32() & 1).unwrap_or(0);
            let target = accepted_targets
                .get(target_idx)
                .cloned()
                .unwrap_or_else(|| format!("Base_{seed}"));
            let next = DeclRecipe::ValidConstRef {
                name: name.clone(),
                param: String::from(u),
                target,
                height: (rng.next_u32() & 7).saturating_add(2),
            };
            accepted_targets.push(name);
            next
        }
        3 => DeclRecipe::UnivParamMismatch {
            name,
            declared: String::from(v),
            used: String::from(u),
        },
        4 => DeclRecipe::UnknownConstRef {
            name,
            missing: format!("Ghost_{seed}_{step}"),
        },
        5 => DeclRecipe::BadSortSelfType {
            name,
            param: String::from(u),
        },
        6 => DeclRecipe::ValidPropTheorem { name },
        7 => DeclRecipe::BadNonPropTheorem { name },
        8 => DeclRecipe::ErasedIllTypedDef { name },
        9 => DeclRecipe::UnsafeDef { name },
        10 => DeclRecipe::DisallowedAxiom {
            name: format!("sorryAx_{seed}_{step}"),
        },
        11 => DeclRecipe::SpecDefEqProof {
            name,
            ignore_fn: String::from(ignore_name),
        },
        12 => {
            let dup_name = accepted_targets
                .first()
                .cloned()
                .unwrap_or_else(|| format!("Base_{seed}"));
            DeclRecipe::ValidSortDef {
                name: dup_name,
                param: String::from(u),
                height: 1,
            }
        }
        13 => DeclRecipe::DeepNestedLam {
            name,
            depth: (rng.next_u32() & 3).saturating_add(1),
        },
        14 => DeclRecipe::ValidSortDef {
            name,
            param: String::from(v),
            height: (rng.next_u32() & 5).saturating_add(1),
        },
        _ => DeclRecipe::UnivParamMismatch {
            name,
            declared: String::from(u),
            used: String::from(v),
        },
    }
}

const ALL_POLICIES: [EvictPolicy; 5] = [
    EvictPolicy::All,
    EvictPolicy::WhnfOnly,
    EvictPolicy::TypeOnly,
    EvictPolicy::SpecOnly,
    EvictPolicy::KeepEveryOther,
];

fn generate_seed_stream(seed: u32) -> Vec<StreamEvent> {
    let mut rng = Rng(u64::from(seed)
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add(175));
    let u_idx = (rng.next_u32() & 3).saturating_add(1);
    let v_idx = u_idx.saturating_add(1);
    let u = format!("u{u_idx}");
    let v = format!("u{v_idx}");
    let ignore_name = format!("Ign_{seed}");
    let wrap_name = format!("WrapIgn_{seed}");
    let base_name = format!("Base_{seed}");
    let reuse_name = format!("Reuse_{seed}");
    let ign_height = (rng.next_u32() & 3).saturating_add(1);

    let mut events = vec![
        StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
            name: base_name.clone(),
            param: u.clone(),
            height: 1,
        }),
        StreamEvent::CheckDecl(DeclRecipe::IgnoreConstDef {
            name: ignore_name.clone(),
            height: ign_height,
        }),
        StreamEvent::CheckDecl(DeclRecipe::WrapIgnoreDef {
            name: wrap_name,
            ignore_fn: ignore_name.clone(),
            height: ign_height.saturating_add(1),
        }),
        StreamEvent::CheckDecl(DeclRecipe::BadSortSelfType {
            name: reuse_name.clone(),
            param: u.clone(),
        }),
        StreamEvent::CheckDecl(DeclRecipe::ValidConstRef {
            name: reuse_name.clone(),
            param: u.clone(),
            target: base_name.clone(),
            height: 2,
        }),
    ];

    let mut accepted_targets = vec![base_name, reuse_name];
    for step in 0..18_u32 {
        let recipe = next_recipe(
            &mut rng,
            seed,
            step,
            &u,
            &v,
            &ignore_name,
            &mut accepted_targets,
        );
        events.push(StreamEvent::CheckDecl(recipe));
        if step & 3 == 3 {
            let pol_idx = usize::try_from(seed.saturating_add(step))
                .unwrap_or(0)
                .checked_rem(ALL_POLICIES.len())
                .unwrap_or(0);
            if let Some(&policy) = ALL_POLICIES.get(pol_idx) {
                events.push(StreamEvent::Evict(policy));
            }
        }
    }
    events
}

fn expected_recipe_accept(recipe: &DeclRecipe, accepted: &BTreeSet<String>) -> bool {
    match recipe {
        DeclRecipe::ValidSortDef { name, .. }
        | DeclRecipe::ValidPropTheorem { name }
        | DeclRecipe::IgnoreConstDef { name, .. }
        | DeclRecipe::DeepNestedLam { name, .. } => !accepted.contains(name),
        DeclRecipe::ValidConstRef { name, target, .. } => {
            !accepted.contains(name) && accepted.contains(target)
        }
        DeclRecipe::WrapIgnoreDef {
            name, ignore_fn, ..
        }
        | DeclRecipe::SpecDefEqProof { name, ignore_fn } => {
            !accepted.contains(name) && accepted.contains(ignore_fn)
        }
        DeclRecipe::BadSortSelfType { .. }
        | DeclRecipe::UnknownConstRef { .. }
        | DeclRecipe::UnivParamMismatch { .. }
        | DeclRecipe::BadNonPropTheorem { .. }
        | DeclRecipe::ErasedIllTypedDef { .. }
        | DeclRecipe::UnsafeDef { .. }
        | DeclRecipe::DisallowedAxiom { .. } => false,
    }
}

fn recipe_name(recipe: &DeclRecipe) -> &str {
    match recipe {
        DeclRecipe::ValidSortDef { name, .. }
        | DeclRecipe::BadSortSelfType { name, .. }
        | DeclRecipe::UnknownConstRef { name, .. }
        | DeclRecipe::UnivParamMismatch { name, .. }
        | DeclRecipe::ValidConstRef { name, .. }
        | DeclRecipe::BadNonPropTheorem { name }
        | DeclRecipe::ValidPropTheorem { name }
        | DeclRecipe::ErasedIllTypedDef { name }
        | DeclRecipe::UnsafeDef { name }
        | DeclRecipe::DisallowedAxiom { name }
        | DeclRecipe::IgnoreConstDef { name, .. }
        | DeclRecipe::WrapIgnoreDef { name, .. }
        | DeclRecipe::SpecDefEqProof { name, .. }
        | DeclRecipe::DeepNestedLam { name, .. } => name,
    }
}

#[test]
fn multi_seed_declaration_stream_differential() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    let seeds_usize = usize::try_from(seeds)?;
    let mut total_accepted = 0_usize;
    let mut total_rejected = 0_usize;
    let mut seen_policies = BTreeSet::new();
    for seed in 0..seeds {
        let events = generate_seed_stream(seed);
        let outcome = run_stream_differential(&events, Limits::DEFAULT)?;
        let decl_recipes: Vec<&DeclRecipe> = events
            .iter()
            .filter_map(|ev| match ev {
                StreamEvent::CheckDecl(r) => Some(r),
                StreamEvent::Evict(_) => None,
            })
            .collect();
        assert_eq!(outcome.verdicts.len(), decl_recipes.len());
        assert_eq!(outcome.evictions_applied.len(), 4);
        for policy in outcome.evictions_applied {
            seen_policies.insert(policy);
        }
        let mut accepted_names = BTreeSet::new();
        for (&recipe, &actual) in decl_recipes.iter().zip(&outcome.verdicts) {
            let expected = expected_recipe_accept(recipe, &accepted_names);
            assert_eq!(actual, expected, "seed {seed} recipe {recipe:?}");
            if actual {
                accepted_names.insert(String::from(recipe_name(recipe)));
            }
        }
        let accepted = outcome.verdicts.iter().filter(|&&ok| ok).count();
        let rejected = outcome.verdicts.len().saturating_sub(accepted);
        assert!(accepted >= 4, "seed {seed} accepted too few: {accepted}");
        assert!(rejected >= 1, "seed {seed} rejected none");
        total_accepted = total_accepted.saturating_add(accepted);
        total_rejected = total_rejected.saturating_add(rejected);
    }
    if seeds >= 2 {
        assert_eq!(seen_policies.len(), 5);
    } else {
        assert_eq!(seen_policies.len(), 4);
    }
    assert!(total_accepted >= seeds_usize.saturating_mul(4));
    assert!(total_rejected >= seeds_usize);
    if seeds >= SEED_COUNT {
        assert!(total_accepted >= 350 && total_rejected >= 300);
    }
    Ok(())
}

#[test]
fn multi_seed_step_and_depth_exhaustion_rollback() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    for seed in 0..seeds {
        let tight_depth = Limits {
            max_depth: 5,
            max_steps: 200,
            ..Limits::DEFAULT
        };
        let depth_events = vec![
            StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
                name: format!("OkA_{seed}"),
                param: String::from("u"),
                height: 1,
            }),
            StreamEvent::CheckDecl(DeclRecipe::DeepNestedLam {
                name: format!("TooDeep_{seed}"),
                depth: 12,
            }),
            StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
                name: format!("TooDeep_{seed}"),
                param: String::from("u"),
                height: 1,
            }),
            StreamEvent::CheckDecl(DeclRecipe::ValidConstRef {
                name: format!("OkB_{seed}"),
                param: String::from("u"),
                target: format!("TooDeep_{seed}"),
                height: 2,
            }),
        ];
        let depth_outcome = run_stream_differential(&depth_events, tight_depth)?;
        assert_eq!(depth_outcome.verdicts, vec![true, false, true, true]);

        let tight_steps = Limits {
            max_depth: 64,
            max_steps: 10,
            ..Limits::DEFAULT
        };
        let step_events = vec![
            StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
                name: format!("StepOk_{seed}"),
                param: String::from("u"),
                height: 1,
            }),
            StreamEvent::CheckDecl(DeclRecipe::DeepNestedLam {
                name: format!("TooManySteps_{seed}"),
                depth: 20,
            }),
            StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
                name: format!("TooManySteps_{seed}"),
                param: String::from("u"),
                height: 1,
            }),
        ];
        let step_outcome = run_stream_differential(&step_events, tight_steps)?;
        assert_eq!(step_outcome.verdicts, vec![true, false, true]);

        let mut probe = State::with_limits(tight_depth);
        let deep_decl = build_decl(
            &mut probe,
            &DeclRecipe::DeepNestedLam {
                name: format!("ProbeDeep_{seed}"),
                depth: 12,
            },
        )?;
        assert_eq!(
            probe.check_insert(deep_decl),
            Err(KernelError::DepthLimitExceeded)
        );
        assert!(probe.env.is_empty());

        let mut step_probe = State::with_limits(tight_steps);
        let steps_decl = build_decl(
            &mut step_probe,
            &DeclRecipe::DeepNestedLam {
                name: format!("ProbeSteps_{seed}"),
                depth: 20,
            },
        )?;
        assert_eq!(
            step_probe.check_insert(steps_decl),
            Err(KernelError::StepLimitExceeded)
        );
        assert!(step_probe.env.is_empty());
    }
    Ok(())
}

fn check_persistent_fvar_invalidation(
    st: &mut State,
    prop: ExprId,
    type0: ExprId,
    type1: ExprId,
) -> Result<()> {
    let fv_expr = st
        .exprs
        .fvar(FVarId(0))
        .ok_or(KernelError::ArenaExhausted)?;
    let mut tc2 = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    let fv1 = tc2
        .lctx_mut()
        .push_ldecl(NameId(0), type0, prop, false)
        .ok_or(KernelError::ArenaExhausted)?;
    assert_eq!(fv1, FVarId(0));
    assert_eq!(tc2.whnf(fv_expr)?, prop);
    assert_eq!(tc2.infer_type(fv_expr)?, type0);
    *tc2.lctx_mut() = LocalContext::new();
    let fv2 = tc2
        .lctx_mut()
        .push_ldecl(NameId(0), type1, type0, false)
        .ok_or(KernelError::ArenaExhausted)?;
    assert_eq!(fv2, FVarId(0));
    assert_eq!(tc2.whnf(fv_expr)?, type0);
    assert_eq!(tc2.infer_type(fv_expr)?, type1);
    assert!(!tc2.is_def_eq(fv_expr, prop)?);
    tc2.lctx_mut().truncate(0);
    assert_eq!(
        tc2.infer_type(fv_expr),
        Err(KernelError::UnknownFVar { fvar: FVarId(0) })
    );
    Ok(())
}

fn check_persistent_seed_caches(seed: u32) -> Result<()> {
    let mut rng = Rng(u64::from(seed)
        .wrapping_mul(0x517c_c1b7_2722_0a95)
        .wrapping_add(7));
    let height = (rng.next_u32() & 7).saturating_add(1);
    let u_lvl = (rng.next_u32() & 3).saturating_add(1);

    let mut st = State::default();
    let zero = st.levels.zero();
    let one = st.level_nat(1)?;
    let two = st.level_nat(2)?;
    let high = st.level_nat(u_lvl.saturating_add(1))?;
    let high_succ = st.levels.succ(high).ok_or(KernelError::ArenaExhausted)?;

    let prop = st.sort(zero)?;
    let type0 = st.sort(one)?;
    let type1 = st.sort(two)?;
    let sort_high = st.sort(high)?;
    let sort_high_succ = st.sort(high_succ)?;
    let b0 = st.bvar(0)?;

    let ignore_ty = st.pi(sort_high_succ, type0)?;
    let ignore_val = st.lam(sort_high_succ, prop)?;
    st.check_insert(Declaration::Definition {
        header: mk_header("Ignore", &[], ignore_ty),
        value: ignore_val,
        hints: ReducibilityHint::Regular(height),
        safety: Safety::Safe,
        all: vec![String::from("Ignore")],
    })?;

    let keep_ty = st.pi(sort_high_succ, sort_high_succ)?;
    let keep_val = st.lam(sort_high_succ, b0)?;
    st.check_insert(Declaration::Definition {
        header: mk_header("Keep", &[], keep_ty),
        value: keep_val,
        hints: ReducibilityHint::Regular(height),
        safety: Safety::Safe,
        all: vec![String::from("Keep")],
    })?;

    let ignore_c = st.constant("Ignore", &[])?;
    let wrap_body = st.app(ignore_c, b0)?;
    let wrap_ty = st.pi(sort_high_succ, type0)?;
    let wrap_val = st.lam(sort_high_succ, wrap_body)?;
    st.check_insert(Declaration::Definition {
        header: mk_header("WrapIgnore", &[], wrap_ty),
        value: wrap_val,
        hints: ReducibilityHint::Regular(height.saturating_add(1)),
        safety: Safety::Safe,
        all: vec![String::from("WrapIgnore")],
    })?;

    let wrap_c = st.constant("WrapIgnore", &[])?;
    let keep_c = st.constant("Keep", &[])?;
    let wrap_a = st.app(wrap_c, prop)?;
    let wrap_b = st.app(wrap_c, sort_high)?;
    let ign_a = st.app(ignore_c, prop)?;
    let ign_b = st.app(ignore_c, sort_high)?;
    let keep_a = st.app(keep_c, prop)?;
    let keep_b = st.app(keep_c, sort_high)?;

    let erased_bad = mk_erased_redex(&mut st, prop)?;
    let erased_alt = mk_erased_redex(&mut st, type0)?;
    let erased_third = mk_erased_redex(&mut st, type1)?;
    let seven = st.level_nat(7)?;
    let inferred_sort = st.sort(seven)?;

    verify_all_seven_caches_live(
        &mut st,
        SevenCacheProbes {
            erased_bad,
            erased_alt,
            erased_third,
            prop,
            type0,
            type1,
            inferred_sort,
            eq_pair: (wrap_a, wrap_b),
            spec_pair: (ign_a, ign_b),
            neq_pair: (keep_a, keep_b),
        },
    )?;

    let mut tc = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    assert_eq!(tc.whnf(erased_bad)?, prop);
    assert!(tc.infer_type(prop).is_ok());
    assert!(tc.infer_type(erased_bad).is_err());

    assert!(tc.is_def_eq(wrap_a, wrap_b)?);
    assert!(tc.is_def_eq(ign_a, ign_b)?);
    assert!(tc.is_def_eq(ign_a, ign_b)?);
    assert!(tc.is_def_eq(ign_b, ign_a)?);
    assert!(!tc.is_def_eq(keep_a, keep_b)?);
    assert!(!tc.is_def_eq(keep_a, keep_b)?);
    assert!(tc.is_def_eq(keep_a, keep_a)?);
    drop(tc);

    check_persistent_fvar_invalidation(&mut st, prop, type0, type1)
}

#[test]
fn multi_seed_persistent_checker_cache_and_spec_isolation() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    for seed in 0..seeds {
        check_persistent_seed_caches(seed)?;
    }
    Ok(())
}
