use std::collections::BTreeSet;
use std::error::Error;
use std::io::{ErrorKind, Write};
use std::path::Path;
use std::process::{Command, Stdio};

use proofseam_kcheck_core::check::{KernelError, TypeChecker, check_and_insert_decl};
use proofseam_kcheck_core::env::{
    Declaration, DeclarationHeader, Environment, ReducibilityHint, Safety,
};
use proofseam_kcheck_core::expr::{BinderInfo, ExprArena, ExprId, FVarId};
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;
use proofseam_kcheck_core::subst::LocalContext;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const GOLDEN_VECTORS: &str = include_str!("session-boundary.jsonl");
const ORACLE_SEED: u32 = 175;
const MULTI_SEED_COUNT: u32 = 64;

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
    names: NameTable,
    levels: LevelArena,
    exprs: ExprArena,
    env: Environment,
}

impl State {
    fn with_limits(limits: Limits) -> Self {
        Self {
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
        check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decl,
        )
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
    SpecDefEqProof {
        name: String,
        ignore_fn: String,
    },
    DeepNestedLam {
        name: String,
        depth: u32,
    },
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
            value: prop,
            all: vec![name.clone()],
        }),
        DeclRecipe::ValidPropTheorem { name } => {
            let b0 = st.bvar(0)?;
            let b1 = st.bvar(1)?;
            let inner_ty = st.pi(b0, b1)?;
            let ty = st.pi(prop, inner_ty)?;
            let inner_val = st.lam(b0, b0)?;
            let value = st.lam(prop, inner_val)?;
            Ok(Declaration::Theorem {
                header: mk_header(name, &[], ty),
                value,
                all: vec![name.clone()],
            })
        }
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
        DeclRecipe::SpecDefEqProof { name, ignore_fn } => build_spec_decl(st, name, ignore_fn),
        DeclRecipe::DeepNestedLam { name, depth } => {
            let b0 = st.bvar(0)?;
            let id_type0 = st.lam(type0, b0)?;
            let mut value = prop;
            for _ in 0..*depth {
                value = st.app(id_type0, value)?;
            }
            Ok(Declaration::Definition {
                header: mk_header(name, &[], type0),
                value,
                hints: ReducibilityHint::Regular(1),
                safety: Safety::Safe,
                all: vec![name.clone()],
            })
        }
    }
}

fn run_stream_differential(recipes: &[DeclRecipe], limits: Limits) -> Result<Vec<bool>> {
    let mut persistent = State::with_limits(limits);
    let mut persistent_verdicts = Vec::with_capacity(recipes.len());
    let mut accepted_recipes: Vec<&DeclRecipe> = Vec::new();

    for (idx, recipe) in recipes.iter().enumerate() {
        let level_before = persistent.levels.len();
        let expr_before = persistent.exprs.len();
        let env_len_before = persistent.env.len();

        let decl = build_decl(&mut persistent, recipe)?;
        let decl_name = String::from(decl.name());
        let persist_res = persistent.check_insert(decl);
        let persist_ok = persist_res.is_ok();

        if !persist_ok {
            assert_eq!(
                persistent.env.len(),
                env_len_before,
                "rejected decl {decl_name} leaked into environment"
            );
            assert!(
                persistent.levels.len() >= level_before && persistent.exprs.len() >= expr_before
            );
        }

        let mut fresh = State::with_limits(limits);
        for prev in &accepted_recipes {
            let prev_decl = build_decl(&mut fresh, prev)?;
            fresh.check_insert(prev_decl)?;
        }
        let fresh_decl = build_decl(&mut fresh, recipe)?;
        let fresh_res = fresh.check_insert(fresh_decl);
        let fresh_ok = fresh_res.is_ok();

        assert_eq!(
            persist_ok, fresh_ok,
            "step {idx} ({decl_name}): persistent={persist_res:?}, fresh={fresh_res:?}"
        );
        assert_eq!(
            persistent.decl_names(),
            fresh.decl_names(),
            "step {idx}: environment names diverged"
        );
        assert_eq!(
            persistent.env.counts(),
            fresh.env.counts(),
            "step {idx}: environment counts diverged"
        );

        if persist_ok {
            accepted_recipes.push(recipe);
        }
        persistent_verdicts.push(persist_ok);

        let mut tc = TypeChecker::new(
            &persistent.env,
            &mut persistent.names,
            &mut persistent.levels,
            &mut persistent.exprs,
        );
        let prop_id = tc.lctx().len();
        assert_eq!(prop_id, 0);
        tc.lctx_mut().truncate(0);
    }

    Ok(persistent_verdicts)
}

fn replay_rollback_stream(payload: &str, expected_equiv: bool) -> Result<()> {
    assert!(expected_equiv, "Lean oracle reported non-equivalence");
    let mut parts = payload.split_ascii_whitespace();
    let idx: u32 = parts.next().ok_or("missing idx")?.parse()?;
    let u: u32 = parts.next().ok_or("missing u")?.parse()?;
    let v: u32 = parts.next().ok_or("missing v")?.parse()?;
    let _evict_tag = parts.next().ok_or("missing evict_tag")?;
    let expected_bits = parts.next().ok_or("missing expected_bits")?;

    let u_name = format!("u{u}");
    let v_name = format!("u{v}");
    let d0 = format!("S{idx}_0");
    let d1 = format!("S{idx}_1");
    let d2 = format!("S{idx}_2");
    let d3 = format!("S{idx}_3");
    let d4 = format!("S{idx}_4");
    let d5 = format!("S{idx}_5");
    let missing = format!("Missing_{idx}");

    let recipes = vec![
        DeclRecipe::ValidSortDef {
            name: d0.clone(),
            param: u_name.clone(),
            height: 1,
        },
        DeclRecipe::BadSortSelfType {
            name: d1.clone(),
            param: u_name.clone(),
        },
        DeclRecipe::UnknownConstRef { name: d2, missing },
        DeclRecipe::UnivParamMismatch {
            name: d3,
            declared: v_name,
            used: u_name.clone(),
        },
        DeclRecipe::ValidConstRef {
            name: d1.clone(),
            param: u_name.clone(),
            target: d0.clone(),
            height: 2,
        },
        DeclRecipe::ValidSortDef {
            name: d0,
            param: u_name.clone(),
            height: 1,
        },
        DeclRecipe::BadNonPropTheorem { name: d4 },
        DeclRecipe::ValidConstRef {
            name: d5,
            param: u_name,
            target: d1,
            height: 3,
        },
    ];

    let verdicts = run_stream_differential(&recipes, Limits::DEFAULT)?;
    let actual_bits: String = verdicts
        .iter()
        .map(|&ok| if ok { '1' } else { '0' })
        .collect();
    assert_eq!(actual_bits, expected_bits, "rollback_stream {payload}");
    Ok(())
}

#[test]
fn lean_session_oracle_conformance() -> Result<()> {
    if let Some(live) = live_oracle(ORACLE_SEED)? {
        assert_eq!(
            live, GOLDEN_VECTORS,
            "session-boundary.jsonl drifted from live Lean session oracle"
        );
    }

    let mut counts = (0_usize, 0_usize, 0_usize, 0_usize);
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
                replay_rollback_stream(row.payload, row.verdict)?;
                counts.3 = counts.3.saturating_add(1);
            }
            other => return Err(format!("unexpected domain: {other}").into()),
        }
    }
    assert_eq!(counts, (24, 32, 24, 8));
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

fn generate_seed_stream(seed: u32) -> Vec<DeclRecipe> {
    let mut rng = Rng(u64::from(seed)
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add(175));
    let u_idx = (rng.next_u32() & 3).saturating_add(1);
    let v_idx = u_idx.saturating_add(1);
    let u = format!("u{u_idx}");
    let v = format!("u{v_idx}");
    let ignore_name = format!("Ign_{seed}");
    let base_name = format!("Base_{seed}");
    let reuse_name = format!("Reuse_{seed}");

    let mut recipes = vec![
        DeclRecipe::ValidSortDef {
            name: base_name.clone(),
            param: u.clone(),
            height: 1,
        },
        DeclRecipe::IgnoreConstDef {
            name: ignore_name.clone(),
            height: (rng.next_u32() & 3).saturating_add(1),
        },
        DeclRecipe::BadSortSelfType {
            name: reuse_name.clone(),
            param: u.clone(),
        },
        DeclRecipe::ValidConstRef {
            name: reuse_name.clone(),
            param: u.clone(),
            target: base_name.clone(),
            height: 2,
        },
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
        recipes.push(recipe);
    }
    recipes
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
        DeclRecipe::SpecDefEqProof { name, ignore_fn } => {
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
        | DeclRecipe::SpecDefEqProof { name, .. }
        | DeclRecipe::DeepNestedLam { name, .. } => name,
    }
}

#[test]
fn multi_seed_declaration_stream_differential() -> Result<()> {
    let mut total_accepted = 0_usize;
    let mut total_rejected = 0_usize;
    for seed in 0..MULTI_SEED_COUNT {
        let recipes = generate_seed_stream(seed);
        let verdicts = run_stream_differential(&recipes, Limits::DEFAULT)?;
        assert_eq!(verdicts.len(), recipes.len());
        let mut accepted_names = BTreeSet::new();
        for (recipe, &actual) in recipes.iter().zip(&verdicts) {
            let expected = expected_recipe_accept(recipe, &accepted_names);
            assert_eq!(actual, expected, "seed {seed} recipe {recipe:?}");
            if actual {
                accepted_names.insert(String::from(recipe_name(recipe)));
            }
        }
        let accepted = verdicts.iter().filter(|&&ok| ok).count();
        let rejected = verdicts.len().saturating_sub(accepted);
        assert!(accepted >= 3, "seed {seed} accepted too few: {accepted}");
        assert!(rejected >= 1, "seed {seed} rejected none");
        total_accepted = total_accepted.saturating_add(accepted);
        total_rejected = total_rejected.saturating_add(rejected);
    }
    assert!(total_accepted >= 300 && total_rejected >= 300);
    Ok(())
}

#[test]
fn multi_seed_step_and_depth_exhaustion_rollback() -> Result<()> {
    for seed in 0..MULTI_SEED_COUNT {
        let tight_depth = Limits {
            max_depth: 5,
            max_steps: 200,
            ..Limits::DEFAULT
        };
        let depth_recipes = vec![
            DeclRecipe::ValidSortDef {
                name: format!("OkA_{seed}"),
                param: String::from("u"),
                height: 1,
            },
            DeclRecipe::DeepNestedLam {
                name: format!("TooDeep_{seed}"),
                depth: 12,
            },
            DeclRecipe::ValidSortDef {
                name: format!("TooDeep_{seed}"),
                param: String::from("u"),
                height: 1,
            },
            DeclRecipe::ValidConstRef {
                name: format!("OkB_{seed}"),
                param: String::from("u"),
                target: format!("TooDeep_{seed}"),
                height: 2,
            },
        ];
        let verdicts = run_stream_differential(&depth_recipes, tight_depth)?;
        assert_eq!(verdicts, vec![true, false, true, true]);

        let tight_steps = Limits {
            max_depth: 64,
            max_steps: 10,
            ..Limits::DEFAULT
        };
        let step_recipes = vec![
            DeclRecipe::ValidSortDef {
                name: format!("StepOk_{seed}"),
                param: String::from("u"),
                height: 1,
            },
            DeclRecipe::DeepNestedLam {
                name: format!("TooManySteps_{seed}"),
                depth: 20,
            },
            DeclRecipe::ValidSortDef {
                name: format!("TooManySteps_{seed}"),
                param: String::from("u"),
                height: 1,
            },
        ];
        let step_verdicts = run_stream_differential(&step_recipes, tight_steps)?;
        assert_eq!(step_verdicts, vec![true, false, true]);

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

#[test]
fn multi_seed_persistent_checker_cache_and_spec_isolation() -> Result<()> {
    for seed in 0..MULTI_SEED_COUNT {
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

        let bad_arg = st.app(prop, prop)?;
        let erased_fun = st.lam(prop, prop)?;
        let erased_bad = st.app(erased_fun, bad_arg)?;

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
    }
    Ok(())
}
