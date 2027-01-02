use std::collections::{BTreeMap, BTreeSet};

use proofseam_kcheck_core::check::{CacheEvictionPolicy, KernelError, check_and_insert_decl};
use proofseam_kcheck_core::env::{
    Declaration, DeclarationHeader, Environment, ReducibilityHint, Safety,
};
use proofseam_kcheck_core::expr::{BinderInfo, ExprArena, ExprId, Proof};
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::{Result, Snapshot, mirror};

pub struct SessionRow<'a> {
    pub domain: &'a str,
    pub verdict: bool,
    pub payload: &'a str,
}

pub fn parse_row(line: &str) -> Result<SessionRow<'_>> {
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
pub struct State {
    pub accepted: Vec<Declaration>,
    pub names: NameTable,
    pub levels: LevelArena,
    pub exprs: ExprArena,
    pub env: Environment,
}

pub const fn is_limit(verdict: &mirror::Verdict) -> bool {
    matches!(
        verdict,
        Err(KernelError::StepLimitExceeded
            | KernelError::DepthLimitExceeded
            | KernelError::ArenaExhausted)
    )
}

impl State {
    pub fn with_limits(limits: Limits) -> Self {
        Self {
            accepted: Vec::new(),
            names: NameTable::new(),
            levels: LevelArena::new(),
            exprs: ExprArena::new(),
            env: Environment::with_limits(AxiomPolicy::standard(), limits),
        }
    }

    pub fn level_nat(&mut self, n: u32) -> Result<LevelId> {
        let mut cur = self.levels.zero();
        for _ in 0..n {
            cur = self.levels.succ(cur).ok_or(KernelError::ArenaExhausted)?;
        }
        Ok(cur)
    }

    pub fn level_param(&mut self, name: &str) -> Result<LevelId> {
        let id = self.names.intern(name).ok_or(KernelError::ArenaExhausted)?;
        Ok(self.levels.param(id).ok_or(KernelError::ArenaExhausted)?)
    }

    pub fn sort(&mut self, lvl: LevelId) -> Result<ExprId> {
        Ok(self.exprs.sort(lvl).ok_or(KernelError::ArenaExhausted)?)
    }

    pub fn constant(&mut self, name: &str, lvls: &[LevelId]) -> Result<ExprId> {
        let id = self.names.intern(name).ok_or(KernelError::ArenaExhausted)?;
        Ok(self
            .exprs
            .const_expr(id, lvls)
            .ok_or(KernelError::ArenaExhausted)?)
    }

    pub fn app(&mut self, f: ExprId, a: ExprId) -> Result<ExprId> {
        Ok(self.exprs.app(f, a).ok_or(KernelError::ArenaExhausted)?)
    }

    pub fn lam(&mut self, dom: ExprId, body: ExprId) -> Result<ExprId> {
        Ok(self
            .exprs
            .lam(NameId(0), dom, body, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?)
    }

    pub fn pi(&mut self, dom: ExprId, body: ExprId) -> Result<ExprId> {
        Ok(self
            .exprs
            .forall(NameId(0), dom, body, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?)
    }

    pub fn bvar(&mut self, idx: u32) -> Result<ExprId> {
        Ok(self.exprs.bvar(idx).ok_or(KernelError::ArenaExhausted)?)
    }

    pub fn insert_accepted(&mut self, decl: Declaration) -> std::result::Result<(), KernelError> {
        check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decl.clone(),
        )?;
        self.accepted.push(decl);
        Ok(())
    }

    pub fn check_insert(&mut self, decl: Declaration) -> std::result::Result<(), KernelError> {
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

    pub fn snapshot(&self) -> Snapshot {
        Snapshot::take(&self.env, &self.names, &self.levels, &self.exprs)
    }

    pub fn assert_unchanged(&self, before: &Snapshot, label: &str) {
        before.assert_unchanged(&self.env, &self.names, &self.levels, &self.exprs, label);
    }

    pub fn decl_names(&self) -> BTreeSet<String> {
        self.env
            .iter()
            .map(|(name, _)| String::from(name))
            .collect()
    }
}

pub fn mk_header(name: &str, params: &[String], ty: ExprId) -> DeclarationHeader {
    DeclarationHeader {
        name: String::from(name),
        level_params: params.to_vec(),
        ty,
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum EvictPolicy {
    All,
    WhnfOnly,
    TypeOnly,
    SpecOnly,
    KeepEveryOther,
}

impl EvictPolicy {
    pub const fn to_kernel_policy(self) -> CacheEvictionPolicy {
        match self {
            Self::All => CacheEvictionPolicy::All,
            Self::WhnfOnly => CacheEvictionPolicy::WhnfOnly,
            Self::TypeOnly => CacheEvictionPolicy::TypeOnly,
            Self::SpecOnly => CacheEvictionPolicy::DefEqOnly,
            Self::KeepEveryOther => CacheEvictionPolicy::RetainEvenKeys,
        }
    }
}

pub fn parse_evict_policy(tag: &str) -> Result<EvictPolicy> {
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
pub enum DeclRecipe {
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
pub enum StreamEvent {
    CheckDecl(DeclRecipe),
    Evict(EvictPolicy),
}

pub fn build_poly_decl(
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

pub fn build_spec_decl(st: &mut State, name: &str, ignore_fn: &str) -> Result<Declaration> {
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

pub fn build_prop_theorem(st: &mut State, name: &str, prop: ExprId) -> Result<Declaration> {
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

pub fn build_wrap_ignore_decl(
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

pub fn build_deep_nested_lam(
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

pub fn build_decl(st: &mut State, recipe: &DeclRecipe) -> Result<Declaration> {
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
