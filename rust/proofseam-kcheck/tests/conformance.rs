use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
use std::io::{ErrorKind, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::str::SplitAsciiWhitespace;

use proofseam_kcheck_core::check::{KernelError, KernelError::ArenaExhausted, TypeChecker};
use proofseam_kcheck_core::env::{Declaration, DeclarationHeader, Environment, RecursorRule};
use proofseam_kcheck_core::expr::{BinderInfo, ExprArena, ExprId, FVarId};
use proofseam_kcheck_core::inductive::check_and_insert_inductive;
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nat::{Nat, NatOp};
use proofseam_kcheck_core::policy::AxiomPolicy;
use proofseam_kcheck_core::subst::{abstract1, instantiate};

#[path = "conformance/rules.rs"]
mod rules;
#[path = "support/snapshot.rs"]
mod snapshot;
#[path = "support/xorshift.rs"]
mod xorshift;

use snapshot::Snapshot;
use xorshift::{Xorshift32, assert_never_stalls};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const GOLDEN_VECTORS: &str = include_str!("../vectors/conformance.ndjson");
const DEFAULT_SEEDS: u32 = 8;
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

const fn derive_seed(base: u32, idx: u32) -> u32 {
    if idx == 0 {
        return base;
    }
    let mut mixed = base.wrapping_add(idx.wrapping_mul(0x9e37_79b9));
    mixed ^= mixed >> 16;
    mixed = mixed.wrapping_mul(0x85eb_ca6b);
    mixed ^= mixed >> 13;
    mixed = mixed.wrapping_mul(0xc2b2_ae35);
    mixed ^= mixed >> 16;
    if mixed == 0 { base | 1 } else { mixed }
}

fn live_oracle() -> Result<Option<String>> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let build = match Command::new("lake")
        .current_dir(&dir)
        .args(["build", "proofseam.kcheck.conformance"])
        .status()
    {
        Ok(status) => status,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(err.into()),
    };
    assert!(build.success(), "Lean oracle build failed: {build}");
    let mut child = Command::new("lake")
        .current_dir(dir)
        .args(["env", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    child.stdin.take().ok_or("missing Lean stdin")?.write_all(
        b"import proofseam.kcheck.conformance\n#eval (Proofseam.KCheck.Conformance.vectors 61).forM IO.println\n",
    )?;
    let output = child.wait_with_output()?;
    let rows = String::from_utf8(output.stdout)?;
    assert!(output.status.success(), "Lean oracle failed: {rows}");
    Ok(Some(rows))
}

struct Tokens<'a>(SplitAsciiWhitespace<'a>);

impl<'a> Tokens<'a> {
    fn word(&mut self) -> Result<&'a str> {
        self.0.next().ok_or_else(|| "truncated vector".into())
    }

    fn number(&mut self) -> Result<u32> {
        Ok(self.word()?.parse()?)
    }

    fn policy(&mut self) -> Result<bool> {
        let policy = match self.word()? {
            "standard" => AxiomPolicy::standard(),
            "strict" => AxiomPolicy::strict(),
            "custom" => AxiomPolicy::custom(
                (0..self.number()?)
                    .map(|_| self.word())
                    .collect::<Result<Vec<_>>>()?,
            ),
            tag => return Err(format!("unknown policy {tag}").into()),
        };
        let mut allowed = true;
        for name in std::iter::once(self.word()?).chain(&mut self.0) {
            let accepted = policy.check_axiom(name).is_ok();
            assert_eq!(accepted, policy.is_allowed(name));
            allowed &= accepted;
        }
        Ok(allowed)
    }

    fn level(&mut self, levels: &mut LevelArena) -> Result<LevelId> {
        let node = match self.word()? {
            "zero" => return Ok(levels.zero()),
            "param" => levels.param(NameId(self.number()?)),
            "succ" => {
                let a = self.level(levels)?;
                levels.succ(a)
            }
            op @ ("max" | "imax") => {
                let a = self.level(levels)?;
                let b = self.level(levels)?;
                if op == "max" {
                    levels.max(a, b)
                } else {
                    levels.imax(a, b)
                }
            }
            op => return Err(format!("unknown level {op}").into()),
        };
        Ok(node.ok_or(ArenaExhausted)?)
    }

    fn expr(&mut self, k: &mut Kernel) -> Result<ExprId> {
        let node = match self.word()? {
            "b" => k.exprs.bvar(self.number()?),
            "f" => k.exprs.fvar(FVarId(self.number()?)),
            "sort" => k.exprs.sort(self.level(&mut k.levels)?),
            "meta" => {
                let x = self.expr(k)?;
                k.exprs.mdata(x)
            }
            op @ ("app" | "lam" | "pi" | "let") => {
                let a = self.expr(k)?;
                let b = self.expr(k)?;
                match op {
                    "app" => k.exprs.app(a, b),
                    "lam" => k.exprs.lam(NameId(0), a, b, BinderInfo::Default),
                    "pi" => k.exprs.forall(NameId(0), a, b, BinderInfo::Default),
                    _ => {
                        let c = self.expr(k)?;
                        k.exprs.let_expr(NameId(0), a, b, c, false)
                    }
                }
            }
            op => return Err(format!("unknown expression {op}").into()),
        };
        Ok(node.ok_or(ArenaExhausted)?)
    }

    fn substitution(&mut self, k: &mut Kernel) -> Result<bool> {
        let fv = FVarId(self.number()?);
        let e = self.expr(k)?;
        let v = self.expr(k)?;
        let expected_inst = self.expr(k)?;
        let expected_abs = self.expr(k)?;
        assert_eq!(instantiate(&mut k.exprs, e, &[v])?, expected_inst);
        assert_eq!(abstract1(&mut k.exprs, e, fv)?, expected_abs);
        Ok(!k.exprs.has_loose_bvar_ge(e, 0))
    }

    fn arithmetic(&mut self, k: &mut Kernel) -> Result<ExprId> {
        let op = self.word()?;
        let a = k
            .exprs
            .nat_lit(Nat::from_u64(self.word()?.parse()?))
            .ok_or(ArenaExhausted)?;
        let name = match op {
            "lit" => return Ok(a),
            "div" => "Nat.div",
            "mod" => "Nat.mod",
            _ => return Err(format!("unknown arithmetic {op}").into()),
        };
        let b = k
            .exprs
            .nat_lit(Nat::from_u64(self.word()?.parse()?))
            .ok_or(ArenaExhausted)?;
        let head = k.constant(name, &[])?;
        k.apps(head, [a, b])
    }

    fn defeq(&mut self, k: &mut Kernel) -> Result<bool> {
        let a = self.arithmetic(k)?;
        let b = self.arithmetic(k)?;
        let c = self.arithmetic(k)?;
        let mut eq = |x, y| {
            TypeChecker::new(&k.env, &mut k.names, &mut k.levels, &mut k.exprs).is_def_eq(x, y)
        };
        let equal = eq(a, c)?;
        assert_eq!(equal, eq(c, a)?);
        assert!(eq(a, a)? && eq(b, b)? && eq(c, c)?);
        assert!(eq(a, b)?);
        assert_eq!(equal, eq(b, c)?);
        Ok(equal)
    }
}

#[derive(Default)]
struct Kernel {
    names: NameTable,
    levels: LevelArena,
    exprs: ExprArena,
    env: Environment,
    next_var: u32,
    small_elim: bool,
}

#[derive(Clone, Copy)]
struct Var {
    id: FVarId,
    term: ExprId,
    ty: ExprId,
}

struct Field {
    ty: ExprId,
    index: bool,
    recursive: Option<Vec<ExprId>>,
}

struct Case {
    name: String,
    fields: Vec<Var>,
    calls: Vec<(Var, Vec<Var>)>,
    minor: Var,
}

fn header(name: &str, ty: ExprId) -> DeclarationHeader {
    DeclarationHeader {
        name: name.into(),
        level_params: vec![],
        ty,
    }
}

impl Kernel {
    fn constant(&mut self, name: &str, levels: &[LevelId]) -> Result<ExprId> {
        let id = self.names.intern(name).ok_or(ArenaExhausted)?;
        Ok(self.exprs.const_expr(id, levels).ok_or(ArenaExhausted)?)
    }

    fn apps(&mut self, mut f: ExprId, args: impl IntoIterator<Item = ExprId>) -> Result<ExprId> {
        for arg in args {
            f = self.exprs.app(f, arg).ok_or(ArenaExhausted)?;
        }
        Ok(f)
    }

    fn var(&mut self, ty: ExprId) -> Result<Var> {
        let id = FVarId(self.next_var);
        self.next_var = self.next_var.checked_add(1).ok_or(ArenaExhausted)?;
        let term = self.exprs.fvar(id).ok_or(ArenaExhausted)?;
        Ok(Var { id, term, ty })
    }

    fn pi(&mut self, ty: ExprId, body: ExprId) -> Result<ExprId> {
        Ok(self
            .exprs
            .forall(NameId(0), ty, body, BinderInfo::Default)
            .ok_or(ArenaExhausted)?)
    }

    fn bind(&mut self, vars: &[Var], mut body: ExprId, lambda: bool) -> Result<ExprId> {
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

    fn case(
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

    fn rule(&mut self, case: &Case, rec: ExprId, params: &[Var]) -> Result<RecursorRule> {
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

    fn block(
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

    fn snapshot(&self) -> Snapshot {
        Snapshot::take(&self.env, &self.names, &self.levels, &self.exprs)
    }

    fn assert_unchanged(&self, before: &Snapshot, label: &str) {
        before.assert_unchanged(&self.env, &self.names, &self.levels, &self.exprs, label);
    }

    fn check(&mut self, block: Vec<Declaration>) -> std::result::Result<(), KernelError> {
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

    fn add_nat(&mut self) -> Result<()> {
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

impl Tokens<'_> {
    fn shape(&mut self, k: &mut Kernel, atom: ExprId, family: ExprId) -> Result<Field> {
        let (ty, recursive) = match self.word()? {
            "atom" => (atom, None),
            "family" => {
                assert_eq!(self.number()?, 0);
                assert_eq!(self.word()?, "atom");
                (family, Some(vec![]))
            }
            "pi" => {
                let domain = self.shape(k, atom, family)?;
                let body = self.shape(k, atom, family)?;
                let mut recursive = body.recursive;
                if let Some(args) = &mut recursive {
                    args.insert(0, domain.ty);
                }
                (k.pi(domain.ty, body.ty)?, recursive)
            }
            tag => return Err(format!("unknown shape {tag}").into()),
        };
        Ok(Field {
            ty,
            index: false,
            recursive,
        })
    }

    fn gates(&mut self, prop: bool) -> Result<bool> {
        let mut k = Kernel::default();
        let atom = k.exprs.sort(k.levels.zero()).ok_or(ArenaExhausted)?;
        let family = k.constant("T", &[])?;
        let mut ctors = Vec::new();
        let count = if prop { self.number()? } else { 1 };
        for idx in 0..count {
            let mut fields = Vec::new();
            for _ in 0..self.number()? {
                if !prop {
                    fields.push(self.shape(&mut k, atom, family)?);
                    continue;
                }
                let (ty, index) = match self.word()? {
                    "proof" => {
                        let p = k.var(atom)?;
                        let identity = k.pi(p.term, p.term)?;
                        (k.bind(&[p], identity, false)?, false)
                    }
                    "index" => {
                        assert_eq!(self.number()?, 0);
                        (atom, true)
                    }
                    "hidden" => (atom, false),
                    tag => return Err(format!("unknown field {tag}").into()),
                };
                fields.push(Field {
                    ty,
                    index,
                    recursive: None,
                });
            }
            ctors.push((format!("T.mk{idx}"), fields));
        }
        let block = k.block("T", prop, ctors)?;
        match k.check(block) {
            Ok(()) => {
                assert!(k.env.contains("T.rec"));
                Ok(true)
            }
            Err(KernelError::InvalidInductive("non-positive occurrence in domain or index"))
                if !prop =>
            {
                Ok(false)
            }
            Err(KernelError::InvalidInductive(
                "forbidden large elimination or wrong elimination level",
            )) if prop => Ok(false),
            Err(e) => Err(e.into()),
        }
    }

    fn verdict(&mut self, domain: &str, k: &mut Kernel) -> Result<bool> {
        match domain {
            "level" => {
                let a = self.level(&mut k.levels)?;
                let b = self.level(&mut k.levels)?;
                Ok(k.levels.is_equiv(a, b))
            }
            "policy" => self.policy(),
            "subst" => self.substitution(k),
            "defeq" => self.defeq(k),
            "positive" => self.gates(false),
            "elim" => self.gates(true),
            _ => Err(format!("unknown domain {domain}").into()),
        }
    }
}

fn parse_row(row: &str) -> Result<(&str, bool, &str)> {
    let fields = row
        .strip_prefix("[\"")
        .and_then(|s| s.strip_suffix("\"]"))
        .ok_or(row)?;
    let (domain, rest) = fields.split_once("\",").ok_or(row)?;
    let (verdict, input) = rest.split_once(",\"").ok_or(row)?;
    for (label, field) in [("domain", domain), ("verdict", verdict), ("input", input)] {
        if field.is_empty() || field.contains('"') || field.contains('\\') {
            return Err(format!("invalid {label} field in row: {row}").into());
        }
    }
    let expected = match verdict {
        "true" => true,
        "false" => false,
        other => return Err(format!("invalid verdict {other:?} in row: {row}").into()),
    };
    Ok((domain, expected, input))
}

fn check_vectors(rows: &str, k: &mut Kernel) -> Result<()> {
    assert!(!rows.is_empty(), "empty conformance fixture");
    let mut counts = BTreeMap::<&str, (usize, usize)>::new();
    let mut seen = BTreeSet::new();
    for row in rows.lines() {
        let (domain, expected, input) = parse_row(row)?;
        assert!(seen.insert((domain, input)), "duplicate input: {row}");
        let mut tokens = Tokens(input.split_ascii_whitespace());
        let actual = tokens
            .verdict(domain, k)
            .map_err(|e| format!("{row}: {e}"))?;
        assert_eq!(tokens.0.next(), None, "trailing input: {row}");
        assert_eq!(actual, expected, "{row}");
        let (yes, no) = counts.entry(domain).or_default();
        let count = if expected { yes } else { no };
        *count = count.saturating_add(1);
    }
    assert_eq!(
        counts,
        BTreeMap::from([
            ("level", (144, 128)),
            ("policy", (33, 35)),
            ("subst", (64, 112)),
            ("defeq", (48, 32)),
            ("positive", (5, 5)),
            ("elim", (6, 5)),
        ])
    );
    Ok(())
}

#[test]
fn lean_conformance_vectors() -> Result<()> {
    let mut k = Kernel::default();
    k.add_nat()?;
    check_vectors(GOLDEN_VECTORS, &mut k)
}

#[test]
fn lean_conformance_oracle_sync() -> Result<()> {
    if let Some(live) = live_oracle()? {
        assert_eq!(
            live, GOLDEN_VECTORS,
            "conformance.ndjson drifted from live Lean oracle"
        );
    }
    Ok(())
}

struct Generator(Xorshift32);

impl Generator {
    const fn new(seed: u32) -> Self {
        Self(Xorshift32::new(seed))
    }

    const fn next(&mut self) -> u32 {
        self.0.next()
    }

    fn param_guarded_level(&mut self, l: &mut LevelArena, depth: u32) -> Result<LevelId> {
        let choice = self.next();
        if depth == 0 {
            return Ok(l
                .param(NameId(1_u32.wrapping_add(choice & 3)))
                .ok_or(ArenaExhausted)?);
        }
        let d = depth.saturating_sub(1);
        let x = self.param_guarded_level(l, d)?;
        let node = match choice & 3 {
            0 => l.succ(x),
            1 => {
                let y = self.param_guarded_level(l, d)?;
                l.max(x, y)
            }
            2 => {
                let guard = l
                    .param(NameId(5_u32.wrapping_add(self.next() & 3)))
                    .ok_or(ArenaExhausted)?;
                l.imax(x, guard)
            }
            _ => l.imax(x, l.zero()),
        };
        Ok(node.ok_or(ArenaExhausted)?)
    }

    fn equivalence(&mut self) -> Result<()> {
        let mut levels = LevelArena::new();
        let param = NameId(1);
        let variable = levels.param(param).ok_or(ArenaExhausted)?;
        let term = self.param_guarded_level(&mut levels, 4)?;
        let replacement = self.param_guarded_level(&mut levels, 3)?;
        let a = levels.max(variable, term).ok_or(ArenaExhausted)?;
        let b = levels.max(term, variable).ok_or(ArenaExhausted)?;
        let c = levels.max(b, variable).ok_or(ArenaExhausted)?;
        let higher = levels.succ(a).ok_or(ArenaExhausted)?;
        assert!(levels.is_equiv(a, a));
        assert!(levels.is_equiv(a, b) && levels.is_equiv(b, a));
        assert!(levels.is_equiv(b, c) && levels.is_equiv(a, c));
        assert!(!levels.is_equiv(a, higher) && !levels.is_equiv(higher, a));
        assert_eq!(
            levels.is_equiv(term, replacement),
            levels.is_equiv(replacement, term)
        );
        let mut substitute = |id| {
            levels
                .subst_params(id, &[param], &[replacement])
                .ok_or(ArenaExhausted)
        };
        let left = substitute(a)?;
        let right = substitute(c)?;
        let inner = substitute(term)?;
        let rebuilt = levels.max(replacement, inner).ok_or(ArenaExhausted)?;
        assert!(levels.is_equiv(left, right));
        assert!(levels.is_equiv(left, rebuilt));

        let guard = levels.max(term, replacement).ok_or(ArenaExhausted)?;
        let compound = levels.imax(variable, guard).ok_or(ArenaExhausted)?;
        let succ_term = levels.succ(term).ok_or(ArenaExhausted)?;
        let succ_var = levels.succ(variable).ok_or(ArenaExhausted)?;
        let distributed = levels.max(succ_term, succ_var).ok_or(ArenaExhausted)?;
        assert!(levels.is_equiv(higher, distributed));
        let args = [compound, replacement];
        let params = [param, NameId(2)];
        let lhs = levels
            .subst_params(higher, &params, &args)
            .ok_or(ArenaExhausted)?;
        let rhs = levels
            .subst_params(distributed, &params, &args)
            .ok_or(ArenaExhausted)?;
        assert!(levels.is_equiv(lhs, rhs));
        Ok(())
    }

    fn round_trip(&mut self) -> Result<()> {
        let mut e = ExprArena::new();
        let id = FVarId(self.next());
        let fv = e.fvar(id).ok_or(ArenaExhausted)?;
        let other = e.fvar(FVarId(id.0.wrapping_add(1))).ok_or(ArenaExhausted)?;
        let mut term = e.app(fv, other).ok_or(ArenaExhausted)?;
        for _ in 0..6 {
            let b = e.bvar(self.next() & 63).ok_or(ArenaExhausted)?;
            term = match self.next() & 3 {
                0 => e.app(term, b),
                1 => e.lam(NameId(0), b, term, BinderInfo::Default),
                2 => e.forall(NameId(0), b, term, BinderInfo::Default),
                _ => e.let_expr(NameId(0), b, fv, term, false),
            }
            .ok_or(ArenaExhausted)?;
        }
        let closed = abstract1(&mut e, term, id)?;
        assert_ne!(term, closed);
        assert_eq!(instantiate(&mut e, closed, &[fv])?, term);
        Ok(())
    }

    fn scaling(&mut self, k: &mut Kernel) -> Result<()> {
        let limbs = (0..self.next() & 3)
            .map(|_| u64::from(self.next()) << 32 | u64::from(self.next()))
            .collect();
        let a = Nat::from_limbs(limbs);
        let count = u64::from(self.next() & 255);
        let mut power = Nat::ONE;
        for _ in 0..count {
            power = power.add(&power);
        }
        let exponent = count & 7;
        let mut raised = Nat::ONE;
        for _ in 0..exponent {
            raised = raised.mul(&a);
        }
        for (name, right, expected) in [
            ("Nat.shiftLeft", count, a.mul(&power)),
            ("Nat.shiftRight", count, a.div_rem(&power).0),
            ("Nat.pow", exponent, raised),
        ] {
            let head = k.constant(name, &[])?;
            let mut literal = |n| k.exprs.nat_lit(n).ok_or(ArenaExhausted);
            let wrong = literal(expected.succ())?;
            let expected = literal(expected)?;
            let args = [literal(a.clone())?, literal(Nat::from_u64(right))?];
            let call = k.apps(head, args)?;
            for (value, verdict) in [(expected, true), (wrong, false)] {
                let mut tc = TypeChecker::new(&k.env, &mut k.names, &mut k.levels, &mut k.exprs);
                assert_eq!(tc.is_def_eq(call, value)?, verdict, "{name} {a:?} {right}");
            }
        }
        Ok(())
    }

    fn wide(&mut self, limbs: u32) -> Nat {
        let count = self.next().checked_rem(limbs).unwrap_or(0);
        let limbs = (0..count).map(|_| match self.next() & 3 {
            0 => 0,
            1 => u64::MAX,
            _ => u64::from(self.next()) << 32 | u64::from(self.next()),
        });
        Nat::from_limbs(limbs.collect())
    }

    fn division(&mut self) {
        for (a, b) in [
            (self.wide(9), self.wide(6)),
            (Nat::from_u64(10), Nat::from_limbs(vec![2, 0])),
        ] {
            let (quotient, remainder) = a.div_rem(&b);
            assert_eq!(quotient.mul(&b).add(&remainder), a);
            if b.is_zero() {
                assert_eq!(quotient, Nat::ZERO);
            } else {
                assert!(remainder < b);
            }
            for nat in [a, b] {
                let zeros = usize::try_from(self.next() & 3);
                let mut limbs = nat.as_limbs().to_vec();
                limbs.resize(limbs.len().saturating_add(zeros.unwrap_or(1)), 0);
                let padded = Nat::from_limbs(limbs);
                let hash = |nat: &Nat| BuildHasherDefault::<DefaultHasher>::default().hash_one(nat);
                assert_eq!(padded, nat);
                assert_eq!(padded.cmp(&nat), Ordering::Equal);
                assert_eq!(hash(&padded), hash(&nat));
            }
        }
    }

    fn logarithm(&mut self) {
        let bits = usize::try_from(self.next() % 400).unwrap_or(0);
        let power = Nat::ONE.shl(bits);
        assert_eq!(power.exact_log2(), Some(bits));
        let other = self.wide(6);
        let ones: u32 = other.as_limbs().iter().map(|limb| limb.count_ones()).sum();
        assert_eq!(other.exact_log2().is_some(), ones == 1);
        assert_eq!(power.add(&Nat::ONE).exact_log2().is_some(), bits == 0);
    }

    fn monotonicity(&mut self) {
        let base = match self.next() & 3 {
            0 => AxiomPolicy::strict(),
            1 => AxiomPolicy::standard(),
            _ => AxiomPolicy::custom(["propext", "Local"]),
        };
        let x = format!("A{}", self.next());
        let y = format!("B{}", self.next());
        let middle = base.with_allowed(&x);
        let broad = middle.with_allowed(&y);
        assert!(base.allows_subset_of(&middle) && middle.allows_subset_of(&broad));
        assert!(base.allows_subset_of(&broad) && !broad.allows_subset_of(&middle));
        assert!(!middle.allows_subset_of(&base));
        assert!(!AxiomPolicy::standard().allows_subset_of(&AxiomPolicy::strict()));
        assert!(!AxiomPolicy::standard().allows_subset_of(&AxiomPolicy::custom(["propext"])));
        assert!(broad.is_allowed(&x) && broad.is_allowed(&y));
        for name in ["propext", "Quot.sound", "Classical.choice", "Local"] {
            assert_eq!(base.is_allowed(name), broad.is_allowed(name));
        }
    }
}

#[test]
fn no_seed_stalls_the_conformance_generator() {
    for base in (0..64).chain([0x614b_4348, u32::MAX]) {
        for idx in 0..=MAX_SEED_COUNT {
            let seed = derive_seed(base, idx);
            let mut generator = Generator::new(seed);
            assert_never_stalls(&format!("base {base} index {idx}"), || {
                u64::from(generator.next())
            });
        }
    }
}

#[test]
fn seeded_invariants() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut k = Kernel::default();
    k.add_nat()?;
    for seed_idx in 0..seeds {
        let mut generator = Generator::new(derive_seed(0x614b_4348, seed_idx));
        for _ in 0..160 {
            generator.scaling(&mut k)?;
            generator.division();
            generator.logarithm();
            generator.equivalence()?;
            generator.round_trip()?;
            generator.monotonicity();
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    Ok(())
}

#[test]
fn big_number_costs_are_exact_or_out_of_steps() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    let mut refused = 0_usize;
    for seed_idx in 0..seeds {
        let mut generator = Generator::new(derive_seed(0x636f_7374, seed_idx));
        let mut size = || {
            let wide = u64::from(generator.next()) << 32 | u64::from(generator.next());
            wide >> (generator.next() & 63)
        };
        for round in 0..512 {
            let (dividend, divisor) = match (seed_idx, round) {
                (0, 0) => (20_000, 10_000),
                _ => (size(), size()),
            };
            let (lhs, rhs) = (u128::from(dividend), u128::from(divisor));
            let long = match rhs {
                _ if lhs < rhs => lhs,
                0 | 1 => lhs.saturating_mul(8),
                _ => lhs
                    .saturating_sub(rhs)
                    .saturating_add(1)
                    .saturating_mul(64)
                    .saturating_mul(rhs.saturating_add(8)),
            };
            for (op, exact) in [
                (NatOp::Add, lhs.saturating_add(rhs)),
                (NatOp::Sub, lhs.saturating_add(rhs)),
                (NatOp::Beq, lhs.saturating_add(rhs)),
                (NatOp::Ble, lhs.saturating_add(rhs)),
                (NatOp::Mul, lhs.saturating_mul(rhs)),
                (NatOp::Div, long),
                (NatOp::Mod, long),
            ] {
                let cost = op.cost(dividend, divisor);
                assert_eq!(cost, u64::try_from(exact).ok(), "{op:?} {lhs} {rhs}");
                refused = refused.saturating_add(usize::from(cost.is_none()));
            }
            if seed_idx == 0 && round == 0 {
                assert_eq!(NatOp::Div.cost(dividend, divisor), Some(6_405_760_512));
            }
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert!(refused > 0);
    Ok(())
}

#[test]
fn big_number_steps_follow_the_work_done() -> Result<()> {
    let seeds = seed_count(DEFAULT_SEEDS)?;
    let mut executed_seeds = 0_u32;
    for seed_idx in 0..seeds {
        let mut generator = Generator::new(derive_seed(0x6e61_7473, seed_idx));
        let mut size = || usize::try_from(256_u32.saturating_add(generator.next() & 127));
        let (extra, limbs) = (size()?, size()?);
        let total_limbs = extra.saturating_add(limbs);
        let (big, small) = (
            Nat::from_limbs(vec![5; total_limbs]),
            Nat::from_limbs(vec![3; limbs]),
        );
        let within = |limbs: usize| limbs.saturating_sub(1)..limbs.saturating_mul(2);
        let linear = within(extra.saturating_add(limbs.saturating_mul(2)));
        let product = total_limbs.saturating_mul(limbs);
        let (quotient, remainder) = big.div_rem(&small);
        let long = extra
            .saturating_add(1)
            .saturating_mul(64)
            .saturating_mul(limbs)
            ..extra
                .saturating_add(1)
                .saturating_mul(128)
                .saturating_mul(limbs.saturating_add(8));
        for (name, lhs, rhs, expected, budget) in [
            (
                "Nat.add",
                &big,
                &small,
                Some(big.add(&small)),
                linear.clone(),
            ),
            (
                "Nat.sub",
                &big,
                &small,
                Some(big.sub(&small)),
                linear.clone(),
            ),
            (
                "Nat.beq",
                &big,
                &big,
                None,
                within(total_limbs.saturating_mul(2)),
            ),
            ("Nat.ble", &small, &big, None, linear),
            ("Nat.div", &small, &big, Some(Nat::ZERO), within(limbs)),
            ("Nat.mod", &small, &big, Some(small.clone()), within(limbs)),
            (
                "Nat.mul",
                &big,
                &small,
                Some(big.mul(&small)),
                product..product.saturating_mul(2),
            ),
            ("Nat.div", &big, &small, Some(quotient), long.clone()),
            ("Nat.mod", &big, &small, Some(remainder), long),
        ] {
            let evaluate = |max_steps| -> Result<_> {
                let limits = Limits {
                    max_steps: u64::try_from(max_steps)?,
                    ..Limits::DEFAULT
                };
                let mut k = Kernel {
                    env: Environment::with_limits(AxiomPolicy::strict(), limits),
                    ..Kernel::default()
                };
                k.add_nat()?;
                let bools = ["Bool.false", "Bool.true"].map(|c| (c.into(), vec![]));
                let block = k.block("Bool", false, bools.into())?;
                k.check(block)?;
                let head = k.constant(name, &[])?;
                let mut literal =
                    |value: &Nat| k.exprs.nat_lit(value.clone()).ok_or(ArenaExhausted);
                let args = [literal(lhs)?, literal(rhs)?];
                let value = expected.as_ref().map(literal).transpose()?;
                let value = value.map_or_else(|| k.constant("Bool.true", &[]), Ok)?;
                let call = k.apps(head, args)?;
                let mut tc = TypeChecker::new(&k.env, &mut k.names, &mut k.levels, &mut k.exprs);
                Ok(tc.is_def_eq(call, value))
            };
            assert_eq!(evaluate(budget.end)?, Ok(true), "{name} {extra} {limbs}");
            assert_eq!(
                evaluate(budget.start)?,
                Err(KernelError::StepLimitExceeded),
                "{name} {extra} {limbs}"
            );
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    Ok(())
}
