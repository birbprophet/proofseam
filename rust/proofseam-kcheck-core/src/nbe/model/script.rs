use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use crate::check::check_and_insert_decl;
use crate::env::{
    Declaration, DeclarationHeader, Environment, InductiveFlags, QuotKind, RecursorRule,
    ReducibilityHint, Safety,
};
use crate::error::KernelError;
use crate::expr::{ConstArgsId, ExportId, ExportNode, ExprArena, ExprId, LitId, Literal, Proof};
use crate::inductive::check_and_insert_inductive;
use crate::level::{Level as Known, LevelArena, LevelId, NameId, NameTable};
use crate::limits::Limits;
use crate::nat::Nat;
use crate::nbe::{Checker, Switches, Tables};
use crate::policy::AxiomPolicy;

pub type Made<T> = Result<T, String>;

pub const LIMITS: Limits = Limits {
    max_steps: 4_000_000,
    max_depth: 400,
    max_nodes: 1 << 21,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Level {
    Zero,
    Succ(usize),
    Max(usize, usize),
    IMax(usize, usize),
    Param(String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Shape {
    Var(u32),
    Sort(usize),
    Const(String, Vec<usize>),
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
    Let(u32, u32, u32),
    Nat(Nat),
    Str(String),
    Bytes(String),
    Proj(String, u32, u32),
}

#[derive(Clone, Debug, Default)]
pub struct Script {
    pub levels: Vec<Level>,
    pub shapes: Vec<Shape>,
    pub items: Vec<Vec<Declaration>>,
}

#[derive(Clone, Debug)]
enum Tree {
    Leaf(String),
    Node(Vec<Self>),
}

fn bad<T>(what: &str, tree: &Tree) -> Made<T> {
    Err(alloc::format!("{what}: {tree:?}"))
}

fn trees(text: &str) -> Made<Vec<Tree>> {
    let spaced = text.replace('(', " ( ").replace(')', " ) ");
    let mut open = Vec::from([Vec::new()]);
    for word in spaced.split_whitespace() {
        match word {
            "(" => open.push(Vec::new()),
            ")" => {
                let done = open.pop().ok_or("unopened")?;
                open.last_mut().ok_or("unopened")?.push(Tree::Node(done));
            }
            _ => open
                .last_mut()
                .ok_or("unopened")?
                .push(Tree::Leaf(word.into())),
        }
    }
    let whole = open.pop().ok_or("empty")?;
    if open.is_empty() {
        Ok(whole)
    } else {
        Err("unclosed".into())
    }
}

impl Tree {
    fn leaf(&self) -> Made<&str> {
        match self {
            Self::Leaf(text) => Ok(text),
            Self::Node(_) => bad("expected a word", self),
        }
    }

    fn list(&self) -> Made<&[Self]> {
        match self {
            Self::Node(parts) => Ok(parts),
            Self::Leaf(_) => bad("expected a list", self),
        }
    }

    fn number(&self) -> Made<u32> {
        self.leaf()?.parse().map_err(|_| "expected a number".into())
    }

    fn words(&self) -> Made<Vec<String>> {
        let words = self.list()?.iter();
        words.map(|word| Ok(word.leaf()?.into())).collect()
    }
}

type Names = Vec<String>;

impl Script {
    pub fn parse(text: &str) -> Made<Self> {
        let mut script = Self::default();
        script.read(text)?;
        Ok(script)
    }

    pub fn read(&mut self, text: &str) -> Made<()> {
        for tree in trees(text)? {
            let item = self.item(&tree)?;
            self.items.push(item);
        }
        Ok(())
    }

    pub fn level(&mut self, level: Level) -> usize {
        let at = self.levels.len();
        self.levels.push(level);
        at
    }

    pub fn shape(&mut self, shape: Shape) -> Made<u32> {
        let id = u32::try_from(self.shapes.len()).map_err(|_| "too many shapes")?;
        self.shapes.push(shape);
        Ok(id)
    }

    fn universe(&mut self, tree: &Tree) -> Made<usize> {
        let level = match tree {
            Tree::Leaf(text) => match text.parse::<u32>() {
                Ok(count) => {
                    let mut level = self.level(Level::Zero);
                    for _ in 0..count {
                        level = self.level(Level::Succ(level));
                    }
                    return Ok(level);
                }
                Err(_) => Level::Param(text.clone()),
            },
            Tree::Node(parts) => match parts.as_slice() {
                [_, inner] => Level::Succ(self.universe(inner)?),
                [kind, a, b] => {
                    let (a, b) = (self.universe(a)?, self.universe(b)?);
                    if kind.leaf()? == "max" {
                        Level::Max(a, b)
                    } else {
                        Level::IMax(a, b)
                    }
                }
                _ => return bad("level", tree),
            },
        };
        Ok(self.level(level))
    }

    fn word(&mut self, text: &str, scope: &[String]) -> Made<u32> {
        if let Some(at) = scope.iter().rev().position(|name| name == text) {
            return self.shape(Shape::Var(u32::try_from(at).map_err(|_| "deep")?));
        }
        let shape = match text {
            "Prop" | "Type" => {
                let level =
                    self.universe(&Tree::Leaf(if text == "Prop" { "0" } else { "1" }.into()))?;
                Shape::Sort(level)
            }
            _ if text.starts_with('"') => Shape::Str(text.trim_matches('"').into()),
            _ if text.starts_with("0x") => Shape::Bytes(text.trim_start_matches("0x").into()),
            _ if text.starts_with('#') => {
                let at = text.trim_start_matches('#').parse();
                Shape::Var(at.map_err(|_| "index")?)
            }
            _ => Nat::parse_decimal(text)
                .map_or_else(|_| Shape::Const(text.into(), Vec::new()), Shape::Nat),
        };
        self.shape(shape)
    }

    fn binders(
        &mut self,
        binders: &[Tree],
        scope: &mut Names,
        lambda: bool,
        body: &mut dyn FnMut(&mut Self, &mut Names) -> Made<u32>,
    ) -> Made<u32> {
        let Some((first, rest)) = binders.split_first() else {
            return body(self, scope);
        };
        let [name, ty] = first.list()? else {
            return bad("binder", first);
        };
        let ty = self.term(ty, scope)?;
        scope.push(name.leaf()?.into());
        let inner = self.binders(rest, scope, lambda, body)?;
        scope.pop();
        self.shape(if lambda {
            Shape::Lam(ty, inner)
        } else {
            Shape::Pi(ty, inner)
        })
    }

    fn term(&mut self, tree: &Tree, scope: &mut Names) -> Made<u32> {
        let parts = match tree {
            Tree::Leaf(text) => return self.word(text, scope),
            Tree::Node(parts) => parts.as_slice(),
        };
        let Some((head, rest)) = parts.split_first() else {
            return bad("empty term", tree);
        };
        match (head.leaf().unwrap_or_default(), rest) {
            ("S", [level]) => {
                let level = self.universe(level)?;
                self.shape(Shape::Sort(level))
            }
            ("@", [name, levels @ ..]) => {
                let levels = levels.iter().map(|level| self.universe(level));
                let levels = levels.collect::<Made<_>>()?;
                self.shape(Shape::Const(name.leaf()?.into(), levels))
            }
            (".", [name, idx, value]) => {
                let value = self.term(value, scope)?;
                self.shape(Shape::Proj(name.leaf()?.into(), idx.number()?, value))
            }
            ("let", [name, ty, value, body]) => {
                let (ty, value) = (self.term(ty, scope)?, self.term(value, scope)?);
                scope.push(name.leaf()?.into());
                let body = self.term(body, scope)?;
                scope.pop();
                self.shape(Shape::Let(ty, value, body))
            }
            ("->", [last]) => self.term(last, scope),
            ("->", [first, rest @ ..]) => {
                let ty = self.term(first, scope)?;
                let arrow = Tree::Node([core::slice::from_ref(head), rest].concat());
                scope.push(String::new());
                let body = self.term(&arrow, scope)?;
                scope.pop();
                self.shape(Shape::Pi(ty, body))
            }
            (kind @ ("\\" | "!"), [binders @ .., body]) => {
                self.binders(binders, scope, kind == "\\", &mut |script, scope| {
                    script.term(body, scope)
                })
            }
            _ => {
                let mut whole = self.term(head, scope)?;
                for arg in rest {
                    let arg = self.term(arg, scope)?;
                    whole = self.shape(Shape::App(whole, arg))?;
                }
                Ok(whole)
            }
        }
    }

    fn closed(&mut self, tree: &Tree) -> Made<ExprId> {
        self.term(tree, &mut Vec::new()).map(ExprId)
    }

    fn item(&mut self, tree: &Tree) -> Made<Vec<Declaration>> {
        let parts = tree.list()?;
        if let [kind, name, params, rest @ ..] = parts
            && kind.leaf()? == "data"
        {
            return self.family(name.leaf()?, params, rest);
        }
        let (kind, name, tag, params, ty, value) = match parts {
            [kind, name, params, ty] => (kind, name, "", params, ty, None),
            [kind, name, tag, params, ty] if kind.leaf()? == "quot" => {
                (kind, name, tag.leaf()?, params, ty, None)
            }
            [kind, name, params, ty, value] => (kind, name, "", params, ty, Some(value)),
            _ => return bad("declaration", tree),
        };
        let header = DeclarationHeader {
            name: name.leaf()?.into(),
            level_params: params.words()?,
            ty: self.closed(ty)?,
        };
        let all = Vec::from([header.name.clone()]);
        let value = value.map(|value| self.closed(value)).transpose()?;
        let height = u32::try_from(self.items.len()).unwrap_or(0);
        Ok(Vec::from([match (kind.leaf()?, value) {
            ("axiom", None) => Declaration::Axiom {
                header,
                is_unsafe: false,
            },
            ("quot", None) => Declaration::Quot {
                header,
                kind: match tag {
                    "type" => QuotKind::Type,
                    "ctor" => QuotKind::Ctor,
                    "lift" => QuotKind::Lift,
                    _ => QuotKind::Ind,
                },
            },
            ("def", Some(value)) => Declaration::Definition {
                header,
                value,
                hints: ReducibilityHint::Regular(height),
                safety: Safety::Safe,
                all,
            },
            ("opaque", Some(value)) => Declaration::Opaque {
                header,
                value,
                is_unsafe: false,
                all,
            },
            ("thm", Some(value)) => Declaration::Theorem {
                header,
                value: Proof::Term(value),
                all,
            },
            _ => return bad("kind", tree),
        }]))
    }

    fn family(&mut self, name: &str, params: &Tree, rest: &[Tree]) -> Made<Vec<Declaration>> {
        let [np, ni, nested, flags, ty, ctors, recs] = rest else {
            return Err(alloc::format!("family {name}"));
        };
        let (np, ni, flags) = (np.number()?, ni.number()?, flags.leaf()?);
        let level_params = params.words()?;
        let all = Vec::from([String::from(name)]);
        let mut found = Vec::new();
        let mut names = Vec::new();
        for (cidx, ctor) in (0_u32..).zip(ctors.list()?) {
            let [own, fields, ty] = ctor.list()? else {
                return bad("constructor", ctor);
            };
            names.push(String::from(own.leaf()?));
            found.push(Declaration::Constructor {
                header: DeclarationHeader {
                    name: own.leaf()?.into(),
                    level_params: level_params.clone(),
                    ty: self.closed(ty)?,
                },
                is_unsafe: false,
                induct: name.into(),
                cidx,
                num_params: np,
                num_fields: fields.number()?,
            });
        }
        for rec in recs.list()? {
            found.push(self.recursor(rec, np, ni, &all)?);
        }
        let family = Declaration::Inductive {
            header: DeclarationHeader {
                name: name.into(),
                level_params,
                ty: self.closed(ty)?,
            },
            is_unsafe: false,
            num_params: np,
            num_indices: ni,
            num_nested: nested.number()?,
            all,
            ctors: names,
            is_rec: flags.contains('r'),
            is_reflexive: flags.contains('x'),
            flags: InductiveFlags::V310,
        };
        found.insert(0, family);
        Ok(found)
    }

    fn recursor(&mut self, tree: &Tree, np: u32, ni: u32, all: &[String]) -> Made<Declaration> {
        let [name, params, k, motives, minors, prefix, tail, rules] = tree.list()? else {
            return bad("recursor", tree);
        };
        let prefix = prefix.list()?;
        let ty = self.binders(prefix, &mut Vec::new(), false, &mut |script, scope| {
            script.term(tail, scope)
        })?;
        let mut made = Vec::new();
        for rule in rules.list()? {
            let [ctor, fields, body] = rule.list()? else {
                return bad("rule", rule);
            };
            let rhs = self.binders(prefix, &mut Vec::new(), true, &mut |script, scope| {
                script.term(body, scope)
            })?;
            made.push(RecursorRule {
                ctor: ctor.leaf()?.into(),
                nfields: fields.number()?,
                rhs: ExprId(rhs),
            });
        }
        Ok(Declaration::Recursor {
            header: DeclarationHeader {
                name: name.leaf()?.into(),
                level_params: params.words()?,
                ty: ExprId(ty),
            },
            is_unsafe: false,
            all: all.to_vec(),
            num_params: np,
            num_indices: ni,
            num_motives: motives.number()?,
            num_minors: minors.number()?,
            rules: made,
            k: k.leaf()? == "k",
        })
    }

    pub fn header_of(&mut self, at: usize) -> Option<&mut DeclarationHeader> {
        self.items.get_mut(at)?.first_mut().map(header)
    }

    pub fn header(&mut self) -> Option<&mut DeclarationHeader> {
        self.items.last_mut()?.first_mut().map(header)
    }
}

pub const fn header(decl: &mut Declaration) -> &mut DeclarationHeader {
    match decl {
        Declaration::Axiom { header, .. }
        | Declaration::Definition { header, .. }
        | Declaration::Theorem { header, .. }
        | Declaration::Opaque { header, .. }
        | Declaration::Quot { header, .. }
        | Declaration::Inductive { header, .. }
        | Declaration::Constructor { header, .. }
        | Declaration::Recursor { header, .. } => header,
    }
}

pub fn roots(decl: &mut Declaration) -> Vec<&mut ExprId> {
    match decl {
        Declaration::Definition { header, value, .. }
        | Declaration::Opaque { header, value, .. }
        | Declaration::Theorem {
            header,
            value: Proof::Term(value),
            ..
        } => Vec::from([value, &mut header.ty]),
        Declaration::Recursor { header, rules, .. } => {
            let rules = rules.iter_mut().map(|rule| &mut rule.rhs);
            rules.chain([&mut header.ty]).collect()
        }
        decl => Vec::from([&mut header(decl).ty]),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Accept,
    Reject,
    Limit,
}

impl Verdict {
    pub const fn agrees(self, other: Self) -> bool {
        matches!(
            (self, other),
            (Self::Limit, _)
                | (_, Self::Limit)
                | (Self::Accept, Self::Accept)
                | (Self::Reject, Self::Reject)
        )
    }
}

impl From<&Result<(), KernelError>> for Verdict {
    fn from(result: &Result<(), KernelError>) -> Self {
        match result {
            Ok(()) => Self::Accept,
            Err(
                KernelError::StepLimitExceeded
                | KernelError::DepthLimitExceeded
                | KernelError::ArenaExhausted
                | KernelError::NatLimitExceeded,
            ) => Self::Limit,
            Err(_) => Self::Reject,
        }
    }
}

pub trait Store {
    fn name(&mut self, name: &str) -> Option<NameId>;
    fn level(&mut self, level: Known) -> Option<LevelId>;
    fn args(&mut self, levels: &[LevelId]) -> Option<ConstArgsId>;
    fn nat(&mut self, value: Nat) -> Option<Literal>;
    fn text(&mut self, text: &str) -> Option<LitId>;
    fn push(&mut self, node: ExportNode) -> Option<ExportId>;
    fn resolve(&mut self, id: ExportId) -> Option<ExprId>;
}

struct Older {
    names: NameTable,
    levels: LevelArena,
    exprs: ExprArena,
}

impl Store for Older {
    fn name(&mut self, name: &str) -> Option<NameId> {
        self.names.intern(name)
    }

    fn level(&mut self, level: Known) -> Option<LevelId> {
        match level {
            Known::Zero => Some(self.levels.zero()),
            Known::Succ(inner) => self.levels.succ(inner),
            Known::Max(a, b) => self.levels.max(a, b),
            Known::IMax(a, b) => self.levels.imax(a, b),
            Known::Param(name) => self.levels.param(name),
        }
    }

    fn args(&mut self, levels: &[LevelId]) -> Option<ConstArgsId> {
        self.exprs.intern_levels(levels)
    }

    fn nat(&mut self, value: Nat) -> Option<Literal> {
        self.exprs.intern_nat(value)
    }

    fn text(&mut self, text: &str) -> Option<LitId> {
        self.exprs.intern_text(text.into())
    }

    fn push(&mut self, node: ExportNode) -> Option<ExportId> {
        self.exprs.push_export(node)
    }

    fn resolve(&mut self, id: ExportId) -> Option<ExprId> {
        self.exprs.resolve_export(id)
    }
}

impl Store for Tables {
    fn name(&mut self, name: &str) -> Option<NameId> {
        self.intern_name(name)
    }

    fn level(&mut self, level: Known) -> Option<LevelId> {
        self.push_level(level)
    }

    fn args(&mut self, levels: &[LevelId]) -> Option<ConstArgsId> {
        self.intern_levels(levels)
    }

    fn nat(&mut self, value: Nat) -> Option<Literal> {
        self.intern_nat(value)
    }

    fn text(&mut self, text: &str) -> Option<LitId> {
        self.intern_text(text)
    }

    fn push(&mut self, node: ExportNode) -> Option<ExportId> {
        self.push_export(node)
    }

    fn resolve(&mut self, id: ExportId) -> Option<ExprId> {
        self.resolve_export(id)
    }
}

pub struct Loaded<S> {
    pub store: S,
    universes: Vec<LevelId>,
    known: Vec<ExportId>,
}

impl<S: Store> Loaded<S> {
    pub const fn new(store: S) -> Self {
        Self {
            store,
            universes: Vec::new(),
            known: Vec::new(),
        }
    }

    fn universe(&self, at: usize) -> Option<LevelId> {
        self.universes.get(at).copied()
    }

    fn known(&self, at: u32) -> Option<ExportId> {
        self.known.get(usize::try_from(at).ok()?).copied()
    }

    pub fn load(&mut self, script: &Script) -> Option<()> {
        for level in script.levels.iter().skip(self.universes.len()) {
            let level = match level {
                Level::Zero => Known::Zero,
                Level::Succ(inner) => Known::Succ(self.universe(*inner)?),
                Level::Max(a, b) => Known::Max(self.universe(*a)?, self.universe(*b)?),
                Level::IMax(a, b) => Known::IMax(self.universe(*a)?, self.universe(*b)?),
                Level::Param(name) => Known::Param(self.store.name(name)?),
            };
            let made = self.store.level(level)?;
            self.universes.push(made);
        }
        for shape in script.shapes.iter().skip(self.known.len()) {
            let node = match shape {
                Shape::Var(idx) => ExportNode::BVar(*idx),
                Shape::Sort(level) => ExportNode::Sort(self.universe(*level)?),
                Shape::Const(name, levels) => {
                    let levels = levels.iter().map(|&level| self.universe(level));
                    let levels = levels.collect::<Option<Vec<_>>>()?;
                    ExportNode::Const(self.store.name(name)?, self.store.args(&levels)?)
                }
                Shape::App(a, b) => ExportNode::App(self.known(*a)?, self.known(*b)?),
                Shape::Lam(a, b) => ExportNode::Lam(self.known(*a)?, self.known(*b)?),
                Shape::Pi(a, b) => ExportNode::Forall(self.known(*a)?, self.known(*b)?),
                Shape::Let(a, b, c) => {
                    ExportNode::Let(self.known(*a)?, self.known(*b)?, self.known(*c)?)
                }
                Shape::Nat(value) => ExportNode::Lit(self.store.nat(value.clone())?),
                Shape::Str(text) => ExportNode::Lit(Literal::Str(self.store.text(text)?)),
                Shape::Bytes(text) => ExportNode::Lit(Literal::Bytes(self.store.text(text)?)),
                Shape::Proj(name, idx, value) => {
                    ExportNode::Proj(self.store.name(name)?, *idx, self.known(*value)?)
                }
            };
            let id = self.store.push(node)?;
            self.known.push(id);
        }
        Some(())
    }

    pub fn declarations(&mut self, item: &[Declaration]) -> Option<Vec<Declaration>> {
        let mut item = item.to_vec();
        for root in item.iter_mut().flat_map(roots) {
            *root = self.store.resolve(self.known(root.0)?)?;
        }
        Some(item)
    }
}

fn policy(script: &Script) -> AxiomPolicy {
    let names = script.items.iter().flatten().map(Declaration::name);
    AxiomPolicy::custom(names.map(String::from))
}

pub fn current(script: &Script, v320: bool) -> Option<Verdict> {
    let mut own = Loaded::new(Older {
        names: NameTable::new(),
        levels: LevelArena::with_limits(LIMITS),
        exprs: ExprArena::with_max_nodes(LIMITS.max_nodes),
    });
    let mut env = Environment::with_limits(policy(script), LIMITS);
    env.set_v320(v320);
    own.load(script)?;
    for item in &script.items {
        let mut item = own.declarations(item)?;
        let Older {
            names,
            levels,
            exprs,
        } = &mut own.store;
        let result = if matches!(item.first(), Some(Declaration::Inductive { .. })) {
            check_and_insert_inductive(&mut env, names, levels, exprs, item)
        } else {
            check_and_insert_decl(&mut env, names, levels, exprs, item.pop()?)
        };
        if result.is_err() {
            return Some(Verdict::from(&result));
        }
    }
    Some(Verdict::Accept)
}

#[derive(Clone, Copy, Debug)]
pub struct Setup {
    pub switches: Switches,
    pub limits: Limits,
    pub v320: bool,
    pub resets: bool,
}

impl Setup {
    pub const PLAIN: Self = Self {
        switches: Switches::ALL,
        limits: LIMITS,
        v320: false,
        resets: false,
    };
}

pub struct Session {
    pub own: Loaded<Tables>,
    pub checker: Checker,
    resets: bool,
}

impl Session {
    pub fn open(script: &Script, setup: Setup) -> Result<Self, KernelError> {
        let mut own = Loaded::new(Tables::new(setup.limits, LIMITS.max_nodes));
        own.load(script).ok_or(KernelError::ArenaExhausted)?;
        let checker = Checker::new(
            &mut own.store,
            policy(script),
            setup.limits,
            setup.switches,
            setup.v320,
        )?;
        Ok(Self {
            own,
            checker,
            resets: setup.resets,
        })
    }

    pub fn admit(&mut self, item: &[Declaration]) -> Result<(), KernelError> {
        let own = &mut self.own;
        let item = own.declarations(item).ok_or(KernelError::InvalidExpr)?;
        self.checker.admit(&mut own.store, &item)
    }

    pub fn run(&mut self, script: &Script) -> Result<(), KernelError> {
        script.items.iter().try_for_each(|item| self.admit(item))
    }

    pub fn enlist(&mut self, script: &Script) -> Result<(), KernelError> {
        for item in &script.items {
            let item = self.own.declarations(item);
            let item = item.ok_or(KernelError::InvalidExpr)?;
            self.checker.enlist(&mut self.own.store, &item)?;
        }
        Ok(())
    }

    fn run_later(&mut self, script: &Script) -> Result<(), KernelError> {
        let enlisted = self.enlist(script);
        let size = if self.resets { 1 } else { usize::MAX };
        let mut batches = self
            .checker
            .batches(0..usize::MAX, size, u32::MAX)
            .into_iter();
        if enlisted.is_err() {
            let mut inspector = self.checker.inspector(&self.own.store)?;
            let found = batches.try_for_each(|batch| inspector.inspect(batch));
            return found.map_err(|(_, err)| err).and(enlisted);
        }
        let mut worker = self.checker.worker(&self.own.store)?;
        let found = batches.map(|batch| worker.verify(batch).map_err(|(_, err)| err));
        let found = found.collect::<Result<_, _>>()?;
        self.checker.confirm(found)
    }
}

pub fn renewed(script: &Script, setup: Setup) -> Result<(), KernelError> {
    let later = Session::open(script, setup)?.run_later(script);
    let at_once = Session::open(script, setup)?.run(script);
    let verdicts = [&later, &at_once].map(Verdict::from);
    assert!(
        verdicts[0].agrees(verdicts[1]),
        "{setup:?} {later:?} {at_once:?}"
    );
    later
}

#[derive(Clone, Debug)]
pub struct Random(u64);

impl Random {
    pub const fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    pub fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        let limit = u64::try_from(limit.max(1)).unwrap_or(1);
        let next = (self.0 >> 11).checked_rem(limit).unwrap_or(0);
        usize::try_from(next).unwrap_or(0)
    }

    pub fn pick<T: Clone>(&mut self, items: &[T]) -> Made<T> {
        let at = self.below(items.len());
        items
            .get(at)
            .cloned()
            .ok_or_else(|| "nothing to pick".into())
    }
}

pub fn expand(text: &str, words: &[(&str, &str)]) -> String {
    let words: BTreeMap<_, _> = words.iter().copied().collect();
    let mut made = String::from(text);
    for (name, value) in words {
        made = made.replace(name, value);
    }
    made
}
