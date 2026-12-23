use std::fmt::Debug;

use proofseam_kcheck_core::env::Environment;
use proofseam_kcheck_core::expr::{Expr, ExprArena, ExprId, Literal};
use proofseam_kcheck_core::level::{Level, LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::nat::Nat;

#[derive(Clone, Debug, Eq, PartialEq)]
enum Payload {
    Inline,
    Levels(Option<Vec<LevelId>>),
    Nat(Option<Nat>),
    Text(Option<String>),
}

fn payload(exprs: &ExprArena, node: Expr) -> Payload {
    match node {
        Expr::Const { levels, .. } => {
            Payload::Levels(exprs.get_levels(levels).map(<[LevelId]>::to_vec))
        }
        Expr::Lit(Literal::Nat(id)) => Payload::Nat(exprs.get_nat_lit(id).cloned()),
        Expr::Lit(Literal::Str(id) | Literal::Bytes(id)) => {
            Payload::Text(exprs.get_str_lit(id).map(String::from))
        }
        _ => Payload::Inline,
    }
}

fn expression(exprs: &ExprArena, id: u32) -> Option<(Expr, Payload)> {
    let node = exprs.get(ExprId(id))?;
    Some((node, payload(exprs, node)))
}

fn collect<T>(len: usize, read: impl Fn(u32) -> Option<T>) -> Vec<Option<T>> {
    (0..u32::MAX).take(len).map(read).collect()
}

fn assert_retained<T: Debug + PartialEq>(
    kind: &str,
    before: &[Option<T>],
    read: impl Fn(u32) -> Option<T>,
    label: &str,
) {
    for (id, old) in (0..u32::MAX).zip(before) {
        assert!(old.is_some(), "{label}: {kind} {id} was missing");
        assert_eq!(old, &read(id), "{label}: {kind} {id} changed");
    }
}

pub struct Snapshot {
    env: Environment,
    names: Vec<Option<String>>,
    levels: Vec<Option<Level>>,
    exprs: Vec<Option<(Expr, Payload)>>,
}

impl Snapshot {
    pub fn take(
        env: &Environment,
        names: &NameTable,
        levels: &LevelArena,
        exprs: &ExprArena,
    ) -> Self {
        Self {
            env: env.clone(),
            names: collect(names.len(), |id| names.get(NameId(id)).map(String::from)),
            levels: collect(levels.len(), |id| levels.get(LevelId(id))),
            exprs: collect(exprs.len(), |id| expression(exprs, id)),
        }
    }

    pub fn assert_unchanged(
        &self,
        env: &Environment,
        names: &NameTable,
        levels: &LevelArena,
        exprs: &ExprArena,
        label: &str,
    ) {
        assert_eq!(
            format!("{:?}", self.env),
            format!("{env:?}"),
            "{label}: rejection changed the environment"
        );
        let name = |id| names.get(NameId(id)).map(String::from);
        assert_retained("name", &self.names, name, label);
        assert_retained("level", &self.levels, |id| levels.get(LevelId(id)), label);
        assert_retained("expression", &self.exprs, |id| expression(exprs, id), label);
    }
}
