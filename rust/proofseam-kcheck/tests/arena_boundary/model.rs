use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
use std::str::SplitAsciiWhitespace;

use proofseam_kcheck_core::expr::{BinderInfo, Expr, ExprArena, ExprId};
use proofseam_kcheck_core::level::{Level, LevelArena, LevelId, NameId};
use proofseam_kcheck_core::nat::Nat;

use super::Result;

pub(crate) fn hash_nat(nat: &Nat) -> u64 {
    BuildHasherDefault::<DefaultHasher>::default().hash_one(nat)
}

pub(crate) fn trim_u64_limbs(mut limbs: Vec<u64>) -> Vec<u64> {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    limbs
}

pub(crate) fn assert_nat_canonical(nat: &Nat, expected_trimmed: &[u64]) {
    if expected_trimmed.is_empty() {
        assert!(nat.is_zero(), "expected zero nat, got {nat:?}");
        assert_eq!(nat.as_limbs(), &[0_u64]);
        assert_eq!(nat.to_u64(), Some(0));
        assert_eq!(*nat, Nat::ZERO);
    } else {
        assert!(!nat.is_zero(), "expected nonzero nat, got zero");
        assert_eq!(nat.as_limbs(), expected_trimmed);
        assert_ne!(nat.as_limbs().last(), Some(&0));
        if let [single] = expected_trimmed {
            assert_eq!(nat.to_u64(), Some(*single));
        } else {
            assert_eq!(nat.to_u64(), None);
        }
    }
    assert_eq!(Nat::from_limbs(nat.as_limbs().to_vec()), *nat);
    let dec = nat.to_string();
    assert_eq!(Nat::parse_decimal_canonical(&dec), Ok(nat.clone()));
}

#[derive(Clone, Debug)]
pub(crate) enum ExportRec {
    NameStr {
        id: u64,
        pre: u64,
        empty: bool,
    },
    NameNum {
        id: u64,
        pre: u64,
    },
    LevelSucc {
        id: u64,
        inner: u64,
    },
    LevelParam {
        id: u64,
        name: u64,
    },
    LevelMax {
        id: u64,
        lhs: u64,
        rhs: u64,
    },
    LevelIMax {
        id: u64,
        lhs: u64,
        rhs: u64,
    },
    ExprBVar {
        id: u64,
        idx: u64,
    },
    ExprSort {
        id: u64,
        lvl: u64,
    },
    ExprConst {
        id: u64,
        name: u64,
        us: Vec<u64>,
    },
    ExprApp {
        id: u64,
        fn_idx: u64,
        arg_idx: u64,
    },
    ExprLam {
        id: u64,
        name: u64,
        ty: u64,
        body: u64,
    },
    ExprForall {
        id: u64,
        name: u64,
        ty: u64,
        body: u64,
    },
    ExprLet {
        id: u64,
        name: u64,
        ty: u64,
        val: u64,
        body: u64,
    },
    ExprProj {
        id: u64,
        type_name: u64,
        struct_idx: u64,
    },
    ExprMData {
        id: u64,
        inner: u64,
    },
}

impl ExportRec {
    pub(crate) fn to_ndjson(&self, fast_path: bool, ordinal: usize) -> String {
        match self {
            Self::NameStr { id, pre, empty } => {
                let part = if *empty {
                    String::new()
                } else {
                    format!("n{ordinal}")
                };
                format!(r#"{{"in":{id},"str":{{"pre":{pre},"str":"{part}"}}}}"#)
            }
            Self::NameNum { id, pre } => {
                format!(r#"{{"in":{id},"num":{{"pre":{pre},"i":{ordinal}}}}}"#)
            }
            Self::LevelSucc { id, inner } => format!(r#"{{"il":{id},"succ":{inner}}}"#),
            Self::LevelParam { id, name } => format!(r#"{{"il":{id},"param":{name}}}"#),
            Self::LevelMax { id, lhs, rhs } => format!(r#"{{"il":{id},"max":[{lhs},{rhs}]}}"#),
            Self::LevelIMax { id, lhs, rhs } => format!(r#"{{"il":{id},"imax":[{lhs},{rhs}]}}"#),
            Self::ExprBVar { id, idx } => format!(r#"{{"ie":{id},"bvar":{idx}}}"#),
            Self::ExprSort { id, lvl } => format!(r#"{{"ie":{id},"sort":{lvl}}}"#),
            Self::ExprConst { id, name, us } => {
                let list = us.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
                format!(r#"{{"ie":{id},"const":{{"name":{name},"us":[{list}]}}}}"#)
            }
            Self::ExprApp {
                id,
                fn_idx,
                arg_idx,
            } => {
                if fast_path {
                    format!(r#"{{"app":{{"arg":{arg_idx},"fn":{fn_idx}}},"ie":{id}}}"#)
                } else {
                    format!(r#"{{"ie":{id},"app":{{"fn":{fn_idx},"arg":{arg_idx}}}}}"#)
                }
            }
            Self::ExprLam { id, name, ty, body } => {
                if fast_path {
                    format!(
                        r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{body},"name":{name},"type":{ty}}}}}"#
                    )
                } else {
                    format!(
                        r#"{{"ie":{id},"lam":{{"name":{name},"type":{ty},"body":{body},"binderInfo":"default"}}}}"#
                    )
                }
            }
            Self::ExprForall { id, name, ty, body } => {
                if fast_path {
                    format!(
                        r#"{{"forallE":{{"binderInfo":"default","body":{body},"name":{name},"type":{ty}}},"ie":{id}}}"#
                    )
                } else {
                    format!(
                        r#"{{"ie":{id},"forallE":{{"name":{name},"type":{ty},"body":{body},"binderInfo":"default"}}}}"#
                    )
                }
            }
            Self::ExprLet {
                id,
                name,
                ty,
                val,
                body,
            } => format!(
                r#"{{"ie":{id},"letE":{{"name":{name},"type":{ty},"value":{val},"body":{body},"nondep":false}}}}"#
            ),
            Self::ExprProj {
                id,
                type_name,
                struct_idx,
            } => format!(
                r#"{{"ie":{id},"proj":{{"typeName":{type_name},"idx":0,"struct":{struct_idx}}}}}"#
            ),
            Self::ExprMData { id, inner } => {
                format!(r#"{{"ie":{id},"mdata":{{"data":{{}},"expr":{inner}}}}}"#)
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum ArenaOp {
    ExpBVar(u32),
    ExpApp(u32, u32),
    ExpLam(u32, u32),
    ExpForall(u32, u32),
    SesBVar(u32),
    SesApp(u32, u32),
    SesLam(u32, u32),
    SesForall(u32, u32),
    Rollback(usize),
    Evict,
}

pub(crate) struct Tokens<'a>(pub(crate) SplitAsciiWhitespace<'a>);

impl<'a> Tokens<'a> {
    pub(crate) fn word(&mut self) -> Result<&'a str> {
        self.0.next().ok_or_else(|| "truncated vector".into())
    }

    pub(crate) fn u64_val(&mut self) -> Result<u64> {
        Ok(self.word()?.parse()?)
    }

    pub(crate) fn u32_val(&mut self) -> Result<u32> {
        Ok(self.word()?.parse()?)
    }

    pub(crate) fn usize_val(&mut self) -> Result<usize> {
        Ok(self.word()?.parse()?)
    }

    pub(crate) fn bool_flag(&mut self) -> Result<bool> {
        match self.word()? {
            "0" => Ok(false),
            "1" => Ok(true),
            other => Err(format!("invalid boolean flag token: {other}").into()),
        }
    }

    pub(crate) fn u64_list(&mut self) -> Result<Vec<u64>> {
        let len = self.usize_val()?;
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.u64_val()?);
        }
        Ok(out)
    }

    pub(crate) fn export_rec(&mut self) -> Result<ExportRec> {
        match self.word()? {
            "ns" => Ok(ExportRec::NameStr {
                id: self.u64_val()?,
                pre: self.u64_val()?,
                empty: self.bool_flag()?,
            }),
            "nn" => Ok(ExportRec::NameNum {
                id: self.u64_val()?,
                pre: self.u64_val()?,
            }),
            "ls" => Ok(ExportRec::LevelSucc {
                id: self.u64_val()?,
                inner: self.u64_val()?,
            }),
            "lp" => Ok(ExportRec::LevelParam {
                id: self.u64_val()?,
                name: self.u64_val()?,
            }),
            "lm" => Ok(ExportRec::LevelMax {
                id: self.u64_val()?,
                lhs: self.u64_val()?,
                rhs: self.u64_val()?,
            }),
            "li" => Ok(ExportRec::LevelIMax {
                id: self.u64_val()?,
                lhs: self.u64_val()?,
                rhs: self.u64_val()?,
            }),
            "eb" => Ok(ExportRec::ExprBVar {
                id: self.u64_val()?,
                idx: self.u64_val()?,
            }),
            "es" => Ok(ExportRec::ExprSort {
                id: self.u64_val()?,
                lvl: self.u64_val()?,
            }),
            "ec" => Ok(ExportRec::ExprConst {
                id: self.u64_val()?,
                name: self.u64_val()?,
                us: self.u64_list()?,
            }),
            "ea" => Ok(ExportRec::ExprApp {
                id: self.u64_val()?,
                fn_idx: self.u64_val()?,
                arg_idx: self.u64_val()?,
            }),
            "el" => Ok(ExportRec::ExprLam {
                id: self.u64_val()?,
                name: self.u64_val()?,
                ty: self.u64_val()?,
                body: self.u64_val()?,
            }),
            "ef" => Ok(ExportRec::ExprForall {
                id: self.u64_val()?,
                name: self.u64_val()?,
                ty: self.u64_val()?,
                body: self.u64_val()?,
            }),
            "et" => Ok(ExportRec::ExprLet {
                id: self.u64_val()?,
                name: self.u64_val()?,
                ty: self.u64_val()?,
                val: self.u64_val()?,
                body: self.u64_val()?,
            }),
            "ep" => Ok(ExportRec::ExprProj {
                id: self.u64_val()?,
                type_name: self.u64_val()?,
                struct_idx: self.u64_val()?,
            }),
            "em" => Ok(ExportRec::ExprMData {
                id: self.u64_val()?,
                inner: self.u64_val()?,
            }),
            tag => Err(format!("unknown export record tag: {tag}").into()),
        }
    }

    pub(crate) fn arena_op(&mut self) -> Result<ArenaOp> {
        match self.word()? {
            "eb" => Ok(ArenaOp::ExpBVar(self.u32_val()?)),
            "ea" => Ok(ArenaOp::ExpApp(self.u32_val()?, self.u32_val()?)),
            "el" => Ok(ArenaOp::ExpLam(self.u32_val()?, self.u32_val()?)),
            "ef" => Ok(ArenaOp::ExpForall(self.u32_val()?, self.u32_val()?)),
            "sb" => Ok(ArenaOp::SesBVar(self.u32_val()?)),
            "sa" => Ok(ArenaOp::SesApp(self.u32_val()?, self.u32_val()?)),
            "sl" => Ok(ArenaOp::SesLam(self.u32_val()?, self.u32_val()?)),
            "sf" => Ok(ArenaOp::SesForall(self.u32_val()?, self.u32_val()?)),
            "rb" => Ok(ArenaOp::Rollback(self.usize_val()?)),
            "ev" => Ok(ArenaOp::Evict),
            tag => Err(format!("unknown arena op tag: {tag}").into()),
        }
    }
}

pub(crate) fn snapshot_expr_arena(arena: &ExprArena) -> Vec<Expr> {
    (0..arena.len())
        .filter_map(|i| u32::try_from(i).ok().and_then(|id| arena.get(ExprId(id))))
        .collect()
}

pub(crate) fn snapshot_level_arena(arena: &LevelArena) -> Vec<Level> {
    (0..arena.len())
        .filter_map(|i| u32::try_from(i).ok().and_then(|id| arena.get(LevelId(id))))
        .collect()
}

pub(crate) fn apply_expr_node(arena: &mut ExprArena, op: ArenaOp) -> Option<ExprId> {
    match op {
        ArenaOp::ExpBVar(k) | ArenaOp::SesBVar(k) => arena.bvar(k),
        ArenaOp::ExpApp(f, a) | ArenaOp::SesApp(f, a) => arena.app(ExprId(f), ExprId(a)),
        ArenaOp::ExpLam(t, b) | ArenaOp::SesLam(t, b) => {
            arena.lam(NameId(0), ExprId(t), ExprId(b), BinderInfo::Default)
        }
        ArenaOp::ExpForall(t, b) | ArenaOp::SesForall(t, b) => {
            arena.forall(NameId(0), ExprId(t), ExprId(b), BinderInfo::Default)
        }
        ArenaOp::Rollback(_) | ArenaOp::Evict => None,
    }
}

pub(crate) fn apply_level_node(arena: &mut LevelArena, op: ArenaOp) -> Option<LevelId> {
    let shift = |x: u32| LevelId(x.saturating_add(1));
    match op {
        ArenaOp::ExpBVar(k) | ArenaOp::SesBVar(k) => arena.param(NameId(k.saturating_add(1))),
        ArenaOp::ExpApp(f, a) | ArenaOp::SesApp(f, a) => arena.max(shift(f), shift(a)),
        ArenaOp::ExpLam(t, b) | ArenaOp::SesLam(t, b) => arena.imax(shift(t), shift(b)),
        ArenaOp::ExpForall(t, b) | ArenaOp::SesForall(t, b) => arena.max(shift(b), shift(t)),
        ArenaOp::Rollback(_) | ArenaOp::Evict => None,
    }
}
