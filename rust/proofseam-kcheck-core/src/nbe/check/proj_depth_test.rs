use alloc::format;

use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{LIMITS as PLAIN, Made, Script, Session, Setup};
use super::super::state::{Core, Mode, Switches};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Scope, Val};
use crate::level::NameId;
use crate::limits::Limits;

const REC_SCRIPT: &str = "\
(data S () 0 0 0 r Type ((S.mk 1 (-> S S)))\n\
 ((S.rec (u) n 1 1 ((m (-> S (S u))) (i (! (x S) (ih (m x)) (m (S.mk x)))))\n\
  (! (t S) (m t)) ((S.mk 1 (\\ (x S) (i x ((@ S.rec u) m i x))))))))\n\
(axiom a () S)\n\
(axiom b () S)\n\
(def aAlias () S a)\n\
(axiom f () (-> S S))\n";

const PAIR_SCRIPT: &str = "\
(data Nat () 0 0 0 r Type ((Nat.zero 0 Nat) (Nat.succ 1 (-> Nat Nat)))\n\
 ((Nat.rec (u) n 1 2 ((m (-> Nat (S u))) (z (m Nat.zero)) (s (! (n Nat) (ih (m n)) (m (Nat.succ n)))))\n\
  (! (t Nat) (m t)) ((Nat.zero 0 z) (Nat.succ 1 (\\ (n Nat) (s n ((@ Nat.rec u) m z s n))))))))\n\
(data P () 0 0 0 r Type ((P.mk 2 (-> P Nat P)))\n\
 ((P.rec (u) n 1 1 ((m (-> P (S u))) (i (! (x P) (n Nat) (ih (m x)) (m (P.mk x n)))))\n\
  (! (t P) (m t)) ((P.mk 2 (\\ (x P) (n Nat) (i x n ((@ P.rec u) m i x))))))))\n\
(axiom p0 () P)\n";

const STUCK_SCRIPT: &str = "\
(data False () 0 0 0 - Prop ()\n\
 ((False.rec (u) n 1 0 ((m (-> False (S u)))) (! (t False) (m t)) ())))\n\
(data Bool () 0 0 0 - Type ((Bool.false 0 Bool) (Bool.true 0 Bool))\n\
 ((Bool.rec (u) n 1 2 ((m (-> Bool (S u))) (i0 (m Bool.false)) (i1 (m Bool.true)))\n\
  (! (t Bool) (m t)) ((Bool.false 0 i0) (Bool.true 0 i1)))))\n\
(data Eq (u) 2 1 0 - (! (A (S u)) (-> A A Prop))\n\
 ((Eq.refl 0 (! (A (S u)) (x A) ((@ Eq u) A x x))))\n\
 ((Eq.rec (v u) k 1 1 ((A (S u)) (x A) (m (! (y A) (-> ((@ Eq u) A x y) (S v)))) (i (m x ((@ Eq.refl u) A x))))\n\
  (! (y A) (e ((@ Eq u) A x y)) (m y e))\n\
  ((Eq.refl 0 i)))))\n\
(data Gate () 0 0 0 rx Prop ((Gate.mk 1 (-> (-> False Gate) Gate)))\n\
 ((Gate.rec (u) n 1 1 ((m (-> Gate (S u))) (i (! (f (-> False Gate)) (ih (! (x False) (m (f x)))) (m (Gate.mk f)))))\n\
  (! (t Gate) (m t))\n\
  ((Gate.mk 1 (\\ (f (-> False Gate)) (i f (\\ (x False) ((@ Gate.rec u) m i (f x))))))))))\n\
(def eval () (-> Gate Bool) (\\ (g Gate) ((@ Gate.rec 1) (\\ (t Gate) Bool) (\\ (f (-> False Gate)) (\\ (ih (-> False Bool)) Bool.false)) g)))\n\
(def open () Gate (Gate.mk (\\ (f False) ((@ False.rec 0) (\\ (x False) Gate) f))))\n\
(opaque seed () Gate open)\n\
(def a () Bool (eval seed))\n\
(def b () Bool (eval open))\n\
(def c () Bool Bool.false)\n\
(def QEq () Prop ((@ Eq 1) Bool a b))\n\
(def QEq2 () Prop ((@ Eq 1) Bool a c))\n\
(def gate () (-> QEq Type) (\\ (h QEq) ((((((@ Eq.rec 2 1) Bool a) (\\ (x Bool) (\\ (e ((@ Eq 1) Bool a x)) Type))) Prop) b) h)))\n\
(data Owner () 1 0 0 - (! (h QEq) (gate h))\n\
 ((Owner.mk 1 (! (h QEq) (bit Bool) (Owner h))))\n\
 ((Owner.rec () n 1 1 ((h QEq) (m (-> (Owner h) Prop)) (i (! (bit Bool) (m (Owner.mk h bit)))))\n\
  (! (t (Owner h)) (m t)) ((Owner.mk 1 (\\ (bit Bool) (i bit)))))))\n\
(data Wrap () 0 0 0 r Type ((Wrap.mk 1 (-> Wrap Wrap)))\n\
 ((Wrap.rec (u) n 1 1 ((m (-> Wrap (S u))) (i (! (x Wrap) (ih (m x)) (m (Wrap.mk x)))))\n\
  (! (t Wrap) (m t)) ((Wrap.mk 1 (\\ (x Wrap) (i x ((@ Wrap.rec u) m i x))))))))\n\
(thm aEq () ((@ Eq 1) Bool a Bool.false)\n\
 ((@ Gate.rec 0) (\\ (g Gate) ((@ Eq 1) Bool (eval g) Bool.false))\n\
  (\\ (f (-> False Gate)) (\\ (ih (! (x False) ((@ Eq 1) Bool (eval (f x)) Bool.false))) ((@ Eq.refl 1) Bool Bool.false))) seed))\n\
(opaque w () QEq2 aEq)\n\
(def asProp () (-> QEq Prop) (\\ (h QEq) (Owner h)))\n\
(def stuckOwner () Prop (asProp w))\n\
(axiom stuckVal () stuckOwner)\n";

fn with_core<T>(
    script: &Script,
    limits: Limits,
    switches: Switches,
    work: impl FnOnce(&mut Core<'_>) -> Res<T>,
) -> Made<T> {
    let mut session = Session::open(script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(script).map_err(|err| format!("{err:?}"))?;
    let mut out = Err(Fail::Invalid.into());
    session
        .checker
        .inside(&mut session.own.store, |base| {
            let mut core = Core::new(base.tables, base.library, limits, switches, base.v320, None);
            core.look_back(base.visible);
            out = work(&mut core);
            assert_eq!(
                (
                    core.depth,
                    core.elided_depth,
                    core.outer_eval_frames,
                    core.args.len(),
                    core.heap.vars_len()
                ),
                (0, 0, 0, 0, 0)
            );
            assert!(!core.speculating);
        })
        .map_err(|err| format!("{err:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}

fn named(core: &Core<'_>, text: &str) -> Res<NameId> {
    core.names.lookup(text).ok_or_else(|| Fail::Invalid.into())
}

fn const_term(core: &mut Core<'_>, text: &str) -> Res<TermId> {
    let name = named(core, text)?;
    core.make(Node::Const { name, levels: 0 })
}

fn const_val(core: &mut Core<'_>, text: &str) -> Res<Val> {
    let name = named(core, text)?;
    core.heap.make(Cell::Const { name, levels: 0 })
}

fn proj_term_chain(
    core: &mut Core<'_>,
    name: NameId,
    mut cur: TermId,
    depth: usize,
) -> Res<TermId> {
    for _ in 0..depth {
        cur = core.make(Node::Proj {
            name,
            idx: 0,
            value: cur,
        })?;
    }
    Ok(cur)
}

fn proj_val_chain(core: &mut Core<'_>, name: NameId, mut cur: Val, depth: usize) -> Res<Val> {
    for _ in 0..depth {
        cur = core.heap.make(Cell::Proj {
            name,
            idx: 0,
            value: cur,
        })?;
    }
    Ok(cur)
}

#[test]
fn deep_projection_chains_succeed_with_constant_depth_across_all_passes() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    for (depth, max_depth) in [(515_usize, 512_u32), (32_770_usize, 32_768_u32)] {
        for switches in [Switches::ALL, Switches::NONE] {
            let limits = Limits {
                max_depth: if depth == 32_770 { 16 } else { max_depth },
                max_steps: 1 << 24,
                max_nodes: 1 << 20,
            };
            with_core(&script, limits, switches, |core| {
                let s_name = named(core, "S")?;
                let s_ty = const_val(core, "S")?;
                let a_term = const_term(core, "a")?;
                let f_term = const_term(core, "f")?;
                let a_alias_val = const_val(core, "aAlias")?;
                let a_val = const_val(core, "a")?;
                let b_val = const_val(core, "b")?;
                let f_val = const_val(core, "f")?;
                let applied_a = core.heap.app(f_val, a_val)?;
                let applied_alias = core.heap.app(f_val, a_alias_val)?;
                let applied_b = core.heap.app(f_val, b_val)?;

                let t_chain = proj_term_chain(core, s_name, a_term, depth)?;
                let typed = core.check(t_chain, &Scope::empty(), true)?;
                assert_eq!(typed.ty, s_ty);

                let v_chain = proj_val_chain(core, s_name, a_val, depth)?;
                assert_eq!(core.infer(v_chain)?, s_ty);
                assert_eq!(core.whnf(v_chain, Mode::Full)?, v_chain);
                assert_eq!(core.whnf(v_chain, Mode::Core)?, v_chain);
                assert_eq!(core.whnf(v_chain, Mode::Cheap)?, v_chain);
                assert_eq!(core.quote(v_chain)?, t_chain);

                let lhs = proj_val_chain(core, s_name, applied_a, depth)?;
                let rhs = proj_val_chain(core, s_name, applied_alias, depth)?;
                let diff = proj_val_chain(core, s_name, applied_b, depth)?;
                assert!(core.conv(lhs, rhs)?);
                assert!(!core.conv(lhs, diff)?);

                let app_term = core.make(Node::App(f_term, a_term))?;
                let f_chain = proj_term_chain(core, s_name, app_term, depth)?;
                assert_eq!(core.check(f_chain, &Scope::empty(), false)?.ty, s_ty);
                Ok(())
            })?;
        }
    }
    Ok(())
}

#[test]
fn speculative_and_pending_projection_chains_preserve_exact_depth_checks() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let limits = Limits {
            max_depth: 4,
            ..PLAIN
        };
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let a_term = const_term(core, "a")?;
            let a_val = const_val(core, "a")?;
            let b_val = const_val(core, "b")?;
            let t_chain = proj_term_chain(core, s_name, a_term, 16)?;
            let v_chain = proj_val_chain(core, s_name, a_val, 16)?;
            let v_diff = proj_val_chain(core, s_name, b_val, 16)?;

            for pending in [false, true] {
                if pending {
                    core.caches.begin_pending();
                }
                let before = (core.steps, core.heap.size());
                assert_eq!(
                    core.attempt(64, |c| c
                        .check(t_chain, &Scope::empty(), true)
                        .map(|t| t.ty)),
                    Ok(None)
                );
                assert_eq!(core.steps.saturating_sub(before.0), 4);
                assert_eq!(core.heap.size(), before.1);

                let before = core.steps;
                assert_eq!(core.attempt(64, |c| c.infer(v_chain)), Ok(None));
                assert_eq!(core.steps.saturating_sub(before), 4);

                let before = core.steps;
                assert_eq!(core.attempt(64, |c| c.whnf(v_chain, Mode::Full)), Ok(None));
                assert_eq!(core.steps.saturating_sub(before), 4);

                let before = core.steps;
                assert_eq!(core.attempt(64, |c| c.whnf(v_chain, Mode::Cheap)), Ok(None));
                assert_eq!(core.steps.saturating_sub(before), 4);

                let before = core.steps;
                assert_eq!(core.attempt(64, |c| c.quote(v_chain)), Ok(None));
                assert_eq!(core.steps.saturating_sub(before), 5);

                let before = core.steps;
                assert_eq!(core.attempt(64, |c| c.conv(v_chain, v_diff)), Ok(None));
                assert!(core.steps.saturating_sub(before) <= 64);

                if pending {
                    assert_eq!(
                        core.check(t_chain, &Scope::empty(), true).map(|t| t.ty),
                        Err(Code::DEPTH)
                    );
                    assert_eq!(core.infer(v_chain), Err(Code::DEPTH));
                    assert_eq!(core.whnf(v_chain, Mode::Full), Err(Code::DEPTH));
                    assert_eq!(core.whnf(v_chain, Mode::Cheap), Err(Code::DEPTH));
                    assert_eq!(core.quote(v_chain), Err(Code::DEPTH));
                    core.caches.end_pending();
                }
            }
            assert!(core.check(t_chain, &Scope::empty(), true).is_ok());
            assert!(core.infer(v_chain).is_ok());
            assert!(core.whnf(v_chain, Mode::Full).is_ok());
            assert!(core.quote(v_chain).is_ok());
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn projection_frame_stacks_enforce_shared_max_nodes_budget() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let limits = Limits {
            max_depth: 16,
            max_nodes: 1 << 16,
            max_steps: 1 << 16,
        };
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let a_term = const_term(core, "a")?;
            let a_val = const_val(core, "a")?;
            let t_chain = proj_term_chain(core, s_name, a_term, 40)?;
            let v_chain = proj_val_chain(core, s_name, a_val, 40)?;
            core.limits.max_nodes = 24;
            assert_eq!(
                core.check(t_chain, &Scope::empty(), true).map(|t| t.ty),
                Err(Fail::Nodes.into())
            );
            assert_eq!(core.infer(v_chain), Err(Fail::Nodes.into()));
            assert_eq!(core.whnf(v_chain, Mode::Full), Err(Fail::Nodes.into()));
            assert_eq!(core.quote(v_chain), Err(Fail::Nodes.into()));
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn congruent_proj_recovers_when_constructors_cancel_ignored_fields() -> Made<()> {
    let script = Script::parse(PAIR_SCRIPT)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let limits = Limits {
            max_depth: 16,
            max_steps: 1 << 20,
            max_nodes: 1 << 18,
        };
        with_core(&script, limits, switches, |core| {
            let p_name = named(core, "P")?;
            let p0 = const_val(core, "p0")?;
            let mk = const_val(core, "P.mk")?;
            let zero = const_val(core, "Nat.zero")?;
            let succ = const_val(core, "Nat.succ")?;
            let one = core.heap.app(succ, zero)?;
            let left_base = core.heap.apply(mk, &[zero, p0])?;
            let right_base = core.heap.apply(mk, &[one, p0])?;
            let lhs = proj_val_chain(core, p_name, left_base, 64)?;
            let rhs = proj_val_chain(core, p_name, right_base, 64)?;
            assert!(core.conv(lhs, rhs)?);
            let wrong_base = core.heap.apply(mk, &[zero, left_base])?;
            let wrong = proj_val_chain(core, p_name, wrong_base, 64)?;
            assert!(!core.conv(lhs, wrong)?);
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn deep_projection_preserves_non_sort_is_prop_rejection() -> Made<()> {
    let script = Script::parse(STUCK_SCRIPT)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let limits = Limits {
            max_depth: 16,
            max_steps: 1 << 20,
            max_nodes: 1 << 18,
        };
        with_core(&script, limits, switches, |core| {
            let owner = named(core, "Owner")?;
            let wrap = named(core, "Wrap")?;
            let stuck_term = const_term(core, "stuckVal")?;
            let stuck_val = const_val(core, "stuckVal")?;
            let base_t = core.make(Node::Proj {
                name: owner,
                idx: 0,
                value: stuck_term,
            })?;
            let base_v = core.heap.make(Cell::Proj {
                name: owner,
                idx: 0,
                value: stuck_val,
            })?;
            let t_chain = proj_term_chain(core, wrap, base_t, 64)?;
            let v_chain = proj_val_chain(core, wrap, base_v, 64)?;
            assert!(matches!(
                core.check(t_chain, &Scope::empty(), true)
                    .err()
                    .map(|c| c.fail(0)),
                Some(Fail::NotSort(_))
            ));
            assert!(matches!(
                core.infer(v_chain).err().map(|c| c.fail(0)),
                Some(Fail::NotSort(_))
            ));
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn deep_projection_preserves_switch_monotonicity_across_all_three_limits() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    let measure = |on: Switches| -> Made<(u64, u32, u32)> {
        let probe = |limits: Limits| -> Made<Res<()>> {
            let base = Limits {
                max_steps: 1 << 20,
                max_nodes: 1 << 18,
                max_depth: 1 << 12,
            };
            let mut result = Ok(());
            with_core(&script, base, on, |core| {
                let s_name = named(core, "S")?;
                let a_term = const_term(core, "a")?;
                let t_chain = proj_term_chain(core, s_name, a_term, 64)?;
                let a_val = const_val(core, "a")?;
                let v_chain = proj_val_chain(core, s_name, a_val, 64)?;
                core.limits = limits;
                core.ceiling = limits.max_steps;
                result = core
                    .check(t_chain, &Scope::empty(), true)
                    .and_then(|_| core.infer(v_chain))
                    .and_then(|_| core.whnf(v_chain, Mode::Full))
                    .and_then(|_| core.quote(v_chain))
                    .map(|_| ());
                Ok(())
            })?;
            Ok(result)
        };
        let cliff = |high: u64, err: Code, make: &dyn Fn(u64) -> Limits| -> Made<u64> {
            let (mut lo, mut hi) = (0_u64, high);
            while lo < hi {
                let mid = lo.midpoint(hi);
                match probe(make(mid))? {
                    Ok(()) => hi = mid,
                    Err(code) if code == err => lo = mid.saturating_add(1),
                    Err(other) => return Err(format!("unexpected {other:?} at {mid}")),
                }
            }
            assert_eq!(probe(make(lo))?, Ok(()));
            if lo > 0 {
                assert_eq!(probe(make(lo.saturating_sub(1)))?, Err(err));
            }
            Ok(lo)
        };
        let base = Limits {
            max_steps: 1 << 20,
            max_nodes: 1 << 18,
            max_depth: 1 << 12,
        };
        let steps = cliff(base.max_steps, Code::STEPS, &|max_steps| Limits {
            max_steps,
            ..base
        })?;
        let nodes = cliff(u64::from(base.max_nodes), Fail::Nodes.into(), &|n| Limits {
            max_nodes: u32::try_from(n).unwrap_or(u32::MAX),
            ..base
        })?;
        let depth = cliff(u64::from(base.max_depth), Code::DEPTH, &|n| Limits {
            max_depth: u32::try_from(n).unwrap_or(u32::MAX),
            ..base
        })?;
        Ok((
            steps,
            u32::try_from(nodes).unwrap_or(u32::MAX),
            u32::try_from(depth).unwrap_or(u32::MAX),
        ))
    };
    let all = measure(Switches::ALL)?;
    let none = measure(Switches::NONE)?;
    assert!(
        all.0 <= none.0 && all.1 <= none.1 && all.2 <= none.2,
        "ALL={all:?} NONE={none:?}"
    );
    Ok(())
}

#[test]
fn speculative_proj_comparison_matches_depth_and_step_bounds() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    let measure = |on: Switches| -> Made<(u64, usize, usize)> {
        let mut out = (0_u64, 0_usize, 0_usize);
        let limits = Limits {
            max_depth: 4,
            max_steps: 1 << 16,
            max_nodes: 1 << 16,
        };
        with_core(&script, limits, on, |core| {
            let s_name = named(core, "S")?;
            let a_val = const_val(core, "a")?;
            let b_val = const_val(core, "b")?;
            let lhs = proj_val_chain(core, s_name, a_val, 32)?;
            let rhs = proj_val_chain(core, s_name, b_val, 32)?;
            let before_steps = core.steps;
            let before_heap = core.heap.size();
            let before_cache: usize = core.caches.held().into_iter().sum();
            let res = core.attempt(128, |c| c.conv(lhs, rhs))?;
            assert_eq!(res, None);
            out = (
                core.steps.saturating_sub(before_steps),
                core.heap.size().saturating_sub(before_heap),
                core.caches
                    .held()
                    .into_iter()
                    .sum::<usize>()
                    .saturating_sub(before_cache),
            );
            Ok(())
        })?;
        Ok(out)
    };
    let all = measure(Switches::ALL)?;
    let none = measure(Switches::NONE)?;
    assert!(
        all.0 <= none.0 && all.1 <= none.1,
        "ALL={all:?} NONE={none:?}"
    );
    Ok(())
}

#[test]
fn speculative_proj_exact_parity_with_origin_main_bounds() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let limits = Limits {
            max_depth: 4,
            max_steps: 1 << 16,
            max_nodes: 1 << 16,
        };
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let a_term = const_term(core, "a")?;
            let a_val = const_val(core, "a")?;
            let b_val = const_val(core, "b")?;
            let t_pass = proj_term_chain(core, s_name, a_term, 3)?;
            let t_fail = proj_term_chain(core, s_name, a_term, 4)?;
            let v_three = proj_val_chain(core, s_name, a_val, 3)?;
            let v_four = proj_val_chain(core, s_name, a_val, 4)?;
            let v_five = proj_val_chain(core, s_name, a_val, 5)?;
            let v_diff_one = proj_val_chain(core, s_name, b_val, 1)?;
            let v_one = proj_val_chain(core, s_name, a_val, 1)?;
            let v_diff_five = proj_val_chain(core, s_name, b_val, 5)?;

            assert_eq!(
                core.attempt(64, |c| c.check(t_fail, &Scope::empty(), true).map(|t| t.ty))?,
                None
            );
            assert_eq!(core.attempt(64, |c| c.infer(v_four))?, None);
            assert_eq!(core.attempt(64, |c| c.quote(v_four))?, None);
            assert_eq!(core.attempt(64, |c| c.whnf(v_five, Mode::Full))?, None);
            assert_eq!(core.attempt(128, |c| c.conv(v_five, v_diff_five))?, None);

            assert!(
                core.attempt(64, |c| c.check(t_pass, &Scope::empty(), true).map(|t| t.ty))?
                    .is_some()
            );
            assert!(core.attempt(64, |c| c.infer(v_three))?.is_some());
            assert!(core.attempt(64, |c| c.quote(v_three))?.is_some());
            assert!(core.attempt(64, |c| c.whnf(v_three, Mode::Full))?.is_some());
            assert_eq!(
                core.attempt(128, |c| c.conv(v_one, v_diff_one))?,
                Some(false)
            );
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn nested_eval_and_proj_share_aggregate_live_frame_budget() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let limits = Limits {
            max_depth: 16,
            max_nodes: 1 << 16,
            max_steps: 1 << 16,
        };
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let a_term = const_term(core, "a")?;
            let s_ty = const_term(core, "S")?;
            let b0 = core.make(Node::BVar(0))?;
            let mut inner = a_term;
            for _ in 0..12 {
                inner = core.make(Node::Proj {
                    name: s_name,
                    idx: 0,
                    value: inner,
                })?;
            }
            let mut wrapped = inner;
            for _ in 0..10 {
                wrapped = core.make(Node::Let(s_ty, wrapped, b0))?;
            }
            core.limits.max_nodes = 20;
            assert_eq!(core.eval(wrapped, &Scope::empty()), Err(Fail::Nodes.into()));
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn ordinary_proj_walk_preserves_nested_attempt_logical_depth() -> Made<()> {
    let text = format!(
        "{REC_SCRIPT}\
         (def g () (-> S Type) (\\ (x S) S))\n\
         (axiom k () (-> (g (f (f (f (f (f (f (f a)))))))) S))\n\
         (axiom w () (g (f (f (f (f (f (f (f b)))))))))\n"
    );
    let script = Script::parse(&text)?;
    let limits = Limits {
        max_depth: 16,
        max_steps: 1 << 16,
        max_nodes: 1 << 16,
    };
    let build = |core: &mut Core<'_>| -> Res<TermId> {
        let s_name = named(core, "S")?;
        let k_term = const_term(core, "k")?;
        let w_term = const_term(core, "w")?;
        let applied = core.make(Node::App(k_term, w_term))?;
        proj_term_chain(core, s_name, applied, 6)
    };
    let measure = |on: Switches| -> Made<(u64, u32, usize, usize)> {
        let mut out = (0_u64, 0_u32, 0_usize, 0_usize);
        with_core(&script, limits, on, |core| {
            let term = build(core)?;
            let before_steps = core.steps;
            let before_held: usize = core.caches.held().into_iter().sum();
            let _ = core.check(term, &Scope::empty(), true)?;
            let steps = core.steps.saturating_sub(before_steps);
            let held = core
                .caches
                .held()
                .into_iter()
                .sum::<usize>()
                .saturating_sub(before_held);
            let conv_cap = core.caches.conv.size();
            let base = Limits {
                max_depth: 16,
                max_steps: 1 << 16,
                max_nodes: 1 << 16,
            };
            let mut lo = 0_u32;
            let mut hi = 1_024_u32;
            while lo < hi {
                let mid = lo.midpoint(hi);
                let ok = with_core(&script, base, on, |probe| {
                    let probe_term = build(probe)?;
                    probe.limits.max_nodes = mid;
                    Ok(probe.check(probe_term, &Scope::empty(), true).is_ok())
                })
                .unwrap_or(false);
                if ok {
                    hi = mid;
                } else {
                    lo = mid.saturating_add(1);
                }
            }
            out = (steps, lo, held, conv_cap);
            Ok(())
        })?;
        Ok(out)
    };
    let all = measure(Switches::ALL)?;
    let none = measure(Switches::NONE)?;
    assert!(
        all.0 <= 1_070 && none.0 <= 1_079,
        "ALL={all:?} NONE={none:?}"
    );
    assert!(all.1 <= 31 && none.1 <= 32, "ALL={all:?} NONE={none:?}");
    assert!(
        all.0 <= none.0 && all.1 <= none.1,
        "ALL={all:?} NONE={none:?}"
    );
    assert!(all.2 <= 19, "ALL={all:?}");
    assert!(all.3 <= 64, "ALL={all:?}");
    Ok(())
}

#[test]
fn warm_cache_proj_unwind_charges_tick_at_exact_step_budget() -> Made<()> {
    let text = format!(
        "{REC_SCRIPT}\
         (def idS () (-> S S) (\\ (x S) x))\n"
    );
    let script = Script::parse(&text)?;
    let limits = Limits {
        max_depth: 64,
        max_steps: 1 << 16,
        max_nodes: 1 << 16,
    };
    with_core(&script, limits, Switches::ALL, |core| {
        let s_name = named(core, "S")?;
        let mk = const_val(core, "S.mk")?;
        let id_s = const_val(core, "idS")?;
        let a_val = const_val(core, "a")?;
        let app = core.heap.app(id_s, a_val)?;
        assert_eq!(core.whnf(app, Mode::Full)?, a_val);
        let wrapped = core.heap.app(mk, app)?;
        let chain2 = proj_val_chain(core, s_name, wrapped, 2)?;
        assert_eq!(core.attempt(2, |c| c.whnf(chain2, Mode::Full))?, None);
        assert_eq!(
            core.attempt(3, |c| c.whnf(chain2, Mode::Full))?,
            Some(chain2)
        );
        Ok(())
    })?;
    with_core(&script, limits, Switches::ALL, |core| {
        let s_name = named(core, "S")?;
        let mk = const_val(core, "S.mk")?;
        let id_s = const_val(core, "idS")?;
        let a_val = const_val(core, "a")?;
        let before_warm: usize = core.caches.held().into_iter().sum();
        let app = core.heap.app(id_s, a_val)?;
        assert_eq!(core.whnf(app, Mode::Full)?, a_val);
        let wrapped = core.heap.app(mk, app)?;
        let chain1024 = proj_val_chain(core, s_name, wrapped, 1_024)?;
        core.limits.max_depth = 2_048;
        assert_eq!(
            core.attempt(1_024, |c| c.whnf(chain1024, Mode::Full))?,
            None
        );
        let held_after = core
            .caches
            .held()
            .into_iter()
            .sum::<usize>()
            .saturating_sub(before_warm);
        assert_eq!(held_after, 1, "held_after={held_after}");
        assert_eq!(
            core.attempt(1_025, |c| c.whnf(chain1024, Mode::Full))?,
            Some(chain1024)
        );
        assert_eq!(core.whnf(chain1024, Mode::Full)?, chain1024);
        Ok(())
    })?;
    Ok(())
}

#[test]
fn elided_proj_depth_constrains_nested_attempt_end_to_end() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    let limits = Limits {
        max_depth: 64,
        max_steps: 1 << 16,
        max_nodes: 1 << 16,
    };
    for switches in [Switches::ALL, Switches::NONE] {
        let mut inner_steps = 0_u64;
        let mut deep_steps = 0_u64;
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let f_val = const_val(core, "f")?;
            let mut left = const_val(core, "a")?;
            let mut right = const_val(core, "b")?;
            for _ in 0..7 {
                left = core.heap.app(f_val, left)?;
                right = core.heap.app(f_val, right)?;
            }
            let lhs = proj_val_chain(core, s_name, left, 8)?;
            let rhs = proj_val_chain(core, s_name, right, 8)?;
            core.limits.max_depth = 10;
            let before = core.steps;
            assert!(!core.conv(lhs, rhs)?);
            deep_steps = core.steps.saturating_sub(before);
            Ok(())
        })?;
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let f_val = const_val(core, "f")?;
            let mut left = const_val(core, "a")?;
            let mut right = const_val(core, "b")?;
            for _ in 0..7 {
                left = core.heap.app(f_val, left)?;
                right = core.heap.app(f_val, right)?;
            }
            let lhs = proj_val_chain(core, s_name, left, 8)?;
            let rhs = proj_val_chain(core, s_name, right, 8)?;
            core.limits.max_depth = 64;
            let before = core.steps;
            assert!(!core.conv(lhs, rhs)?);
            inner_steps = core.steps.saturating_sub(before);
            Ok(())
        })?;
        assert!(deep_steps > 0 && inner_steps > 0);
        with_core(&script, limits, switches, |core| {
            core.nested(|c, _| {
                c.elided_depth = 5;
                c.limits.max_depth = 7;
                assert_eq!(c.attempt(64, Core::enter)?, Some(()));
                c.limits.max_depth = 6;
                assert_eq!(c.attempt(64, Core::enter)?, None);
                c.elided_depth = 0;
                Ok(())
            })
        })?;
    }
    Ok(())
}

#[test]
fn speculative_and_pending_proj_hold_depth_through_projected_type() -> Made<()> {
    let text = format!(
        "{REC_SCRIPT}\
         (def SAlias () Type S)\n"
    );
    let script = Script::parse(&text)?;
    let limits = Limits {
        max_depth: 2,
        max_steps: 1 << 16,
        max_nodes: 1 << 16,
    };
    for switches in [Switches::ALL, Switches::NONE] {
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let alias = const_val(core, "SAlias")?;
            let local = core.heap.local(0, alias)?;
            let local_term = core.local_term(local)?;
            let t_chain = proj_term_chain(core, s_name, local_term, 2)?;
            let v_chain = proj_val_chain(core, s_name, local, 2)?;
            assert_eq!(
                core.attempt(64, |c| c
                    .check(t_chain, &Scope::empty(), true)
                    .map(|t| t.ty)),
                Ok(None)
            );
            assert_eq!(core.attempt(64, |c| c.infer(v_chain)), Ok(None));
            core.caches.begin_pending();
            assert_eq!(core.infer(v_chain), Err(Code::DEPTH));
            core.caches.end_pending();
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn machine_proj_unwind_charges_depth_for_non_proj_applications() -> Made<()> {
    let text = format!(
        "{REC_SCRIPT}\
         (def idS () (-> S S) (\\ (x S) x))\n"
    );
    let script = Script::parse(&text)?;
    for switches in [Switches::ALL, Switches::NONE] {
        for max_depth in [2_u32, 4, 8] {
            let limits = Limits {
                max_depth: 64,
                max_steps: 1 << 16,
                max_nodes: 1 << 16,
            };
            with_core(&script, limits, switches, |core| {
                let s_name = named(core, "S")?;
                let mk = const_val(core, "S.mk")?;
                let id_s = const_val(core, "idS")?;
                let mut cur = const_val(core, "a")?;
                for _ in 0..10 {
                    let applied = core.heap.app(id_s, cur)?;
                    let wrapped = core.heap.app(mk, applied)?;
                    cur = proj_val_chain(core, s_name, wrapped, 2)?;
                }
                core.limits.max_depth = max_depth;
                assert_eq!(core.whnf(cur, Mode::Full), Err(Code::DEPTH));
                Ok(())
            })?;
        }
    }
    Ok(())
}

#[test]
fn import_proj_nodes_failure_never_leaks_depth_or_frames() -> Made<()> {
    use super::super::super::expr::ExportNode;
    use super::super::tables::Tables;
    let limits = Limits {
        max_depth: 16,
        max_steps: 1 << 16,
        max_nodes: 1 << 16,
    };
    let mut tables = Tables::new(limits, limits.max_nodes);
    let s_name = tables.intern_name("S").ok_or("intern S")?;
    let a_name = tables.intern_name("a").ok_or("intern a")?;
    let empty = tables.intern_levels(&[]).ok_or("empty levels")?;
    let mut cur = tables
        .push_export(ExportNode::Const(a_name, empty))
        .ok_or("push a")?;
    for _ in 0..24 {
        cur = tables
            .push_export(ExportNode::Proj(s_name, 0, cur))
            .ok_or("push proj")?;
    }
    let root = tables
        .resolve_export(cur)
        .map(|id| TermId(id.0))
        .ok_or("resolve root")?;
    let library = super::super::library::Library::new(alloc::vec::Vec::new());
    for persist in [false, true] {
        let mut core = Core::new(&tables, &library, limits, Switches::ALL, true, None);
        core.limits.max_nodes = 8;
        assert_eq!(core.import_at(root, persist), Err(Fail::Nodes.into()));
        assert_eq!(
            (core.depth, core.elided_depth, core.outer_eval_frames),
            (0, 0, 0)
        );
    }
    Ok(())
}
