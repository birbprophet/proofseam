use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail};
use super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::state::{Core, Mode, Side, Switches};
use super::super::term::Node;
use super::super::value::{Cell, FLAT_APP_LIMIT, Scope, Val};
use crate::level::NameId;
use crate::limits::Limits;

const fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

fn lookup_name(core: &Core<'_>, target: &str) -> Result<NameId, Code> {
    core.names
        .lookup(target)
        .ok_or_else(|| Fail::Invalid.into())
}

fn open_session(text: &str, switches: Switches, max_nodes: u32, max_steps: u64) -> Made<Session> {
    let script = Script::parse(text)?;
    let setup = Setup {
        switches,
        limits: Limits {
            max_steps,
            max_nodes,
            ..LIMITS
        },
        ..Setup::PLAIN
    };
    let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    Ok(session)
}

fn build_pi_chain(
    core: &mut Core<'_>,
    dom: super::super::term::TermId,
    ret: super::super::term::TermId,
    count: usize,
) -> Result<super::super::term::TermId, Code> {
    let mut ty = ret;
    for _ in 0..count {
        ty = core.make(Node::Pi(dom, ty))?;
    }
    Ok(ty)
}

fn build_curried_lets(
    core: &mut Core<'_>,
    head: super::super::term::TermId,
    dom: super::super::term::TermId,
    ret: super::super::term::TermId,
    args: &[super::super::term::TermId],
) -> Result<super::super::term::TermId, Code> {
    let mut tail_tys = Vec::with_capacity(args.len().saturating_add(1));
    let mut ty = ret;
    tail_tys.push(ty);
    for _ in 0..args.len() {
        ty = core.make(Node::Pi(dom, ty))?;
        tail_tys.push(ty);
    }
    let body = core.make(Node::BVar(0))?;
    let mut term = body;
    for (idx, &arg) in args.iter().enumerate().rev() {
        let var = core.make(Node::BVar(0))?;
        let app = core.make(Node::App(var, arg))?;
        let res_ty = tail_tys
            .get(args.len().wrapping_sub(idx.wrapping_add(1)))
            .copied()
            .ok_or(Fail::Invalid)?;
        term = core.make(Node::Let(res_ty, app, term))?;
    }
    let first_ty = tail_tys.get(args.len()).copied().ok_or(Fail::Invalid)?;
    core.make(Node::Let(first_ty, head, term))
}

#[test]
fn canonical_app_and_app_step_agree_in_conv_quote_and_infer() -> Made<()> {
    let text = "(axiom A () Type) (axiom a () A) (axiom b () A) (axiom c () A)";
    let mut session = open_session(text, Switches::ALL, 1 << 18, LIMITS.max_steps)?;
    let mut result: Result<(), Code> = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            result = (|| {
                let a_ty_name = lookup_name(core, "A")?;
                let a_name = lookup_name(core, "a")?;
                let b_name = lookup_name(core, "b")?;
                let c_name = lookup_name(core, "c")?;
                let a_ty = core.heap.make(Cell::Const {
                    name: a_ty_name,
                    levels: 0,
                })?;
                let atoms = [
                    core.heap.make(Cell::Const {
                        name: a_name,
                        levels: 0,
                    })?,
                    core.heap.make(Cell::Const {
                        name: b_name,
                        levels: 0,
                    })?,
                    core.heap.make(Cell::Const {
                        name: c_name,
                        levels: 0,
                    })?,
                ];
                let a_ty_term = core.make(Node::Const {
                    name: a_ty_name,
                    levels: 0,
                })?;
                let mut rng = Random::new(0x5a7e_c0de_1234_9abc);
                for &arity in &[1_usize, 2, 7, 16, 17, 25, 63, 64, 65, 66, 96] {
                    let fn_ty_term = build_pi_chain(core, a_ty_term, a_ty_term, arity)?;
                    let fn_ty = core.eval(fn_ty_term, &Scope::empty())?;
                    let head = core.heap.local(0, fn_ty)?;
                    let mut args = Vec::with_capacity(arity);
                    for _ in 0..arity {
                        let pick = rng.below(3);
                        let atom = atoms.get(pick).copied().ok_or(Fail::Invalid)?;
                        args.push(atom);
                    }
                    let direct = core.heap.apply(head, &args)?;
                    let mut incremental = head;
                    for &arg in args.iter().rev() {
                        incremental = core.heap.app(incremental, arg)?;
                    }
                    assert_eq!(direct, incremental);
                    assert_eq!(core.heap.head(direct), head);
                    assert_eq!(core.heap.app_arity(direct), arity);
                    if arity <= FLAT_APP_LIMIT {
                        assert!(matches!(core.heap.cell(direct), Cell::App { .. }));
                        assert_eq!(core.heap.args(direct), args.as_slice());
                    } else {
                        assert!(matches!(core.heap.cell(direct), Cell::AppStep { .. }));
                    }
                    let mut collected = Vec::with_capacity(arity);
                    core.heap.extend_args(direct, &mut collected)?;
                    assert_eq!(collected.as_slice(), args.as_slice());
                    for (past, &expected) in args.iter().enumerate() {
                        assert_eq!(core.heap.app_arg(direct, past), Some(expected));
                    }
                    assert_eq!(core.heap.app_arg(direct, arity), None);
                    for keep in [0_usize, 1, 8, 16, 63, 64, 65, arity] {
                        if keep > arity {
                            continue;
                        }
                        let start = arity.wrapping_sub(keep);
                        let expected_slice = args.get(start..).ok_or(Fail::Invalid)?;
                        let expected_prefix = core.heap.apply(head, expected_slice)?;
                        assert_eq!(core.heap.prefix(direct, keep)?, expected_prefix);
                        assert!(core.heap.app_suffix_eq(direct, start, expected_prefix));
                    }
                    assert!(core.conv(direct, incremental)?);
                    assert_eq!(core.quote(direct)?, core.quote(incremental)?);
                    let inferred = core.infer(direct)?;
                    assert_eq!(inferred, a_ty);
                    assert_eq!(core.whnf(direct, Mode::Full)?, direct);
                }
                Ok(())
            })();
        })
        .map_err(|err| format!("{err:?}"))?;
    result.map_err(|err| format!("{err:?}"))
}

#[test]
fn curried_let_chain_scales_linearly_and_caches_prev_type() -> Made<()> {
    let text = "(axiom A () Type) (axiom a () A)";
    let mut prev_nodes = 0_usize;
    for &count in &[100_usize, 2000, 4000, 8000, 12000] {
        let max_nodes =
            u32::try_from(count.saturating_mul(16).saturating_add(4096)).unwrap_or(u32::MAX);
        let max_steps =
            u64::try_from(count.saturating_mul(256).saturating_add(16384)).unwrap_or(u64::MAX);
        let mut session = open_session(text, Switches::ALL, max_nodes, max_steps)?;
        let mut used_nodes = 0_usize;
        let mut out: Result<(), Code> = Ok(());
        session
            .checker
            .inside(&mut session.own.store, |core| {
                out = (|| {
                    let a_ty_name = lookup_name(core, "A")?;
                    let a_name = lookup_name(core, "a")?;
                    let a_ty_term = core.make(Node::Const {
                        name: a_ty_name,
                        levels: 0,
                    })?;
                    let a_term = core.make(Node::Const {
                        name: a_name,
                        levels: 0,
                    })?;
                    let a_ty = core.eval(a_ty_term, &Scope::empty())?;
                    let fn_ty_term = build_pi_chain(core, a_ty_term, a_ty_term, count)?;
                    let fn_ty = core.eval(fn_ty_term, &Scope::empty())?;
                    let f_val = core.heap.local(0, fn_ty)?;
                    let f_term = core.make(Node::FVar {
                        id: f_val.0,
                        level: 0,
                    })?;
                    let args = alloc::vec![a_term; count];
                    let let_chain = build_curried_lets(core, f_term, a_ty_term, a_ty_term, &args)?;
                    let typed = core.check(let_chain, &Scope::empty(), true)?;
                    assert_eq!(typed.ty, a_ty);
                    assert_eq!(core.heap.app_arity(typed.value), count);
                    if count > FLAT_APP_LIMIT {
                        assert!(matches!(core.heap.cell(typed.value), Cell::AppStep { .. }));
                    }
                    let inferred = core.infer(typed.value)?;
                    assert_eq!(inferred, a_ty);
                    used_nodes = core.heap.size();
                    assert_eq!(core.heap.vars_len(), 0);
                    assert_eq!(core.args.len(), 0);
                    assert_eq!(core.spine.len(), 0);
                    assert_eq!(core.depth, 0);
                    Ok(())
                })();
            })
            .map_err(|err| format!("{err:?}"))?;
        out.map_err(|err| format!("count={count} failed: {err:?}"))?;
        if count == 12000 {
            assert!(
                used_nodes < 120_000,
                "expected linear heap usage at N=12000, got {used_nodes}"
            );
        }
        if prev_nodes > 0 && count == 8000 {
            assert!(
                used_nodes < prev_nodes.saturating_mul(3),
                "expected linear scaling 4000->8000: {prev_nodes} -> {used_nodes}"
            );
        }
        prev_nodes = used_nodes;
    }
    Ok(())
}

#[test]
fn infer_step_reuses_intermediate_type_cache_without_full_replay() -> Made<()> {
    let text = "(axiom A () Type) (axiom a () A)";
    let count = 128_usize;
    let run = |with_cache: bool, seed_mid: bool| -> Made<(u64, Val)> {
        let switches = if with_cache {
            Switches::ALL
        } else {
            without(0)
        };
        let mut session = open_session(text, switches, 1 << 18, LIMITS.max_steps)?;
        let mut out: Option<Result<(u64, Val), Code>> = None;
        session
            .checker
            .inside(&mut session.own.store, |core| {
                out = Some((|| {
                    let a_ty_name = lookup_name(core, "A")?;
                    let a_name = lookup_name(core, "a")?;
                    let a_ty_term = core.make(Node::Const {
                        name: a_ty_name,
                        levels: 0,
                    })?;
                    let a_ty = core.eval(a_ty_term, &Scope::empty())?;
                    let a_val = core.heap.make(Cell::Const {
                        name: a_name,
                        levels: 0,
                    })?;
                    let fn_ty_term = build_pi_chain(core, a_ty_term, a_ty_term, count)?;
                    let fn_ty = core.eval(fn_ty_term, &Scope::empty())?;
                    let head = core.heap.local(0, fn_ty)?;
                    let mut cur = head;
                    let mut mid = head;
                    for i in 0..count {
                        cur = core.heap.app(cur, a_val)?;
                        if i == 95 {
                            mid = cur;
                        }
                    }
                    if seed_mid {
                        assert!(matches!(core.heap.cell(mid), Cell::AppStep { .. }));
                        let mid_ty = core.infer(mid)?;
                        assert_eq!(core.caches.get(Side::Type, mid), mid_ty);
                    }
                    core.steps = 0;
                    let ty = core.infer(cur)?;
                    assert_eq!(ty, a_ty);
                    Ok((core.steps, ty))
                })());
            })
            .map_err(|err| format!("{err:?}"))?;
        out.ok_or_else(|| String::from("missing result"))?
            .map_err(|err| format!("{err:?}"))
    };
    let (uncached_steps, uncached_ty) = run(false, false)?;
    let (cached_steps, cached_ty) = run(true, true)?;
    assert_eq!(cached_ty, uncached_ty);
    assert!(
        cached_steps < uncached_steps,
        "expected cached prev step reuse: cached={cached_steps} uncached={uncached_steps}"
    );
    Ok(())
}

#[test]
fn curried_app_step_negative_controls_reject_in_fresh_checkers() {
    let text = "(axiom A () Type) (axiom B () Type) (axiom a () A) (axiom a2 () A) \
                (axiom b () B) (axiom P () (-> A Type)) (axiom pa () (P a)) (axiom pa2 () (P a2))";
    let check_chain = |mode: u8| -> Result<(), Code> {
        let mut session = open_session(text, Switches::ALL, 1 << 18, LIMITS.max_steps)
            .map_err(|_| Fail::Invalid)?;
        let mut out = Ok(());
        session
            .checker
            .inside(&mut session.own.store, |core| {
                out = (|| {
                    let a_ty = core.make(Node::Const {
                        name: lookup_name(core, "A")?,
                        levels: 0,
                    })?;
                    let a_val = core.make(Node::Const {
                        name: lookup_name(core, "a")?,
                        levels: 0,
                    })?;
                    let b_val = core.make(Node::Const {
                        name: lookup_name(core, "b")?,
                        levels: 0,
                    })?;
                    let p_const = core.make(Node::Const {
                        name: lookup_name(core, "P")?,
                        levels: 0,
                    })?;
                    let pa = core.make(Node::Const {
                        name: lookup_name(core, "pa")?,
                        levels: 0,
                    })?;
                    let pa2 = core.make(Node::Const {
                        name: lookup_name(core, "pa2")?,
                        levels: 0,
                    })?;
                    let count = 80_usize;
                    let tail_pi = build_pi_chain(core, a_ty, a_ty, 10)?;
                    let x_ref = core.make(Node::BVar(0))?;
                    let p_x = core.make(Node::App(p_const, x_ref))?;
                    let dep_pi = core.make(Node::Pi(p_x, tail_pi))?;
                    let full_pi = build_pi_chain(core, a_ty, dep_pi, 69)?;
                    let full_pi_val = core.eval(full_pi, &Scope::empty())?;
                    let f_val = core.heap.local(0, full_pi_val)?;
                    let f_term = core.make(Node::FVar {
                        id: f_val.0,
                        level: 0,
                    })?;
                    let mut args = alloc::vec![a_val; count];
                    if let Some(slot) = args.get_mut(69) {
                        *slot = if mode == 3 { pa2 } else { pa };
                    }
                    if mode == 1
                        && let Some(slot) = args.get_mut(75)
                    {
                        *slot = b_val;
                    }
                    if mode == 2 {
                        args.push(a_val);
                    }
                    let mut term = f_term;
                    for &arg in &args {
                        term = core.make(Node::App(term, arg))?;
                    }
                    let _ = core.check(term, &Scope::empty(), true)?;
                    Ok(())
                })();
            })
            .map_err(|_| Fail::Invalid)?;
        out
    };
    assert_eq!(check_chain(0), Ok(()));
    assert!(matches!(
        check_chain(1),
        Err(code) if matches!(code.fail(0), Fail::Mismatch(_))
    ));
    assert!(matches!(
        check_chain(2),
        Err(code) if matches!(code.fail(0), Fail::NotFunction(_))
    ));
    assert!(matches!(
        check_chain(3),
        Err(code) if matches!(code.fail(0), Fail::Mismatch(_))
    ));
}

#[test]
fn conv_spines_detects_single_arg_diff_across_app_and_app_step() -> Made<()> {
    let text = "(axiom A () Type) (axiom a () A) (axiom b () A)";
    let run_cmp = |diff_at: Option<usize>| -> Made<bool> {
        let mut session = open_session(text, Switches::ALL, 1 << 18, LIMITS.max_steps)?;
        let mut out: Option<Result<bool, Code>> = None;
        session
            .checker
            .inside(&mut session.own.store, |core| {
                out = Some((|| {
                    let a_ty_name = lookup_name(core, "A")?;
                    let a_name = lookup_name(core, "a")?;
                    let b_name = lookup_name(core, "b")?;
                    let a_ty_term = core.make(Node::Const {
                        name: a_ty_name,
                        levels: 0,
                    })?;
                    let a_val = core.heap.make(Cell::Const {
                        name: a_name,
                        levels: 0,
                    })?;
                    let b_val = core.heap.make(Cell::Const {
                        name: b_name,
                        levels: 0,
                    })?;
                    let arity = 80_usize;
                    let fn_ty_term = build_pi_chain(core, a_ty_term, a_ty_term, arity)?;
                    let fn_ty = core.eval(fn_ty_term, &Scope::empty())?;
                    let head = core.heap.local(0, fn_ty)?;
                    let left_args = alloc::vec![a_val; arity];
                    let mut right_args = alloc::vec![a_val; arity];
                    if let Some(idx) = diff_at
                        && let Some(slot) = right_args.get_mut(idx)
                    {
                        *slot = b_val;
                    }
                    let left = core.heap.apply(head, &left_args)?;
                    let right = core.heap.apply(head, &right_args)?;
                    core.conv(left, right)
                })());
            })
            .map_err(|err| format!("{err:?}"))?;
        out.ok_or_else(|| String::from("missing result"))?
            .map_err(|err| format!("{err:?}"))
    };
    assert!(run_cmp(None)?);
    assert!(!run_cmp(Some(3))?);
    assert!(!run_cmp(Some(70))?);
    Ok(())
}

fn batched_wrapper_script(arity: usize, bad_last: bool) -> String {
    let mut f_ty = String::from("A");
    for _ in 0..arity {
        f_ty = format!("(-> A {f_ty})");
    }
    let mut target = String::from("A");
    for _ in 0..40 {
        target = format!("(I {target})");
    }
    let mut call = String::from("f");
    for idx in 0..arity {
        let arg = if bad_last && idx == arity.saturating_sub(1) {
            "b"
        } else {
            "a"
        };
        call = format!("({call} {arg})");
    }
    format!(
        "(axiom A () Type) (axiom B () Type) (axiom a () A) (axiom b () B) \
         (axiom f () {f_ty}) \
         (def I () (-> Type Type) (\\ (X Type) (let y Type (-> X X) X))) \
         (def t () {target} (let x A {call} x))"
    )
}

#[test]
fn batched_arities_preserve_flat_node_budget_under_normal_caches() -> Made<()> {
    let run_limits = |text: &str, max_nodes: u32| -> Result<(), String> {
        let script = Script::parse(text)?;
        let mut session = Session::open(
            &script,
            Setup {
                switches: Switches::ALL,
                limits: Limits {
                    max_steps: 4_000_000,
                    max_depth: 400,
                    max_nodes,
                },
                ..Setup::PLAIN
            },
        )
        .map_err(|err| format!("open failed: {err:?}"))?;
        session
            .run(&script)
            .map_err(|err| format!("run failed: {err:?}"))
    };
    let mut base_min = None;
    for arity in [16_usize, 17, 18, 25] {
        let ok_script = batched_wrapper_script(arity, false);
        run_limits(&ok_script, 92)
            .map_err(|err| format!("arity={arity} rejected at 92/400/4M: {err}"))?;
        let mut lo = 1_u32;
        let mut hi = 92_u32;
        while lo < hi {
            let mid = lo.saturating_add(hi.saturating_sub(lo) >> 1);
            if run_limits(&ok_script, mid).is_ok() {
                hi = mid;
            } else {
                lo = mid.saturating_add(1);
            }
        }
        assert!(lo <= 87, "arity={arity} needed max_nodes={lo} > 87");
        if let Some(expected) = base_min {
            assert_eq!(lo, expected, "arity={arity} shifted min max_nodes");
        } else {
            base_min = Some(lo);
        }
        let bad_script = batched_wrapper_script(arity, true);
        assert!(
            run_limits(&bad_script, 92).is_err(),
            "arity={arity} negative control unexpectedly passed"
        );
    }
    let script_64 = batched_wrapper_script(64, false);
    run_limits(&script_64, 256).map_err(|err| format!("arity=64 rejected at 256/400/4M: {err}"))?;
    assert!(
        run_limits(&batched_wrapper_script(64, true), 256).is_err(),
        "arity=64 negative control unexpectedly passed"
    );
    Ok(())
}
