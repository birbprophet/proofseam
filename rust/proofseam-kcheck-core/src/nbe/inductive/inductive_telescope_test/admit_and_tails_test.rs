use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use core::fmt::Write as _;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::super::state::Core;
use super::super::super::term::{Node, TermId};
use super::super::super::value::Scope;
use super::super::super::words::Word;
use super::super::{Reason, case_telescope, telescope_term};
use super::{base_script, case_ref_ty, describe_telescope, format_term, mk_const, telescope_ref};

fn ind_script(
    count: usize,
    with_let: bool,
    drop_let_in_rec: bool,
    bad_result: bool,
) -> Made<Script> {
    let mut text = String::from(
        "(axiom A () Type)\n\
         (axiom P () (-> A Type))\n",
    );
    let mut ind_binders = String::new();
    let mut app_args = String::new();
    for idx in 0..count {
        let dom = if idx == 0 {
            String::from("A")
        } else if with_let && idx == 1 {
            String::from("(let y Type (P p0) y)")
        } else {
            String::from("(P p0)")
        };
        let _ = write!(ind_binders, " (p{idx} {dom})");
        let _ = write!(app_args, " p{idx}");
    }
    let mut rec_binders = ind_binders.clone();
    if drop_let_in_rec {
        rec_binders = rec_binders.replace("(let y Type (P p0) y)", "(P p0)");
    }
    let mut ctor_res = format!("(I{app_args})");
    if bad_result && count >= 2 {
        ctor_res = ctor_res.replace("p1", "p0");
    }
    let _ = writeln!(
        text,
        "(data I () {count} 0 0 - (!{ind_binders} Type)\n\
         ((I.mk 0 (!{ind_binders} {ctor_res})))\n\
         ((I.rec (u) n 1 1 ({rec_binders} (m (-> (I{app_args}) (S u))) (h (m (I.mk{app_args}))))\n\
         (! (t (I{app_args})) (m t))\n\
         ((I.mk 0 h)))))"
    );
    Script::parse(&text)
}

#[test]
fn end_to_end_inductive_admit_matches_reference_and_rejects_bad_results() -> Made<()> {
    for count in [16_usize, 130] {
        let ok_script = ind_script(count, true, false, false)?;
        let mut session =
            Session::open(&ok_script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        session
            .run(&ok_script)
            .map_err(|err| format!("count={count}: {err:?}"))?;
    }

    let rec_mismatch = ind_script(4, true, true, false)?;
    let mut session =
        Session::open(&rec_mismatch, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    let res = session.run(&rec_mismatch);
    assert!(
        res.is_err(),
        "expected RecursorSignatureMismatch when let is dropped"
    );

    let bad_ctor = ind_script(4, false, false, true)?;
    let mut session = Session::open(&bad_ctor, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    let res = session.run(&bad_ctor);
    assert!(
        res.is_err(),
        "expected WrongConstructorResultOrNonuniformParameters"
    );

    let _ = (
        Word::OptParam,
        Word::AutoParam,
        Reason::InvalidIndexTelescope,
    );
    Ok(())
}

#[test]
fn huge_untrusted_arities_fail_closed_with_truncated_telescope() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                let sort1_term = core.make(Node::Sort(sort1))?;
                let before = core.heap.vars_len();
                for arity in [u32::MAX, u32::MAX.saturating_sub(1), 1_u32 << 28] {
                    assert_eq!(
                        telescope_term(core, sort1_term, 0, &[], arity),
                        Err(Code::from(Fail::Inductive(Reason::TruncatedTelescope)))
                    );
                    assert_eq!(core.heap.vars_len(), before);
                    assert_eq!(
                        case_telescope(core, sort1_term, 0, &[], arity),
                        Err(Code::from(Fail::Inductive(Reason::TruncatedTelescope)))
                    );
                    assert_eq!(core.heap.vars_len(), before);
                }
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))?;

    for (num_params, num_indices, num_fields) in
        [(u32::MAX, 0_u32, 0_u32), (0, u32::MAX, 0), (0, 0, u32::MAX)]
    {
        let text = format!(
            "(data Huge () {num_params} {num_indices} 0 - Type\n\
             ((Huge.mk {num_fields} Huge))\n\
             ((Huge.rec (u) n 1 1 ((m (-> Huge (S u))) (h (m Huge.mk)))\n\
             (! (t Huge) (m t)) ((Huge.mk 0 h)))))"
        );
        let huge = Script::parse(&text)?;
        let mut s = Session::open(&huge, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        let res = s.run(&huge);
        assert!(
            res.is_err(),
            "expected TruncatedTelescope for ({num_params}, {num_indices}, {num_fields})"
        );
    }
    Ok(())
}

fn format_single(core: &Core<'_>, term: TermId) -> String {
    let mut out = String::new();
    format_term(core, term, &mut out, &mut BTreeSet::new());
    out
}

fn check_syntactic_pi_tail(core: &mut Core<'_>, max_steps: u64) -> Res<()> {
    core.reset();
    let (_, a_term) = mk_const(core, "A")?;
    let (_, b_term) = mk_const(core, "B")?;
    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let sort1_term = core.make(Node::Sort(sort1))?;
    let let_dom = core.make(Node::Let(sort1_term, a_term, b_term))?;
    let pi_tail = core.make(Node::Pi(let_dom, sort1_term))?;
    let pi_after_one = core.make(Node::Pi(a_term, pi_tail))?;
    let bv0 = core.make(Node::BVar(0))?;
    let dep_let_dom = core.make(Node::Let(a_term, bv0, b_term))?;
    let dep_tail = core.make(Node::Pi(dep_let_dom, sort1_term))?;
    let dep_after_one = core.make(Node::Pi(a_term, dep_tail))?;

    let before = core.heap.vars_len();
    core.limits.max_steps = max_steps;
    core.ceiling = max_steps;
    core.steps = 0;
    let fast_zero = telescope_term(core, pi_tail, 0, &[], 0);
    assert_eq!(core.heap.vars_len(), before);
    core.steps = 0;
    let ref_zero = telescope_ref(core, pi_tail, 0);
    assert_eq!(core.heap.vars_len(), before);
    assert_eq!(fast_zero, ref_zero);
    let (_, fast_ret) = fast_zero?;
    assert_eq!(format_single(core, fast_ret), format_single(core, pi_tail));

    core.steps = 0;
    let fast_case = case_telescope(core, pi_tail, 0, &[], 0);
    assert_eq!(core.heap.vars_len(), before);
    core.steps = 0;
    let ref_case = case_ref_ty(core, pi_tail, &[], 0);
    assert_eq!(fast_case, ref_case);

    if max_steps > 100 {
        for ty in [pi_after_one, dep_after_one] {
            let (fv, fr) = telescope_term(core, ty, 0, &[], 1)?;
            assert_eq!(core.heap.vars_len(), before);
            let (rv, rr) = telescope_ref(core, ty, 1)?;
            assert_eq!(
                describe_telescope(core, &fv, fr)?,
                describe_telescope(core, &rv, rr)?
            );
            assert!(
                format_single(core, fr).starts_with("(! (let "),
                "expected syntactic let inside Pi tail: {}",
                format_single(core, fr)
            );
            let (cfv, cfr) = case_telescope(core, ty, 0, &fv, 0)?;
            assert_eq!(core.heap.vars_len(), before);
            let (crv, crr) = case_ref_ty(core, ty, &fv, 0)?;
            assert_eq!(
                describe_telescope(core, &cfv, cfr)?,
                describe_telescope(core, &crv, crr)?
            );
        }
    }
    Ok(())
}

#[test]
fn syntactic_pi_tail_and_tight_steps_match_reference_without_vars_leak() -> Made<()> {
    let script = base_script()?;
    for max_steps in [4_u64, LIMITS.max_steps] {
        let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let mut out = Ok(());
        session
            .checker
            .inside(&mut session.own.store, |core| {
                out = check_syntactic_pi_tail(core, max_steps);
            })
            .map_err(|e| format!("{e:?}"))?;
        out.map_err(|code| format!("max_steps={max_steps}: {code:?}"))?;
    }

    for max_steps in 0_u64..=8 {
        let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let mut out = Ok(());
        session
            .checker
            .inside(&mut session.own.store, |core| {
                let res: Res<()> = (|| {
                    core.reset();
                    let (_, a_term) = mk_const(core, "A")?;
                    let (_, b_term) = mk_const(core, "B")?;
                    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                    let sort1_term = core.make(Node::Sort(sort1))?;
                    let let_dom = core.make(Node::Let(sort1_term, a_term, b_term))?;
                    let pi_tail = core.make(Node::Pi(let_dom, sort1_term))?;
                    let pi_val = core.eval(pi_tail, &Scope::empty())?;
                    let before = core.heap.vars_len();
                    core.limits.max_steps = max_steps;
                    core.ceiling = max_steps;
                    core.steps = 0;
                    let _ = core.quote(pi_val);
                    assert_eq!(core.heap.vars_len(), before, "quote leak steps={max_steps}");
                    core.steps = 0;
                    let _ = core.eval(let_dom, &Scope::empty());
                    assert_eq!(
                        core.heap.vars_len(),
                        before,
                        "eval let leak steps={max_steps}"
                    );
                    Ok(())
                })();
                out = res;
            })
            .map_err(|e| format!("{e:?}"))?;
        out.map_err(|code| format!("leak check max_steps={max_steps}: {code:?}"))?;
    }
    Ok(())
}

fn check_lambda_param_tails(core: &mut Core<'_>) -> Res<()> {
    core.reset();
    let (_, a_term) = mk_const(core, "A")?;
    let (_, b_term) = mk_const(core, "B")?;
    let (_, default_a) = mk_const(core, "defaultA")?;
    let (_, n_term) = mk_const(core, "N")?;
    let (pair_id, _) = mk_const(core, "Pair")?;
    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let sort1_term = core.make(Node::Sort(sort1))?;

    let f_ty = core.make(Node::Pi(a_term, a_term))?;
    let bv0 = core.make(Node::BVar(0))?;
    let bv1 = core.make(Node::BVar(1))?;
    let f_app = core.app(bv1, default_a)?;
    let res_ty = core.apps(n_term, &[bv1, bv0, f_app])?;
    let ctor_x = core.make(Node::Pi(sort1_term, res_ty))?;
    let ctor_ty = core.make(Node::Pi(f_ty, ctor_x))?;

    let lam_id = core.make(Node::Lam(a_term, bv0))?;
    let params = [lam_id, b_term];
    let before = core.heap.vars_len();

    let (fast_vars, fast_ret) = case_telescope(core, ctor_ty, 0, &params, 0)?;
    assert_eq!(core.heap.vars_len(), before);
    let (ref_vars, ref_ret) = case_ref_ty(core, ctor_ty, &params, 0)?;
    assert_eq!(
        describe_telescope(core, &fast_vars, fast_ret)?,
        describe_telescope(core, &ref_vars, ref_ret)?
    );
    let rendered = format_single(core, fast_ret);
    assert!(
        rendered.contains("((\\ "),
        "expected unreduced lambda application in result index, got: {rendered}"
    );

    let (tel_vars, tel_ret) = telescope_term(core, ctor_ty, 0, &params, 0)?;
    assert_eq!(core.heap.vars_len(), before);
    assert_eq!(
        describe_telescope(core, &tel_vars, tel_ret)?,
        describe_telescope(core, &ref_vars, ref_ret)?
    );

    let let_arg = core.make(Node::Let(a_term, default_a, bv0))?;
    let let_arg_res = core.apps(n_term, &[bv1, bv0, let_arg])?;
    let let_x = core.make(Node::Pi(sort1_term, let_arg_res))?;
    let let_ctor = core.make(Node::Pi(f_ty, let_x))?;

    let (_, pair_mk) = mk_const(core, "Pair.mk")?;
    let pair_val = core.apps(pair_mk, &[f_app, default_a])?;
    let proj_arg = core.make(Node::Proj {
        name: pair_id,
        idx: 0,
        value: pair_val,
    })?;
    let proj_res = core.apps(n_term, &[bv1, bv0, proj_arg])?;
    let proj_x = core.make(Node::Pi(sort1_term, proj_res))?;
    let proj_ctor = core.make(Node::Pi(f_ty, proj_x))?;

    let app_nested_res = core.apps(n_term, &[bv1, bv0, f_app])?;
    let app_x = core.make(Node::Pi(sort1_term, app_nested_res))?;
    let app_ctor = core.make(Node::Pi(f_ty, app_x))?;

    for ctor in [let_ctor, proj_ctor, app_ctor] {
        let (got_vars, got_ret) = case_telescope(core, ctor, 0, &params, 0)?;
        assert_eq!(core.heap.vars_len(), before);
        let (exp_vars, exp_ret) = case_ref_ty(core, ctor, &params, 0)?;
        assert_eq!(
            describe_telescope(core, &got_vars, got_ret)?,
            describe_telescope(core, &exp_vars, exp_ret)?
        );
    }
    Ok(())
}

#[test]
fn lambda_param_in_constructor_result_and_redex_tails_match_reference() -> Made<()> {
    let script = Script::parse(
        "(axiom A () Type)\n\
         (axiom B () Type)\n\
         (axiom defaultA () A)\n\
         (axiom N () (! (F (-> A A)) (X Type) (a A) Type))\n\
         (data Pair () 0 0 0 - Type\n\
         ((Pair.mk 2 (! (x A) (y A) Pair)))\n\
         ((Pair.rec (u) n 1 1 ((m (-> Pair (S u))) (h (! (x A) (y A) (m (Pair.mk x y)))))\n\
         (! (t Pair) (m t))\n\
         ((Pair.mk 2 (\\ (x A) (y A) (h x y)))))))\n",
    )?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            out = check_lambda_param_tails(core);
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}
