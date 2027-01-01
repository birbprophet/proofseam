use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::model::script::{Made, Session, Setup};
use super::super::super::term::Node;
use super::super::super::value::{Cell, Scope, Shape};
use super::super::{
    call_telescope, call_telescope_val, case_telescope, telescope_term, telescope_val,
};
use super::{
    base_script, call_ref, case_ref_ty, describe_telescope, mk_const, mk_dep_pi, telescope_ref,
};

#[test]
fn differential_telescope_and_call_match_eager_reference_past_deep() -> Made<()> {
    let script = base_script()?;
    for count in [16_usize, 127, 128, 129, 256, 512] {
        let mut fast = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        let mut slow = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
        fast.run(&script).map_err(|err| format!("{err:?}"))?;
        slow.run(&script).map_err(|err| format!("{err:?}"))?;

        let mut fast_desc = Vec::new();
        let mut slow_desc = Vec::new();
        let mut fast_call = Vec::new();
        let mut slow_call = Vec::new();
        let mut vars_after = (0_usize, 0_usize);
        let arity = u32::try_from(count).map_err(|_| String::from("arity overflow"))?;

        let run_fast: Made<()> = (|| {
            let mut err = None;
            fast.checker
                .inside(&mut fast.own.store, |core| {
                    let res: Res<()> = (|| {
                        core.reset();
                        let (_, p_term) = mk_const(core, "P")?;
                        let (b_id, _) = mk_const(core, "B")?;
                        let bv0 = core.make(Node::BVar(
                            u32::try_from(count.saturating_sub(1)).map_err(|_| Fail::Nodes)?,
                        ))?;
                        let tail = core.app(p_term, bv0)?;
                        let ty = mk_dep_pi(core, count, true, true, tail)?;
                        let (vars, ret) = telescope_term(core, ty, 0, &[], arity)?;
                        assert_eq!(core.heap.vars_len(), 0);
                        fast_desc = describe_telescope(core, &vars, ret)?;
                        let (case_vars, case_ret) = case_telescope(core, ty, 0, &vars, 0)?;
                        assert_eq!(core.heap.vars_len(), 0);
                        let mut case_desc = describe_telescope(core, &case_vars, case_ret)?;
                        fast_desc.append(&mut case_desc);
                        let (call_vars, call_ret) =
                            call_telescope(core, ty, &[b_id], &mut BTreeMap::new())?;
                        assert_eq!(core.heap.vars_len(), 0);
                        fast_call = describe_telescope(core, &call_vars, call_ret)?;
                        vars_after.0 = core.heap.vars_len();
                        Ok(())
                    })();
                    err = res.err();
                })
                .map_err(|e| format!("{e:?}"))?;
            err.map_or(Ok(()), |code| Err(format!("fast count={count}: {code:?}")))
        })();
        run_fast?;

        let run_slow: Made<()> = (|| {
            let mut err = None;
            slow.checker
                .inside(&mut slow.own.store, |core| {
                    let res: Res<()> = (|| {
                        core.reset();
                        let (_, p_term) = mk_const(core, "P")?;
                        let (b_id, _) = mk_const(core, "B")?;
                        let bv0 = core.make(Node::BVar(
                            u32::try_from(count.saturating_sub(1)).map_err(|_| Fail::Nodes)?,
                        ))?;
                        let tail = core.app(p_term, bv0)?;
                        let ty = mk_dep_pi(core, count, true, true, tail)?;
                        let (vars, ret) = telescope_ref(core, ty, arity)?;
                        slow_desc = describe_telescope(core, &vars, ret)?;
                        let (case_vars, case_ret) = case_ref_ty(core, ty, &vars, 0)?;
                        let mut case_desc = describe_telescope(core, &case_vars, case_ret)?;
                        slow_desc.append(&mut case_desc);
                        let (call_vars, call_ret) = call_ref(core, ty, &[b_id])?;
                        slow_call = describe_telescope(core, &call_vars, call_ret)?;
                        vars_after.1 = core.heap.vars_len();
                        Ok(())
                    })();
                    err = res.err();
                })
                .map_err(|e| format!("{e:?}"))?;
            err.map_or(Ok(()), |code| Err(format!("slow count={count}: {code:?}")))
        })();
        run_slow?;

        assert_eq!(vars_after, (0, 0), "vars leak count={count}");
        assert_eq!(fast_desc.len(), count.saturating_add(2), "count={count}");
        assert_eq!(
            fast_desc.len(),
            slow_desc.len(),
            "len mismatch count={count}"
        );
        assert_eq!(
            fast_call.len(),
            slow_call.len(),
            "call len mismatch count={count}"
        );
        assert_eq!(
            fast_desc.last(),
            slow_desc.last(),
            "tail mismatch count={count}"
        );
        for (idx, (f, s)) in fast_desc.iter().zip(&slow_desc).enumerate() {
            assert_eq!(f, s, "binder {idx} mismatch count={count}");
        }
        for (idx, (f, s)) in fast_call.iter().zip(&slow_call).enumerate() {
            assert_eq!(f, s, "call binder {idx} mismatch count={count}");
        }
    }
    Ok(())
}

#[test]
fn reduced_pi_and_pi_of_fallbacks_preserve_exact_semantics() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                let (_, a_term) = mk_const(core, "A")?;
                let (_, p_term) = mk_const(core, "P")?;
                let (_, alias_term) = mk_const(core, "midAlias")?;
                let (b_id, b_term) = mk_const(core, "B")?;
                let (_, call_alias) = mk_const(core, "callAlias")?;

                let bv0 = core.make(Node::BVar(0))?;
                let mid_app = core.app(alias_term, bv0)?;
                let ty = core.make(Node::Pi(a_term, mid_app))?;
                let (vars, ret) = telescope_term(core, ty, 0, &[], 3)?;
                assert_eq!(core.heap.vars_len(), 0);
                assert_eq!(vars.len(), 3);
                let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                assert_eq!(core.node(ret), Node::Sort(sort1));
                let v0 = *vars.first().ok_or(Fail::Invalid)?;
                let expected_v1 = core.app(p_term, v0)?;
                assert_eq!(
                    core.var_type(*vars.get(1).ok_or(Fail::Invalid)?),
                    Ok(expected_v1)
                );
                assert_eq!(
                    core.var_type(*vars.get(2).ok_or(Fail::Invalid)?),
                    Ok(expected_v1)
                );

                let call_tail = core.app(call_alias, a_term)?;
                let call_ty = core.make(Node::Pi(a_term, call_tail))?;
                let (call_vars, call_ret) =
                    call_telescope(core, call_ty, &[b_id], &mut BTreeMap::new())?;
                assert_eq!(core.heap.vars_len(), 0);
                assert_eq!(call_vars.len(), 2);
                let c1 = *call_vars.get(1).ok_or(Fail::Invalid)?;
                assert_eq!(call_ret, core.app(p_term, c1)?);

                let sort1_term = core.make(Node::Sort(sort1))?;
                let lam_body = core.make(Node::Lam(a_term, b_term))?;
                let lam_outer = core.make(Node::Lam(a_term, lam_body))?;
                let lam_val = core.eval(lam_outer, &Scope::empty())?;
                let pi_of = core.heap.make(Cell::PiOf(lam_val))?;
                let (pi_vars, pi_ret) = telescope_val(core, pi_of, Vec::new(), 2)?;
                assert_eq!(core.heap.vars_len(), 0);
                assert_eq!(pi_vars.len(), 2);
                assert_eq!(
                    core.var_type(*pi_vars.first().ok_or(Fail::Invalid)?),
                    Ok(a_term)
                );
                assert_eq!(
                    core.var_type(*pi_vars.get(1).ok_or(Fail::Invalid)?),
                    Ok(a_term)
                );
                assert_eq!(pi_ret, sort1_term);

                let (c_vars, c_ret) =
                    call_telescope_val(core, pi_of, Vec::new(), &[b_id], &mut BTreeMap::new())?;
                assert_eq!(core.heap.vars_len(), 0);
                assert_eq!(c_vars.len(), 2);
                assert_eq!(c_ret, sort1_term);

                let _ = core.heap.cell(lam_val);
                let lam_closed = core.heap.close(Shape::Lam, lam_outer, &Scope::empty())?;
                assert_eq!(lam_closed, lam_val);
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}
