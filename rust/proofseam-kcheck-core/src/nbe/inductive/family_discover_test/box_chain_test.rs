use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{Made, Session, Setup};
use super::super::super::state::{Core, Switches};
use super::super::super::term::{Node, TermId};
use super::super::{admit_family, mentions_cached};
use super::{
    DEEP_LIMITS, DEEP_V320, base_chain, base_holder_block, box_v320_script, empty_const,
    intern_name, mk_const, push_node, zero_level,
};
use crate::expr::ExportNode;
use crate::limits::Limits;

fn build_chain(core: &mut Core<'_>, wrapper: TermId, inner: TermId, depth: usize) -> Res<TermId> {
    let mut cur = inner;
    for _ in 0..depth {
        cur = core.app(wrapper, cur)?;
    }
    Ok(cur)
}

#[test]
fn box_chain_4096_scales_linearly_and_avoids_stack_overflow() -> Made<()> {
    let script = box_v320_script()?;
    let mut session = Session::open(&script, DEEP_V320).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let _ = intern_name(&mut session, "Target1")?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                core.limits = DEEP_LIMITS;
                core.ceiling = DEEP_LIMITS.max_steps;
                let (_, box_term) = mk_const(core, "Box")?;
                let (t1_id, t1_term) = mk_const(core, "Target1")?;
                let prop = core.make(Node::Sort(core.levels.zero()))?;

                let mut steps_absent = Vec::new();
                let mut steps_present = Vec::new();
                for depth in [1024_usize, 2048, 4096] {
                    let chain_absent = build_chain(core, box_term, prop, depth)?;
                    let mut cache = BTreeMap::new();
                    core.steps = 0;
                    assert!(!mentions_cached(core, chain_absent, &[t1_id], &mut cache)?);
                    steps_absent.push(core.steps);

                    let mut cur = chain_absent;
                    for _ in 0..depth {
                        core.steps = 0;
                        assert!(!mentions_cached(core, cur, &[t1_id], &mut cache)?);
                        assert_eq!(core.steps, 0);
                        if let Node::App(_, inner, _) = core.node(cur) {
                            cur = inner;
                        }
                    }

                    let chain_present = build_chain(core, box_term, t1_term, depth)?;
                    let mut present_cache = BTreeMap::new();
                    core.steps = 0;
                    assert!(mentions_cached(
                        core,
                        chain_present,
                        &[t1_id],
                        &mut present_cache
                    )?);
                    steps_present.push(core.steps);
                }

                let (s1, s2, s4) = match steps_absent.as_slice() {
                    [a, b, c] => (*a, *b, *c),
                    _ => return Err(Fail::Invalid.into()),
                };
                assert!(
                    s2 <= s1.saturating_mul(2).saturating_add(64),
                    "non-linear absent scaling 1024->{s1} 2048->{s2}"
                );
                assert!(
                    s4 <= s2.saturating_mul(2).saturating_add(64),
                    "non-linear absent scaling 2048->{s2} 4096->{s4}"
                );

                let (p1, p2, p4) = match steps_present.as_slice() {
                    [a, b, c] => (*a, *b, *c),
                    _ => return Err(Fail::Invalid.into()),
                };
                assert!(
                    p2 <= p1.saturating_mul(2).saturating_add(64),
                    "non-linear present scaling 1024->{p1} 2048->{p2}"
                );
                assert!(
                    p4 <= p2.saturating_mul(2).saturating_add(64),
                    "non-linear present scaling 2048->{p2} 4096->{p4}"
                );
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}

fn measure_admit_box_chain(depth: usize, max_steps: u64, max_nodes: u32) -> Made<Res<u64>> {
    let script = box_v320_script()?;
    let limits = Limits {
        max_steps,
        max_depth: 1 << 15,
        max_nodes,
    };
    let setup = Setup {
        switches: Switches::ALL,
        limits,
        v320: true,
        resets: false,
    };
    let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let box_id = intern_name(&mut session, "Box")?;
    let box_e = empty_const(&mut session, box_id)?;
    let l0 = zero_level(&mut session)?;
    let prop_e = push_node(&mut session, ExportNode::Sort(l0))?;
    let chain_e = base_chain(&mut session, box_e, prop_e, depth)?;
    let block = base_holder_block(
        &mut session,
        "Holder",
        "Holder.mk",
        "Holder.rec",
        chain_e,
        0,
        false,
    )?;
    let mut result = Ok(0_u64);
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.limits = limits;
            core.ceiling = limits.max_steps;
            let before_vars = core.heap.vars_len();
            let outcome = admit_family(core, &block);
            assert_eq!(core.heap.vars_len(), before_vars);
            result = outcome.map(|_| core.steps);
        })
        .map_err(|e| format!("{e:?}"))?;
    Ok(result)
}

fn on_big_stack<T: Send + 'static>(work: impl FnOnce() -> Made<T> + Send + 'static) -> Made<T> {
    extern crate std;
    let handle = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(work)
        .map_err(|err| format!("spawn failed: {err}"))?;
    handle
        .join()
        .map_err(|_| String::from("worker thread panicked"))?
}

#[test]
fn admit_family_box_4096_linear_budget_and_tight_limits() -> Made<()> {
    on_big_stack(|| {
        let mut measured = Vec::new();
        for depth in [1024_usize, 2048, 4096] {
            let steps =
                measure_admit_box_chain(depth, DEEP_LIMITS.max_steps, DEEP_LIMITS.max_nodes)?
                    .map_err(|code| format!("depth={depth} failed: {code:?}"))?;
            measured.push(steps);
        }
        let (s1, s2, s4) = match measured.as_slice() {
            [a, b, c] => (*a, *b, *c),
            _ => return Err(String::from("unexpected step vector")),
        };
        assert!(
            s2 <= s1.saturating_mul(2).saturating_add(512),
            "non-linear admit_family scaling 1024->{s1} 2048->{s2}"
        );
        assert!(
            s4 <= s2.saturating_mul(2).saturating_add(512),
            "non-linear admit_family scaling 2048->{s2} 4096->{s4}"
        );

        let tight_ok = measure_admit_box_chain(1024, s1, DEEP_LIMITS.max_nodes)?;
        assert!(tight_ok.is_ok(), "exact budget failed: {tight_ok:?}");
        let tight_fail =
            measure_admit_box_chain(1024, s1.saturating_sub(1), DEEP_LIMITS.max_nodes)?;
        assert_eq!(tight_fail.err(), Some(Code::STEPS));

        let node_fail = measure_admit_box_chain(1024, DEEP_LIMITS.max_steps, 64)?;
        assert_eq!(node_fail.err(), Some(Code::from(Fail::Nodes)));
        Ok(())
    })
}
