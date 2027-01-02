use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::super::constant::Kind;
use super::super::super::fail::Res;
use super::super::super::model::script::{Made, Random, Script, Setup};
use super::super::super::state::{Core, Mode, Switches};
use super::super::super::term::TermId;
use super::super::super::value::Cell;
use super::super::ALIGN_BUDGET;
use super::harness_test::assert_parity_and_monotone;
use super::{
    TEST_LIMITS, app_chain, build_rescan_script, const_term, eval_top, inside_ok, lam_const,
    on_big_stack, open_session, setup_with, spine_app, spine_spec, spine_type,
};
use crate::level::NameId;

fn build_deep_hit_miss_script() -> Made<Script> {
    let mut src =
        String::from("(axiom T () Type)\n(axiom g () T)\n(axiom alt () T)\n(axiom x0 () T)\n");
    let _ = writeln!(src, "(axiom dec () T)");
    let _ = writeln!(
        src,
        "(def f0 () {} {})",
        spine_type(200),
        lam_const(200, "alt")
    );
    let _ = writeln!(src, "(def f1 () {} f0)", spine_type(200));
    let _ = writeln!(src, "(def f2 () {} f1)", spine_type(200));
    let _ = writeln!(src, "(def f3 () {} f2)", spine_type(200));
    let _ = writeln!(src, "(def f4 () {} f3)", spine_type(200));
    let _ = writeln!(
        src,
        "(def spine () T {})",
        spine_app("f4", 200, &[(150, "dec"), (180, "g")], false)
    );
    let _ = writeln!(src, "(def c0 () T g)");
    let _ = writeln!(src, "(def c1 () T dec)");
    let _ = writeln!(src, "(def c2 () T c1)");
    Script::parse(&src)
}

#[test]
fn lazy_delta_negative_soundness_controls_fresh_checkers() -> Made<()> {
    on_big_stack(|| {
        let decoy = build_rescan_script(256, 20, 0, 1, false, &[10, 200], "g")?;
        let decoy_spec = spine_spec("f0", 256, false, &[10, 200], "g");
        let _ = assert_parity_and_monotone("neg_decoy_arg_hit", &decoy, &decoy_spec, "c19", false)?;

        let over_align = build_rescan_script(4100, 10, 0, 1, false, &[0], "g")?;
        let over_spec = spine_spec("f0", 4100, false, &[0], "g");
        let _ =
            assert_parity_and_monotone("neg_over_align_arg", &over_align, &over_spec, "c9", false)?;

        let deep_hit_miss = build_deep_hit_miss_script()?;
        let deep_spec = "f4:200,same,150=dec,180=g";
        let _ = assert_parity_and_monotone(
            "neg_probe2_hit_then_miss",
            &deep_hit_miss,
            deep_spec,
            "c2",
            false,
        )?;

        let mut swap_src = String::from(
            "(axiom T () Type)\n(axiom x0 () T)\n(axiom x () T)\n(axiom y () T)\n(axiom alt () T)\n(axiom z () T)\n",
        );
        let _ = writeln!(
            swap_src,
            "(def a0 () {} {})",
            spine_type(80),
            lam_const(80, "alt")
        );
        let _ = writeln!(
            swap_src,
            "(def a1 () T {})",
            spine_app("a0", 80, &[(20, "x")], false)
        );
        let _ = writeln!(swap_src, "(def a2 () T a1)");
        let _ = writeln!(swap_src, "(def b0 () T x)");
        let _ = writeln!(swap_src, "(def b1 () T b0)");
        let _ = writeln!(swap_src, "(def b2 () T b1)");
        let swap_script = Script::parse(&swap_src)?;
        let _ =
            assert_parity_and_monotone("neg_stale_after_unfold", &swap_script, "a2", "b2", false)?;

        let mut empty_src = String::from(
            "(axiom T () Type)\n(axiom u () T)\n(axiom v () T)\n(def e0 () T u)\n(def e1 () T e0)\n(def d0 () T v)\n(def d1 () T d0)\n(def d2 () T d1)\n",
        );
        let _ = writeln!(empty_src, "(def e2 () T e1)");
        let empty_script = Script::parse(&empty_src)?;
        let _ = assert_parity_and_monotone("neg_non_app_empty", &empty_script, "e2", "d2", false)?;
        Ok(())
    })
}

#[test]
fn lazy_delta_randomized_differential_property() -> Made<()> {
    let mut rng = Random::new(0x98bf_d302_cafe_babe);
    let arities = [0_usize, 1, 2, 16, 64, 65, 130, 300];
    for trial in 0_usize..32 {
        let arity = arities.get(rng.below(arities.len())).copied().unwrap_or(0);
        let chain_len = rng.below(18).saturating_add(1);
        let unfold_steps = rng.below(6).saturating_add(1);
        let target_is_goal = rng.below(2) == 0;
        let reverse = rng.below(2) == 0;
        let mut hits = Vec::new();
        if arity > 0 && rng.below(2) == 0 {
            hits.push(rng.below(arity));
            if arity > 2 && rng.below(3) == 0 {
                hits.push(rng.below(arity));
            }
        }
        let script = build_rescan_script(
            arity,
            chain_len,
            0,
            unfold_steps,
            target_is_goal,
            &hits,
            "g",
        )?;
        let right = format!("c{}", chain_len.saturating_sub(1));
        let head_name = format!("f{}", unfold_steps.saturating_sub(1));
        let left = spine_spec(&head_name, arity, false, &hits, "g");
        let (l_name, r_name) = if reverse {
            (right.as_str(), left.as_str())
        } else {
            (left.as_str(), right.as_str())
        };
        let label = format!("rand_{trial}_m{arity}_n{chain_len}_u{unfold_steps}");
        let _ = assert_parity_and_monotone(&label, &script, l_name, r_name, target_is_goal)?;
    }
    Ok(())
}

#[test]
fn lazy_delta_probe2_hit_then_later_unfold_stays_complete() -> Made<()> {
    let mut src = String::from("(axiom T () Type)\n(axiom g () T)\n(axiom x0 () T)\n");
    let _ = writeln!(
        src,
        "(def f0 () {} {})",
        spine_type(120),
        lam_const(120, "g")
    );
    let _ = writeln!(src, "(def f1 () {} f0)", spine_type(120));
    let _ = writeln!(src, "(def f2 () {} f1)", spine_type(120));
    let _ = writeln!(src, "(def h0 () T g)");
    let _ = writeln!(src, "(def h1 () T h0)");
    let _ = writeln!(src, "(def h2 () T h1)");
    let _ = writeln!(src, "(def h3 () T h2)");
    let _ = writeln!(src, "(def h4 () T h3)");
    let _ = writeln!(src, "(def d () T h4)");
    let _ = writeln!(src, "(def c0 () T d)");
    let _ = writeln!(src, "(def c1 () T c0)");
    let _ = writeln!(src, "(def c2 () T c1)");
    let script = Script::parse(&src)?;
    let _ = assert_parity_and_monotone(
        "probe2_hit_then_late_hit",
        &script,
        "f2:120,same,29=d,14=g",
        "c2",
        true,
    )?;
    Ok(())
}

#[test]
fn lazy_delta_returns_direct_and_app_cell_checks() -> Made<()> {
    let script = build_rescan_script(10, 4, 10, 1, true, &[0], "g")?;
    let mut session = open_session(&script, setup_with(Switches::ALL, TEST_LIMITS))?;
    inside_ok(&mut session, |core| {
        core.reset();
        let sp = const_term(core, "spine")?;
        let gt = const_term(core, "g")?;
        let sv = eval_top(core, sp)?;
        let gv = eval_top(core, gt)?;
        let look = core.look(sv).map_err(|err| format!("{err:?}"))?;
        assert!(matches!(core.heap.cell(sv), Cell::Const { .. }));
        let _ = (look, gv);
        let f0 = const_term(core, "f0")?;
        let xs: Vec<TermId> = (0..10_usize).map(|_| gt).collect();
        let app_t = app_chain(core, f0, &xs)?;
        let app_v = eval_top(core, app_t)?;
        let app_look = core.look(app_v).map_err(|err| format!("{err:?}"))?;
        core.steps = 0;
        core.ceiling = ALIGN_BUDGET;
        let found = core
            .returns(app_v, &app_look, gv)
            .map_err(|err| format!("{err:?}"))?;
        assert!(matches!(core.heap.cell(app_v), Cell::App { .. }));
        assert!(found);
        Ok(())
    })
}

const KINDS: &str = r"
(axiom A () Type)
(axiom a0 () A)
(def Alias () Type A)
(def same () (-> A A) (\ (x A) x))
(thm kept () (! (p Prop) (-> p p)) (\ (p Prop) (h p) h))
(data Pair () 0 0 0 - Type ((Pair.mk 2 (! (a A) (b A) Pair)))
 ((Pair.rec (u) n 1 1 ((m (-> Pair (S u))) (i (! (a A) (b A) (m (Pair.mk a b)))))
  (! (t Pair) (m t)) ((Pair.mk 2 (\ (a A) (b A) (i a b)))))))
";

#[test]
fn a_settled_head_is_returned_by_cheap_reduction_at_no_cost() -> Made<()> {
    let script = Script::parse(KINDS)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            v320: false,
            ..setup_with(switches, TEST_LIMITS)
        };
        let mut session = open_session(&script, setup)?;
        inside_ok(&mut session, |core| {
            let (mut settled, mut reduced) = (0_usize, 0_usize);
            let count = u32::try_from(core.names.len()).map_err(|_| "names")?;
            for name in (0..count).map(NameId) {
                let Some(constant) = core.constant(name) else {
                    continue;
                };
                let (arity, recursor) =
                    (constant.arity, matches!(constant.kind, Kind::Recursor(_)));
                let zeros = alloc::vec![core.levels.zero(); arity];
                let mut run = |core: &mut Core<'_>| -> Res<()> {
                    let levels = core.heap.terms.level_list(&zeros)?;
                    let bare = core.heap.make(Cell::Const { name, levels })?;
                    let arg = core.sort(core.levels.zero())?;
                    for at in [bare, core.heap.app(bare, arg)?] {
                        let known = core.look(at)?.settled();
                        let before = core.steps;
                        let found = core.whnf(at, Mode::Cheap)?;
                        if known {
                            assert_eq!((found, core.steps), (at, before), "{name:?}");
                            settled = settled.saturating_add(1);
                        }
                        assert!(!(known && recursor), "{name:?}");
                        reduced = reduced.saturating_add(usize::from(core.steps != before));
                    }
                    Ok(())
                };
                run(core).map_err(|e| format!("{e:?}"))?;
            }
            assert!(settled >= 14 && reduced >= 1, "{settled} {reduced}");
            Ok(())
        })?;
    }
    Ok(())
}
