use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{LIMITS, Made, Script, Setup};
use super::super::super::table::index;
use super::harness_test::{StructSpec, lookup_const, open_and_run, run_sequence, struct_script_ex};
use crate::env::Declaration;

#[test]
fn tight_limits_fail_closed_and_resume_cleanly() -> Made<()> {
    let dep_tys: Vec<String> = (0..48)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else {
                String::from("(P f0)")
            }
        })
        .collect();
    let script = struct_script_ex(&StructSpec {
        name: "Tight",
        universe_params: "",
        param_binders: &[],
        field_tys: &dep_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 1,
    })?;
    let mut session = open_and_run(&script, Setup::PLAIN)?;
    let mut ref_session = open_and_run(&script, Setup::PLAIN)?;
    let expected = run_sequence(
        &mut ref_session,
        "Tight",
        &[("s0", 47)],
        false,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    let expected_val = expected.first().and_then(|(r, _, _, _, _)| r.as_ref().ok());
    assert!(expected_val.is_some());
    for limit in [1_u64, 3, 10, 25, 60, 120, 240, 1000] {
        let out = run_sequence(
            &mut session,
            "Tight",
            &[("s0", 47)],
            true,
            limit,
            LIMITS.max_nodes,
        )?;
        if let Some((res, _, _, _, _)) = out.first() {
            match res {
                Ok(val) => assert_eq!(Some(val), expected_val, "limit={limit}"),
                Err(code) => assert_eq!(*code, Code::STEPS, "limit={limit}"),
            }
        }
    }
    for nodes in [4_u32, 16, 48, 96, LIMITS.max_nodes] {
        let out = run_sequence(
            &mut session,
            "Tight",
            &[("s0", 47)],
            true,
            LIMITS.max_steps,
            nodes,
        )?;
        if let Some((res, _, _, _, _)) = out.first() {
            match res {
                Ok(val) => assert_eq!(Some(val), expected_val, "nodes={nodes}"),
                Err(code) => assert_eq!(*code, Code::from(Fail::Nodes), "nodes={nodes}"),
            }
        }
    }
    let final_out = run_sequence(
        &mut session,
        "Tight",
        &[("s0", 47)],
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    assert_eq!(
        final_out
            .first()
            .and_then(|(r, _, _, _, _)| r.as_ref().ok()),
        expected_val
    );
    Ok(())
}

#[test]
fn non_structure_wrong_name_and_out_of_range_fail_closed() -> Made<()> {
    let tys = vec![String::from("A"); 8];
    let script = struct_script_ex(&StructSpec {
        name: "Good",
        universe_params: "",
        param_binders: &[],
        field_tys: &tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 1,
    })?;
    let mut session = open_and_run(&script, Setup::PLAIN)?;
    let mut checked = false;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            let (Ok((good, _)), Ok((other, other_val)), Ok((_, subj))) = (
                lookup_const(core, "Good"),
                lookup_const(core, "A"),
                lookup_const(core, "s0"),
            ) else {
                return;
            };
            let Ok(ty) = core.infer(subj) else {
                return;
            };
            let before_vars = core.heap.vars_len();
            let before_args = core.args.len();
            let before_depth = core.depth;
            let r_wrong_name = core.projected_type(other, 2, subj, ty);
            assert!(matches!(
                r_wrong_name.err().map(|e| e.fail(core.fault)),
                Some(Fail::Projection(n, 2)) if n == other
            ));
            let r_oob = core.projected_type(good, 8, subj, ty);
            assert!(matches!(
                r_oob.err().map(|e| e.fail(core.fault)),
                Some(Fail::Projection(n, 8)) if n == good
            ));
            let r_non_struct = core.projected_type(other, 0, subj, other_val);
            assert!(matches!(
                r_non_struct.err().map(|e| e.fail(core.fault)),
                Some(Fail::Projection(n, 0)) if n == other
            ));
            assert_eq!(core.heap.vars_len(), before_vars);
            assert_eq!(core.args.len(), before_args);
            assert_eq!(core.depth, before_depth);
            checked = true;
        })
        .map_err(|err| format!("{err:?}"))?;
    assert!(checked);
    Ok(())
}

fn check_def_steps(script: &Script, max_steps: u64) -> Made<(Result<(), Code>, u64)> {
    let mut session = open_and_run(script, Setup::PLAIN)?;
    let mut total_steps = 0_u64;
    let mut status = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let saved = core.limits;
            core.limits.max_steps = max_steps;
            core.ceiling = max_steps;
            core.steps = 0;
            let scope = super::super::super::value::Scope::empty();
            let Some(name) = core.names.lookup("probe") else {
                status = Err(Fail::Invalid.into());
                return;
            };
            let Some(constant) = core.constant(name) else {
                status = Err(Fail::Invalid.into());
                return;
            };
            let ty_term = constant.ty;
            let super::super::super::constant::Kind::Definition { value, .. } = constant.kind
            else {
                status = Err(Fail::Invalid.into());
                return;
            };
            let res = core.open_term(ty_term).and_then(|expected| {
                core.check_goal(value, &scope, expected, false)?;
                Ok(())
            });
            total_steps = core.steps;
            status = res;
            core.limits = saved;
        })
        .map_err(|err| format!("{err:?}"))?;
    Ok((status, total_steps))
}

fn measure_proj_ref_vs_head(
    script: &Script,
    struct_name: &str,
    subject_count: usize,
    idx: u32,
) -> Made<(u64, u64)> {
    let names: Vec<String> = (0..subject_count).map(|i| format!("s{i}")).collect();
    let queries: Vec<(&str, u32)> = names.iter().map(|s| (s.as_str(), idx)).collect();
    let mut fast = open_and_run(script, Setup::PLAIN)?;
    let mut slow = open_and_run(script, Setup::PLAIN)?;
    let fast_out = run_sequence(
        &mut fast,
        struct_name,
        &queries,
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    let slow_out = run_sequence(
        &mut slow,
        struct_name,
        &queries,
        false,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    for (k, ((f, _, _, _, _), (s, _, _, _, _))) in fast_out.iter().zip(slow_out.iter()).enumerate()
    {
        assert!(f.is_ok(), "{struct_name} probe {k} fast failed: {f:?}");
        assert_eq!(f, s, "{struct_name} probe {k} mismatch");
    }
    let f_steps: u64 = fast_out.iter().map(|(_, s, _, _, _)| *s).sum();
    let s_steps: u64 = slow_out.iter().map(|(_, s, _, _, _)| *s).sum();
    Ok((f_steps, s_steps))
}

#[test]
fn closed_field_fold_does_not_overcharge_steps() -> Made<()> {
    let mut text = String::from(
        "(axiom A () Type)\n\
         (axiom op () (-> A (-> A A)))\n\
         (data Box () 0 0 0 - Type\n\
           ((Box.mk 1 (! (f0 A) Box)))\n\
           ((Box.rec (u) n 1 1 ((m (-> Box (S u))) (i (! (f0 A) (m (Box.mk f0)))))\n\
             (! (t Box) (m t)) ((Box.mk 1 (\\ (f0 A) (i f0)))))))\n",
    );
    let mut body = String::from("(. Box 0 b0)");
    for i in 1..64_usize {
        body = format!("(op {body} (. Box 0 b{i}))");
    }
    let mut binders = String::new();
    let mut ty = String::from("A");
    for i in 0..64_usize {
        let _ = write!(binders, " (b{i} Box)");
        let _ = writeln!(text, "(axiom s{i} () Box)");
        ty = format!("(-> Box {ty})");
    }
    let _ = writeln!(text, "(def probe () {ty} (\\{binders} {body}))");
    let script = Script::parse(&text)?;
    let (f_steps, s_steps) = measure_proj_ref_vs_head(&script, "Box", 64, 0)?;
    assert!(
        f_steps <= s_steps,
        "closed-field projections overcharged: head={f_steps} > ref={s_steps}"
    );
    let (res, steps) = check_def_steps(&script, 461)?;
    assert_eq!(
        res,
        Ok(()),
        "closed-field fold rejected at 461 steps (took {steps})"
    );
    assert!(
        steps <= 461,
        "closed-field fold took {steps} steps (expected <= 461)"
    );
    Ok(())
}

#[test]
fn open_let_domain_does_not_double_charge_steps() -> Made<()> {
    let mut text = String::from(
        "(axiom A () Type)\n\
         (axiom P () (-> A Type))\n\
         (axiom op () (-> A (-> A A)))\n\
         (axiom use () (! (x A) (-> (P x) A)))\n\
         (data LetBox () 0 0 0 - Type\n\
           ((LetBox.mk 2 (! (x A) (z (let y A x (P y))) LetBox)))\n\
           ((LetBox.rec (u) n 1 1 ((m (-> LetBox (S u))) (i (! (x A) (z (let y A x (P y))) (m (LetBox.mk x z)))))\n\
             (! (t LetBox) (m t)) ((LetBox.mk 2 (\\ (x A) (z (let y A x (P y))) (i x z)))))))\n",
    );
    let mut body = String::from("(use (. LetBox 0 b0) (. LetBox 1 b0))");
    for i in 1..16_usize {
        body = format!("(op {body} (use (. LetBox 0 b{i}) (. LetBox 1 b{i})))");
    }
    let mut binders = String::new();
    let mut ty = String::from("A");
    for i in 0..16_usize {
        let _ = write!(binders, " (b{i} LetBox)");
        let _ = writeln!(text, "(axiom s{i} () LetBox)");
        ty = format!("(-> LetBox {ty})");
    }
    let _ = writeln!(text, "(def probe () {ty} (\\{binders} {body}))");
    let script = Script::parse(&text)?;
    let (f_steps, s_steps) = measure_proj_ref_vs_head(&script, "LetBox", 16, 1)?;
    assert!(
        f_steps <= s_steps,
        "open let domain double-charged: head={f_steps} > ref={s_steps}"
    );
    let (res, steps) = check_def_steps(&script, 258)?;
    assert_eq!(
        res,
        Ok(()),
        "open let domain rejected at 258 steps (took {steps})"
    );
    assert!(
        steps <= 258,
        "open let domain took {steps} steps (expected <= 258)"
    );
    Ok(())
}

fn shift_shape(shape: &mut super::super::super::model::script::Shape, at: u32, delta: u32) {
    use super::super::super::model::script::Shape;
    let shift = |id: &mut u32| {
        if *id >= at {
            *id = id.saturating_add(delta);
        }
    };
    match shape {
        Shape::App(f, x) | Shape::Lam(f, x) | Shape::Pi(f, x) => {
            shift(f);
            shift(x);
        }
        Shape::Let(t, v, b) => {
            shift(t);
            shift(v);
            shift(b);
        }
        Shape::Proj(_, _, v) => shift(v),
        _ => {}
    }
}

fn shift_decl(decl: &mut Declaration, at: u32, delta: u32) {
    let shift = |id: &mut crate::expr::ExprId| {
        if id.0 >= at {
            id.0 = id.0.saturating_add(delta);
        }
    };
    match decl {
        Declaration::Axiom { header, .. }
        | Declaration::Opaque { header, .. }
        | Declaration::Quot { header, .. }
        | Declaration::Inductive { header, .. }
        | Declaration::Constructor { header, .. } => shift(&mut header.ty),
        Declaration::Definition { header, value, .. } => {
            shift(&mut header.ty);
            shift(value);
        }
        Declaration::Theorem { header, value, .. } => {
            shift(&mut header.ty);
            if let crate::expr::Proof::Term(expr) = value {
                shift(expr);
            }
        }
        Declaration::Recursor { header, rules, .. } => {
            shift(&mut header.ty);
            for rule in rules {
                shift(&mut rule.rhs);
            }
        }
    }
}

fn rewrite_dag_script() -> Made<Script> {
    use super::super::super::model::script::Shape;
    let mut text = String::from(
        "(axiom A () Type)\n\
         (axiom op () (-> A (-> A A)))\n\
         (axiom P () (-> A Type))\n\
         (axiom use () (! (x A) (-> (P x) A)))\n\
         (data DagBox () 0 0 0 - Type\n\
           ((DagBox.mk 2 (! (x A) (z (P x)) DagBox)))\n\
           ((DagBox.rec (u) n 1 1 ((m (-> DagBox (S u))) (i (! (x A) (z (P x)) (m (DagBox.mk x z)))))\n\
             (! (t DagBox) (m t)) ((DagBox.mk 2 (\\ (x A) (z (P x)) (i x z)))))))\n",
    );
    let mut body = String::from("(use (. DagBox 0 b0) (. DagBox 1 b0))");
    for i in 1..16_usize {
        body = format!("(op {body} (use (. DagBox 0 b{i}) (. DagBox 1 b{i})))");
    }
    let mut binders = String::new();
    let mut ty = String::from("A");
    for i in 0..16_usize {
        let _ = write!(binders, " (b{i} DagBox)");
        let _ = writeln!(text, "(axiom s{i} () DagBox)");
        ty = format!("(-> DagBox {ty})");
    }
    let _ = writeln!(text, "(def probe () {ty} (\\{binders} {body}))");
    let mut script = Script::parse(&text)?;
    let find_const = |shapes: &[Shape], target: &str| -> Option<u32> {
        shapes
            .iter()
            .enumerate()
            .find_map(|(at, shape)| match shape {
                Shape::Const(name, ls) if name == target && ls.is_empty() => u32::try_from(at).ok(),
                _ => None,
            })
    };
    let p_id = find_const(&script.shapes, "P").ok_or("missing P")?;
    let px_at = script
        .shapes
        .iter()
        .position(|shape| matches!(shape, Shape::App(fn_id, _) if *fn_id == p_id))
        .ok_or("missing P x")?;
    let Some(&Shape::App(_, var_id)) = script.shapes.get(px_at) else {
        return Err(String::from("bad P x shape"));
    };
    let insert_at = u32::try_from(px_at).map_err(|_| "len")?;
    let mut dag = Vec::with_capacity(19);
    let op_slot = insert_at;
    dag.push(Shape::Const(String::from("op"), Vec::new()));
    let mut cur = var_id;
    for _ in 0..9_usize {
        let f = insert_at.saturating_add(u32::try_from(dag.len()).map_err(|_| "len")?);
        dag.push(Shape::App(op_slot, cur));
        let next = insert_at.saturating_add(u32::try_from(dag.len()).map_err(|_| "len")?);
        dag.push(Shape::App(f, cur));
        cur = next;
    }
    let delta = u32::try_from(dag.len()).map_err(|_| "delta")?;
    let p_targets: Vec<usize> = script
        .shapes
        .iter()
        .enumerate()
        .filter_map(|(at, shape)| match shape {
            Shape::App(fn_id, arg_id)
                if matches!(script.shapes.get(index(*fn_id)), Some(Shape::Const(n, ls)) if n == "P" && ls.is_empty())
                    && matches!(script.shapes.get(index(*arg_id)), Some(Shape::Var(0))) =>
            {
                Some(at)
            }
            _ => None,
        })
        .collect();
    for shape in &mut script.shapes {
        shift_shape(shape, insert_at, delta);
    }
    for item in &mut script.items {
        for decl in item {
            shift_decl(decl, insert_at, delta);
        }
    }
    for at in p_targets {
        if let Some(slot) = script.shapes.get_mut(at) {
            *slot = Shape::App(p_id, cur);
        }
    }
    script.shapes.splice(px_at..px_at, dag);
    Ok(script)
}

#[test]
fn shared_dependent_app_dag_preserves_memoization() -> Made<()> {
    let script = rewrite_dag_script()?;
    let (f_steps, s_steps) = measure_proj_ref_vs_head(&script, "DagBox", 16, 1)?;
    assert!(
        f_steps <= s_steps,
        "shared dependent app DAG lost memoization: head={f_steps} > ref={s_steps}"
    );
    let (res, steps) = check_def_steps(&script, 2000)?;
    assert_eq!(
        res,
        Ok(()),
        "shared dependent app DAG rejected at 2000 steps (took {steps})"
    );
    assert!(
        steps <= 752,
        "shared dependent app DAG took {steps} steps (expected <= 752)"
    );
    Ok(())
}
