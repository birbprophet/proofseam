use alloc::format;

use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::super::value::Scope;
use super::helpers_test::{build_proj_chain, pure_proj_spine, push_mixed_big_term};
use super::{make_core, push_node, setup_base, term_of};
use crate::expr::{ExportId, ExportNode};
use crate::level::NameId;

fn push_test_axiom(library: &mut Library, name: NameId, ty: TermId, arity: usize) {
    use super::super::super::constant::{Constant, Form, Kind, Proof};
    use super::super::super::table::index;

    let place = library.constants.len();
    library.constants.push(Constant {
        params: 0,
        arity,
        ty,
        kind: Kind::Axiom,
        proof: Proof::Never,
        skip: 0,
        pmask: 0,
        form: Form::plain(ty),
    });
    let slot = index(name.0);
    if library.by_name.len() <= slot {
        library.by_name.resize(slot.saturating_add(1), 0);
    }
    if let Some(entry) = library.by_name.get_mut(slot) {
        *entry = u32::try_from(place.saturating_add(1)).unwrap_or(0);
    }
}

fn make_mixed_tel_core<'a>(
    tables: &'a Tables,
    library: &'a Library,
    prop_term: TermId,
    struct_name: NameId,
    other_name: NameId,
    switches: Switches,
) -> Made<(Core<'a>, Scope)> {
    let mut c = make_core(tables, library, LIMITS, switches);
    c.visible = library.constants.len();
    let prop_val = c
        .eval(prop_term, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let a0 = c.heap.local(0, prop_val).map_err(|e| format!("{e:?}"))?;
    let a1 = c.heap.local(1, prop_val).map_err(|e| format!("{e:?}"))?;
    let arg_spine = build_proj_chain(&mut c, a1, struct_name, other_name, 7, None, None)
        .map_err(|e| format!("{e:?}"))?;
    let bad_spine = build_proj_chain(&mut c, a1, struct_name, other_name, 7, None, Some(2))
        .map_err(|e| format!("{e:?}"))?;
    let ty_a2_mixed = c
        .heap
        .apply(a0, &[arg_spine])
        .map_err(|e| format!("{e:?}"))?;
    let ty_a2_small = c.heap.apply(a0, &[a1]).map_err(|e| format!("{e:?}"))?;
    let ty_a2_bad = c
        .heap
        .apply(a0, &[bad_spine])
        .map_err(|e| format!("{e:?}"))?;
    let a2_mixed = c.heap.local(2, ty_a2_mixed).map_err(|e| format!("{e:?}"))?;
    let a2_small = c.heap.local(3, ty_a2_small).map_err(|e| format!("{e:?}"))?;
    let a2_bad = c.heap.local(4, ty_a2_bad).map_err(|e| format!("{e:?}"))?;
    let mut tscope = Scope::empty();
    for local in [a0, a1, a2_mixed, a2_small, a2_bad] {
        tscope = c.heap.bind(&tscope, local).map_err(|e| format!("{e:?}"))?;
    }
    Ok((c, tscope))
}

fn ensure_param_small_fit(core: &mut Core<'_>, name: NameId, ty: TermId) -> Made<bool> {
    use super::super::super::constant::TelParam;

    let span = core
        .caches
        .telescopes
        .ensure(&core.heap.terms, name, ty, 3)
        .ok_or("span")?;
    Ok(core
        .caches
        .telescopes
        .param(span, 2)
        .ok_or("param2")?
        .has(TelParam::SMALL_FIT))
}

fn check_tel_app_steps(
    core: &mut Core<'_>,
    name: NameId,
    ty: TermId,
    call: TermId,
    head: TermId,
    args: &[TermId],
    scope: &Scope,
) -> Made<u64> {
    use super::super::super::constant::{TelCheckCtx, check_const_app_entry};

    assert!(ensure_param_small_fit(core, name, ty)?);
    let base = core.spine.len();
    for &arg in args.iter().rev() {
        core.spine.push(arg);
    }
    let before = core.steps;
    let out = check_const_app_entry(
        core,
        &TelCheckCtx {
            head,
            name,
            levels: 0,
            scope,
            want: true,
            base,
            args: core.args.len(),
        },
    )
    .map_err(|e| format!("tel {e:?}"))?
    .ok_or("missing tel")?;
    assert!(out.done);
    let tel_steps = core.steps.saturating_sub(before);
    core.spine.truncate(base);
    let _ = core
        .check(call, scope, true)
        .map_err(|e| format!("{e:?}"))?;
    Ok(tel_steps)
}

#[test]
fn expect_tel_keeps_zero_step_fit_for_mixed_app_proj_trees() -> Made<()> {
    let (mut tables, mut library, _comb, struct_name, prop) = setup_base(LIMITS)?;
    let _ = library.note_params(&[]).map_err(|e| format!("{e:?}"))?;
    let other_name = tables.intern_name("Other").ok_or("Other")?;
    let c_mixed_name = tables.intern_name("c_mixed").ok_or("c_mixed")?;
    let c_small_name = tables.intern_name("c_small").ok_or("c_small")?;
    let c_big_name = tables.intern_name("c_big").ok_or("c_big")?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let v2 = push_node(&mut tables, ExportNode::BVar(2))?;
    let v3 = push_node(&mut tables, ExportNode::BVar(3))?;
    let v4 = push_node(&mut tables, ExportNode::BVar(4))?;
    let prop_term = term_of(&tables, prop)?;
    let proj_v0 = *pure_proj_spine(&mut tables, struct_name, v0, 7)?
        .last()
        .ok_or("proj_v0")?;
    let astra_exp = push_node(&mut tables, ExportNode::App(v1, proj_v0))?;
    let small_exp = push_node(&mut tables, ExportNode::App(v1, v0))?;
    let (big_exp, _) = push_mixed_big_term(&mut tables, v0, v1, proj_v0)?;
    let pi_of = |tables: &mut Tables, dom: ExportId| -> Made<TermId> {
        let p2 = push_node(tables, ExportNode::Forall(dom, prop))?;
        let p1 = push_node(tables, ExportNode::Forall(prop, p2))?;
        let p0 = push_node(tables, ExportNode::Forall(prop, p1))?;
        term_of(tables, p0)
    };
    let (ty_mixed, ty_small, ty_big) = (
        pi_of(&mut tables, astra_exp)?,
        pi_of(&mut tables, small_exp)?,
        pi_of(&mut tables, big_exp)?,
    );
    let c_mixed_head = push_node(&mut tables, ExportNode::Const(c_mixed_name, empty))?;
    let c_small_head = push_node(&mut tables, ExportNode::Const(c_small_name, empty))?;
    let app_of = |tables: &mut Tables, head: ExportId, last: ExportId| -> Made<TermId> {
        let a = push_node(tables, ExportNode::App(head, v4))?;
        let b = push_node(tables, ExportNode::App(a, v3))?;
        let c = push_node(tables, ExportNode::App(b, last))?;
        term_of(tables, c)
    };
    let (t_v1, t_v2, t_v3, t_v4) = (
        term_of(&tables, v1)?,
        term_of(&tables, v2)?,
        term_of(&tables, v3)?,
        term_of(&tables, v4)?,
    );
    let (h_mixed, h_small) = (
        term_of(&tables, c_mixed_head)?,
        term_of(&tables, c_small_head)?,
    );
    let call_mixed = app_of(&mut tables, c_mixed_head, v2)?;
    let call_small = app_of(&mut tables, c_small_head, v1)?;
    let call_bad = app_of(&mut tables, c_mixed_head, v0)?;
    for (name, ty) in [
        (c_mixed_name, ty_mixed),
        (c_small_name, ty_small),
        (c_big_name, ty_big),
    ] {
        push_test_axiom(&mut library, name, ty, 0);
    }

    for switches in [Switches::ALL, Switches::NONE] {
        let (mut c_mixed, scope_mixed) = make_mixed_tel_core(
            &tables,
            &library,
            prop_term,
            struct_name,
            other_name,
            switches,
        )?;
        assert!(!ensure_param_small_fit(&mut c_mixed, c_big_name, ty_big)?);
        let steps_mixed = check_tel_app_steps(
            &mut c_mixed,
            c_mixed_name,
            ty_mixed,
            call_mixed,
            h_mixed,
            &[t_v4, t_v3, t_v2],
            &scope_mixed,
        )?;
        let (mut c_small, scope_small) = make_mixed_tel_core(
            &tables,
            &library,
            prop_term,
            struct_name,
            other_name,
            switches,
        )?;
        let steps_small = check_tel_app_steps(
            &mut c_small,
            c_small_name,
            ty_small,
            call_small,
            h_small,
            &[t_v4, t_v3, t_v1],
            &scope_small,
        )?;
        assert_eq!(steps_mixed, steps_small);
        assert!(c_mixed.check(call_bad, &scope_mixed, true).is_err());
    }
    Ok(())
}
