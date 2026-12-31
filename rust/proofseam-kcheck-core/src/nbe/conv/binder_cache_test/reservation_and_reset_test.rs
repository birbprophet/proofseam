use alloc::vec::Vec;

use super::super::super::super::fail::{Fail, Res};
use super::super::super::super::library::Library;
use super::super::super::super::recall::WarmBinders;
use super::super::super::super::state::{Core, Switches};
use super::super::super::super::tables::Tables;
use super::super::super::super::term::Node;
use super::super::super::super::value::{Scope, Val};
use super::super::{
    FarRun, Recorder, TAG_SPARSE, WARM_WORDS, finish, try_box_far_run, try_box_far_run_with,
};
use super::{
    BIG, PairSpec, build_dense_capture_pair, build_none_far_tail, distinct_outer_dom, measure_conv,
    wrap_pair,
};

fn check_sparse_chosen_when_strictly_shorter(tables: &Tables, library: &Library) -> Res<()> {
    let mut small_count = Core::new(tables, library, BIG, Switches::ALL, true, None);
    let zero = small_count.levels.zero();
    let prop = small_count.make(Node::Sort(zero))?;
    let dom = small_count.sort(zero)?;
    let mut tail = prop;
    for _ in 0..15_u32 {
        tail = small_count.make(Node::Pi(prop, tail))?;
    }
    let far = small_count.make(Node::BVar(200))?;
    let tail = small_count.make(Node::Pi(far, tail))?;
    let (a0, b0) = wrap_pair(
        &mut small_count,
        PairSpec {
            root: 0,
            tail,
            prop,
            tag: 0,
            step0: dom,
            filler: dom,
            left_cap: dom,
            right_cap: dom,
            depth: 220,
            lam: false,
        },
    )?;
    assert!(small_count.conv(a0, b0)?);
    assert_eq!(
        small_count.heap.warm_binders.words.first(),
        Some(&TAG_SPARSE)
    );
    let (a1, b1) = wrap_pair(
        &mut small_count,
        PairSpec {
            root: 0,
            tail,
            prop,
            tag: 1,
            step0: dom,
            filler: dom,
            left_cap: dom,
            right_cap: dom,
            depth: 220,
            lam: false,
        },
    )?;
    let (eq1, steps1, nodes1) = measure_conv(&mut small_count, a1, b1)?;
    assert!(eq1 && (steps1, nodes1) == (4, 0));

    let mut none_in_range = Core::new(tables, library, BIG, Switches::ALL, true, None);
    let zero_n = none_in_range.levels.zero();
    let prop_n = none_in_range.make(Node::Sort(zero_n))?;
    let dom_n = none_in_range.sort(zero_n)?;
    let mut gap_tail = prop_n;
    for _ in 0..6_u32 {
        gap_tail = none_in_range.make(Node::Pi(prop_n, gap_tail))?;
    }
    for i in (0..10_u32).rev() {
        let v = none_in_range.make(Node::BVar(32_u32.saturating_add(i.saturating_mul(2))))?;
        gap_tail = none_in_range.make(Node::Pi(v, gap_tail))?;
    }
    let mut scope = Scope::empty();
    for pos in 0..43_u32 {
        let idx_in_tail = 43_u32.saturating_sub(pos);
        let val = if idx_in_tail == 31 { Val::NONE } else { dom_n };
        none_in_range.heap.extend(&mut scope, val)?;
    }
    let left_t = none_in_range.make(Node::Pi(prop_n, gap_tail))?;
    let rdom0 = distinct_outer_dom(&mut none_in_range, prop_n, 0)?;
    let right_t0 = none_in_range.make(Node::Pi(rdom0, gap_tail))?;
    let ga0 = none_in_range.eval(left_t, &scope)?;
    let gb0 = none_in_range.eval(right_t0, &scope)?;
    assert!(none_in_range.conv(ga0, gb0)?);
    assert_eq!(
        none_in_range.heap.warm_binders.words.first(),
        Some(&TAG_SPARSE)
    );
    let rdom1 = distinct_outer_dom(&mut none_in_range, prop_n, 1)?;
    let right_t1 = none_in_range.make(Node::Pi(rdom1, gap_tail))?;
    let ga1 = none_in_range.eval(left_t, &scope)?;
    let gb1 = none_in_range.eval(right_t1, &scope)?;
    let (geq1, gsteps1, gnodes1) = measure_conv(&mut none_in_range, ga1, gb1)?;
    assert!(geq1 && (gsteps1, gnodes1) == (4, 0));
    Ok(())
}

#[test]
fn changed_prefix_shared_suffix_prefers_shorter_dense_and_preserves_budget() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let depth = 300_u32;
    let cases = [
        (128_u32, 1_u32, 19_u32, 172_u64),
        (129, 1, 19, 173),
        (144, 1, 24, 193),
    ];
    for (captures, offset, replace_at, main_steps) in cases {
        let mut warm = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
        let mut none = Core::new(&tables, &library, BIG, Switches::NONE, true, None);
        let (prop_w, orig_w, changed_w) =
            build_dense_capture_pair(&mut warm, captures, offset, replace_at)?;
        let (prop_n, orig_n, changed_n) =
            build_dense_capture_pair(&mut none, captures, offset, replace_at)?;
        let zero_w = warm.levels.zero();
        let zero_n = none.levels.zero();
        let dom_w = warm.sort(zero_w)?;
        let dom_n = none.sort(zero_n)?;
        let (a0_w, b0_w) = wrap_pair(
            &mut warm,
            PairSpec {
                root: 0,
                tail: orig_w,
                prop: prop_w,
                tag: 0,
                step0: dom_w,
                filler: dom_w,
                left_cap: dom_w,
                right_cap: dom_w,
                depth,
                lam: false,
            },
        )?;
        let (a0_n, b0_n) = wrap_pair(
            &mut none,
            PairSpec {
                root: 0,
                tail: orig_n,
                prop: prop_n,
                tag: 0,
                step0: dom_n,
                filler: dom_n,
                left_cap: dom_n,
                right_cap: dom_n,
                depth,
                lam: false,
            },
        )?;
        let (eq0_w, steps0_w, _) = measure_conv(&mut warm, a0_w, b0_w)?;
        let (eq0_n, steps0_n, _) = measure_conv(&mut none, a0_n, b0_n)?;
        assert!(eq0_w && eq0_n);
        assert_ne!(warm.heap.warm_binders.words.first(), Some(&TAG_SPARSE));

        let (a1_w, b1_w) = wrap_pair(
            &mut warm,
            PairSpec {
                root: 0,
                tail: changed_w,
                prop: prop_w,
                tag: 1,
                step0: dom_w,
                filler: dom_w,
                left_cap: dom_w,
                right_cap: dom_w,
                depth,
                lam: false,
            },
        )?;
        let (a1_n, b1_n) = wrap_pair(
            &mut none,
            PairSpec {
                root: 0,
                tail: changed_n,
                prop: prop_n,
                tag: 1,
                step0: dom_n,
                filler: dom_n,
                left_cap: dom_n,
                right_cap: dom_n,
                depth,
                lam: false,
            },
        )?;
        let (eq1_w, steps1_w, _) = measure_conv(&mut warm, a1_w, b1_w)?;
        let (eq1_n, steps1_n, _) = measure_conv(&mut none, a1_n, b1_n)?;
        assert!(eq1_w && eq1_n);
        assert!(steps1_w < steps0_w);
        let warm_total = steps0_w.saturating_add(steps1_w);
        let none_total = steps0_n.saturating_add(steps1_n);
        assert!(warm_total <= main_steps);
        assert!(warm_total <= none_total);
        assert!(warm.heap.warm_binders.words.len() <= WARM_WORDS);
    }
    check_sparse_chosen_when_strictly_shorter(&tables, &library)
}

#[test]
fn reset_clears_warm_binders_and_matches_fresh_core() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let (prop, tail) = build_none_far_tail(&mut core, 512, false)?;
    let zero = core.levels.zero();
    let dom = core.sort(zero)?;
    let (a, b) = wrap_pair(
        &mut core,
        PairSpec {
            root: 0,
            tail,
            prop,
            tag: 0,
            step0: dom,
            filler: Val::NONE,
            left_cap: dom,
            right_cap: dom,
            depth: 512,
            lam: false,
        },
    )?;
    assert!(core.conv(a, b)?);
    assert_ne!(core.heap.warm_binders.slots.len(), 0);
    core.reset();
    assert_eq!(core.heap.warm_binders, WarmBinders::default());
    let (prop2, tail2) = build_none_far_tail(&mut core, 512, false)?;
    let dom2 = core.sort(zero)?;
    let (a2, b2) = wrap_pair(
        &mut core,
        PairSpec {
            root: 0,
            tail: tail2,
            prop: prop2,
            tag: 0,
            step0: dom2,
            filler: Val::NONE,
            left_cap: dom2,
            right_cap: dom2,
            depth: 512,
            lam: false,
        },
    )?;
    let (_, steps_after, _) = measure_conv(&mut core, a2, b2)?;
    let mut fresh = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let (prop_f, tail_f) = build_none_far_tail(&mut fresh, 512, false)?;
    let dom_f = fresh.sort(zero)?;
    let (af, bf) = wrap_pair(
        &mut fresh,
        PairSpec {
            root: 0,
            tail: tail_f,
            prop: prop_f,
            tag: 0,
            step0: dom_f,
            filler: Val::NONE,
            left_cap: dom_f,
            right_cap: dom_f,
            depth: 512,
            lam: false,
        },
    )?;
    let (_, steps_fresh, _) = measure_conv(&mut fresh, af, bf)?;
    assert_eq!(steps_after, steps_fresh);
    Ok(())
}

fn make_far_run(step: usize, scope: Scope, frame: Scope) -> FarRun {
    FarRun {
        start_step: step,
        base_scope: scope,
        base_frame: frame,
        doms: Vec::new(),
        locals: Vec::new(),
    }
}

fn check_far_conv_matches_uncached(
    tables: &Tables,
    library: &Library,
    mismatch: bool,
) -> Res<bool> {
    let mut cached = Core::new(tables, library, BIG, Switches::ALL, true, None);
    let mut reference = Core::new(tables, library, BIG, Switches::NONE, true, None);
    let (prop_c, tail_c) = build_none_far_tail(&mut cached, 512, false)?;
    let (prop_r, tail_r) = build_none_far_tail(&mut reference, 512, false)?;
    let zero_c = cached.levels.zero();
    let one_c = cached.levels.succ(zero_c).ok_or(Fail::Nodes)?;
    let zero_r = reference.levels.zero();
    let one_r = reference.levels.succ(zero_r).ok_or(Fail::Nodes)?;
    let dom_c = cached.sort(zero_c)?;
    let dom_r = reference.sort(zero_r)?;
    let right_c = if mismatch { cached.sort(one_c)? } else { dom_c };
    let right_r = if mismatch {
        reference.sort(one_r)?
    } else {
        dom_r
    };
    let (lhs_c, rhs_c) = wrap_pair(
        &mut cached,
        PairSpec {
            root: 0,
            tail: tail_c,
            prop: prop_c,
            tag: u32::from(mismatch),
            step0: dom_c,
            filler: Val::NONE,
            left_cap: dom_c,
            right_cap: right_c,
            depth: 512,
            lam: false,
        },
    )?;
    let (lhs_r, rhs_r) = wrap_pair(
        &mut reference,
        PairSpec {
            root: 0,
            tail: tail_r,
            prop: prop_r,
            tag: u32::from(mismatch),
            step0: dom_r,
            filler: Val::NONE,
            left_cap: dom_r,
            right_cap: right_r,
            depth: 512,
            lam: false,
        },
    )?;
    let got = cached.conv(lhs_c, rhs_c)?;
    let expected = reference.conv(lhs_r, rhs_r)?;
    assert_eq!(got, expected);
    Ok(got)
}

#[test]
fn far_run_reservation_failure_abandons_cleanly_without_corrupting_state() -> Res<()> {
    assert_eq!(
        core::mem::size_of::<Recorder>(),
        core::mem::size_of::<usize>().saturating_mul(5)
    );
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let (prop, far_tail) = build_none_far_tail(&mut core, 512, false)?;
    let mut near_open = core.make(Node::BVar(10))?;
    for _ in 0..10_u32 {
        near_open = core.make(Node::Pi(prop, near_open))?;
    }
    let zero = core.levels.zero();
    let dom = core.sort(zero)?;
    let mut scope = Scope::empty();
    core.heap.extend(&mut scope, dom)?;
    let mut recorder_empty = Recorder::new();
    let mut calls = 0_usize;
    assert!(try_box_far_run_with(make_far_run(1, scope, scope), |_| None).is_none());
    assert!(try_box_far_run_with(make_far_run(1, scope, scope), |_| Some(())).is_none());
    assert!(try_box_far_run(make_far_run(1, scope, scope)).is_some());
    recorder_empty.stage_with(
        &core.heap.terms,
        far_tail,
        (&scope, &scope),
        (1, 1),
        |run| {
            calls = calls.saturating_add(1);
            try_box_far_run_with(run, |_| None)
        },
    );
    assert_eq!(calls, 1);
    assert!(recorder_empty.far_run.is_none());
    assert!(recorder_empty.far_aborted);
    assert!(recorder_empty.staged.is_empty());
    recorder_empty.track_step(prop, dom);
    recorder_empty.stage_with(
        &core.heap.terms,
        far_tail,
        (&scope, &scope),
        (1, 2),
        |run| {
            calls = calls.saturating_add(1);
            try_box_far_run(run)
        },
    );
    assert_eq!(calls, 1);
    assert!(recorder_empty.staged.is_empty());
    finish(&mut core.heap, &recorder_empty, prop, None, 0, 0);
    assert_eq!(core.heap.warm_binders, WarmBinders::default());

    let mut recorder_mixed = Recorder::new();
    recorder_mixed.stage(&core.heap.terms, near_open, &scope, &scope, 1, 1);
    assert_eq!(recorder_mixed.staged.len(), 1);
    recorder_mixed.stage_with(
        &core.heap.terms,
        far_tail,
        (&scope, &scope),
        (1, 2),
        |run| try_box_far_run_with(run, |_| Some(())),
    );
    assert_eq!(recorder_mixed.staged.len(), 1);
    assert!(recorder_mixed.far_run.is_none());
    assert!(recorder_mixed.far_aborted);
    recorder_mixed.track_step(prop, dom);
    finish(&mut core.heap, &recorder_mixed, prop, None, 0, 0);
    assert_eq!(core.heap.warm_binders.words.len(), 1);

    let mut recorder_ok = Recorder::new();
    recorder_ok.stage_with(
        &core.heap.terms,
        far_tail,
        (&scope, &scope),
        (1, 1),
        try_box_far_run,
    );
    assert_eq!(recorder_ok.staged.len(), 1);
    assert!(recorder_ok.far_run.is_some());
    assert!(!recorder_ok.far_aborted);
    recorder_ok.track_step(prop, dom);
    assert_eq!(
        recorder_ok.far_run.as_deref().map(|[fr]| fr.doms.len()),
        Some(1)
    );

    assert!(check_far_conv_matches_uncached(&tables, &library, false)?);
    assert!(!check_far_conv_matches_uncached(&tables, &library, true)?);
    Ok(())
}
