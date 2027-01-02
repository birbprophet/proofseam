use alloc::vec::Vec;

use super::super::super::super::fail::{Code, Fail};
use super::super::super::super::source::Source;
use super::super::super::super::table::index;
use super::super::super::super::term::Node;
use super::super::super::{Cell, FLAT_APP_LIMIT, Heap, Reach, Scope, Shape, Val};
use super::super::{NODES, applied, check_reads, filled};
use crate::level::{LevelArena, LevelId, NameId};

fn heap_state(heap: &Heap<'_>) -> [usize; 9] {
    [
        heap.slots.len(),
        heap.pool.len(),
        heap.args.len(),
        heap.vars.len(),
        heap.roots.len(),
        heap.contexts.len(),
        heap.skips.len(),
        heap.buffer.len(),
        usize::try_from(heap.anchor_contexts).unwrap_or(usize::MAX),
    ]
}

fn fill_to_capacity<T>(vec: &mut Vec<T>, make: impl FnMut() -> T) {
    let gap = vec.capacity().saturating_sub(vec.len());
    vec.extend(core::iter::repeat_with(make).take(gap));
}

fn expect_oom<T: core::fmt::Debug>(
    heap: &mut Heap<'_>,
    target: super::super::super::heap_reserve_probe::Target,
    run: impl FnOnce(&mut Heap<'_>) -> Result<T, Code>,
) {
    let before = heap_state(heap);
    super::super::super::heap_reserve_probe::set_fail_next(Some(target));
    let got = run(heap);
    assert!(
        !super::super::super::heap_reserve_probe::take(target),
        "probe {target:?} was not triggered"
    );
    assert_eq!(got.err(), Some(Code::from(Fail::Nodes)), "{target:?}");
    assert_eq!(heap_state(heap), before, "{target:?}");
}

#[test]
fn heap_pool_slots_args_and_skips_oom_fail_atomically() -> Result<(), Code> {
    use super::super::super::heap_reserve_probe::Target;

    let mut source = Source::new(NODES);
    source.intern_levels(&[LevelId(0)]).ok_or(Fail::Nodes)?;
    let levels = LevelArena::new();
    let mut heap = Heap::new(&source, NODES, true, true);
    let sort0 = heap.make(Cell::Sort(LevelId(0)))?;
    let a = heap.local(1, sort0)?;
    let b = heap.local(2, sort0)?;
    let c = heap.local(3, sort0)?;
    let root = heap.root(0, 0)?;
    let scoped = heap.scope(root)?;
    let lam_closed = heap.terms.make(&levels, Node::BVar(0))?;
    let lam_closed = heap
        .terms
        .make(&levels, Node::lam(lam_closed, lam_closed))?;
    let mut l2 = LevelArena::new();
    let pl = l2.param(NameId(0)).ok_or(Fail::Invalid)?;
    let rooted_term = heap.terms.make(&l2, Node::Sort(pl))?;
    let rooted_scope = heap.scope(root)?;
    let near_term = applied(&mut heap, &levels, &[0])?;
    let near_scope = heap.bind(&scoped, a)?;

    let slot_gap = heap.slots.capacity().saturating_sub(heap.slots.len());
    for i in 0..slot_gap {
        let lvl = LevelId(u32::try_from(i.saturating_add(10)).unwrap_or(u32::MAX));
        heap.make(Cell::Sort(lvl))?;
    }
    expect_oom(&mut heap, Target::Slots, |hp| {
        hp.make(Cell::Sort(LevelId(999)))
    });
    expect_oom(&mut heap, Target::Slots, |hp| hp.app(a, b));
    expect_oom(&mut heap, Target::Slots, |hp| {
        hp.close(Shape::Lam, lam_closed, &scoped)
    });
    expect_oom(&mut heap, Target::Slots, |hp| {
        hp.close(Shape::Lam, rooted_term, &rooted_scope)
    });
    expect_oom(&mut heap, Target::Slots, |hp| {
        hp.close(Shape::Thunk, near_term, &near_scope)
    });
    let added = heap.make(Cell::Sort(LevelId(999)))?;
    assert_eq!(
        added,
        Val(u32::try_from(heap.slots.len().wrapping_sub(1)).map_err(|_| Fail::Nodes)?)
    );

    fill_to_capacity(&mut heap.pool, || 0);
    assert_eq!(heap.pool.len(), heap.pool.capacity());
    expect_oom(&mut heap, Target::Pool, |hp| {
        hp.close(Shape::Lam, rooted_term, &rooted_scope)
    });
    expect_oom(&mut heap, Target::Pool, |hp| {
        hp.close(Shape::Thunk, near_term, &near_scope)
    });
    let closed_ok = heap.close(Shape::Thunk, near_term, &near_scope)?;
    assert_eq!(heap.opened(closed_ok)?.root, 0);
    let closed_rooted = heap.close(Shape::Lam, rooted_term, &rooted_scope)?;
    assert_eq!(heap.opened(closed_rooted)?.root, root);

    fill_to_capacity(&mut heap.args, || Val::NONE);
    expect_oom(&mut heap, Target::Args, |hp| hp.app(sort0, a));
    expect_oom(&mut heap, Target::Args, |hp| hp.apply(sort0, &[a, b]));
    expect_oom(&mut heap, Target::Args, |hp| hp.apply(sort0, &[a, b, c]));
    expect_oom(&mut heap, Target::Args, |hp| {
        hp.apply(sort0, &[a, b, c, a, b, c, a, b])
    });
    let app8 = heap.apply(sort0, &[a, b, c, a, b, c, a, b])?;
    assert_eq!(heap.app_arity(app8), 8);

    let full64 = heap.apply(sort0, &[a; FLAT_APP_LIMIT])?;
    fill_to_capacity(&mut heap.skips, || (0, 0));
    expect_oom(&mut heap, Target::Skips, |hp| hp.app(full64, b));
    let step65 = heap.app(full64, b)?;
    assert_eq!(heap.app_arity(step65), FLAT_APP_LIMIT.saturating_add(1));

    Ok(())
}

fn check_deepen_pair_context_oom(
    heap: &mut Heap<'_>,
    base_scope: &Scope,
    a: Val,
    c: Val,
) -> Result<(), Code> {
    use super::super::super::heap_reserve_probe::Target;

    let outer = heap.deepen(base_scope, a)?;
    assert_ne!(outer.context, 0);
    let promoted = heap.extend_chain(outer.context, &[c])?.ok_or(Fail::Nodes)?;
    assert!(
        heap.contexts
            .get(index(promoted))
            .is_some_and(|ctx| ctx.is_anchor())
    );
    let mut inner_frame = Scope::empty();
    assert!(heap.known_contexts.seek(inner_frame.context, c.0).is_err());
    fill_to_capacity(&mut heap.contexts, || super::super::super::Context {
        parent: 0,
        jump: 0,
        depth: 0,
        value: Val::NONE,
        level: 0,
    });
    let mandatory_before = heap.mandatory_contexts();
    let vars_before = heap.vars.len();
    expect_oom(heap, Target::Contexts, |hp| {
        hp.deepen_pair(&outer, &mut inner_frame, c)
    });
    assert_eq!(heap.mandatory_contexts(), mandatory_before);
    assert_eq!(heap.vars.len(), vars_before);
    assert!(
        heap.contexts
            .get(index(promoted))
            .is_some_and(|ctx| ctx.is_anchor())
    );
    assert_eq!(inner_frame.context, 0);
    assert_eq!(inner_frame.count, 0);
    assert!(heap.known_contexts.seek(inner_frame.context, c.0).is_err());
    let deepened = heap.deepen_pair(&outer, &mut inner_frame, c)?;
    assert_eq!(deepened.context, promoted);
    assert!(
        heap.contexts
            .get(index(promoted))
            .is_some_and(|ctx| !ctx.is_anchor())
    );
    assert!(heap.known_contexts.seek(0, c.0).is_ok());
    assert_eq!(inner_frame.count, 1);
    Ok(())
}

fn check_eta_spine_slots_oom(heap: &mut Heap<'_>, h: Val, a: Val, b: Val) {
    use super::super::super::heap_reserve_probe::Target;

    let mut spine = super::super::super::EtaSpine::new(heap, h, a, h);
    assert_eq!(spine.level, heap.level(a));
    fill_to_capacity(&mut heap.slots, || super::super::super::Slot {
        cell: Cell::Sort(LevelId(0)),
        level: Reach::EMPTY,
        head: Val::NONE,
    });
    let slots_before = heap.slots.len();
    super::super::super::heap_reserve_probe::set_fail_next(Some(Target::Slots));
    assert_eq!(spine.push(heap, b, h), Err(Fail::Nodes.into()));
    assert!(!super::super::super::heap_reserve_probe::take(Target::Slots));
    assert_eq!(heap.slots.len(), slots_before);
    assert_eq!(spine.level, heap.level(a));
    assert_eq!(spine.locals.len(), 0);
    assert!(spine.push(heap, b, h).is_ok());
    let made = spine.locals.last().map_or(Reach::VOID, |&v| heap.mark(v));
    let used = heap.level(a).max(heap.level(b));
    assert!(used.misses(made));
    assert_eq!(spine.level, used.max(made));
    assert_eq!(spine.locals.len(), 1);
}

#[test]
fn heap_buffer_joined_vars_roots_contexts_and_eta_oom_fail_atomically() -> Result<(), Code> {
    use super::super::super::heap_reserve_probe::Target;

    let levels = LevelArena::new();
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let h = heap.make(Cell::Sort(LevelId(0)))?;
    let a = heap.local(1, h)?;
    let b = heap.local(2, h)?;
    let (far_scope, far_vals) = filled(&mut heap, 40, 0)?;
    let far_term = applied(&mut heap, &levels, &[0, 35])?;
    expect_oom(&mut heap, Target::Buffer, |hp| {
        hp.close(Shape::Lam, far_term, &far_scope)
    });
    assert_eq!(heap.buffer.capacity(), 0);
    let far_ok = heap.close(Shape::Lam, far_term, &far_scope)?;
    check_reads(&mut heap, &[0, 35], far_ok, &far_vals)?;

    let app2 = heap.apply(h, &[a, b])?;
    heap.joined.clear();
    expect_oom(&mut heap, Target::Joined, |hp| hp.apply(app2, &[a, b]));
    assert_eq!(heap.joined.capacity(), 0);
    expect_oom(&mut heap, Target::Joined, |hp| hp.prefix(app2, 1));
    assert_eq!(heap.joined.capacity(), 0);
    assert_eq!(heap.prefix(app2, 1)?, heap.app(h, b)?);

    fill_to_capacity(&mut heap.vars, || Val::NONE);
    let base_scope = Scope::empty();
    expect_oom(&mut heap, Target::Vars, |hp| hp.bind(&base_scope, a));
    let mut frame = heap.root_frame(0)?;
    expect_oom(&mut heap, Target::Vars, |hp| hp.grow(&mut frame, a));
    expect_oom(&mut heap, Target::Vars, |hp| hp.deepen(&base_scope, a));
    let bound = heap.bind(&base_scope, a)?;
    assert_eq!(heap.lookup(&bound, 0), Ok(a));

    fill_to_capacity(&mut heap.roots, || (0, 0));
    expect_oom(&mut heap, Target::Roots, |hp| hp.root(10, 0));
    assert!(heap.known_roots.seek(10, 0).is_err());
    assert!(heap.root(10, 0)? > 0);

    let anchor = heap.extend_chain(0, &[a])?.ok_or(Fail::Nodes)?;
    fill_to_capacity(&mut heap.contexts, || super::super::super::Context {
        parent: 0,
        jump: 0,
        depth: 0,
        value: Val::NONE,
        level: 0,
    });
    let linked_before = heap.contexts.len();
    let before_anchors = heap.anchor_contexts;
    expect_oom(&mut heap, Target::Contexts, |hp| hp.deepen(&base_scope, b));
    assert!(heap.known_contexts.seek(0, b.0).is_err());
    expect_oom(&mut heap, Target::Contexts, |hp| hp.link(anchor, b));
    assert_eq!(heap.contexts.len(), linked_before);
    assert_eq!(heap.anchor_contexts, before_anchors);
    assert!(heap.known_contexts.seek(anchor, b.0).is_err());
    assert!(usize::try_from(heap.link(anchor, b)?).unwrap_or(0) >= linked_before);

    let c = heap.local(3, h)?;
    check_deepen_pair_context_oom(&mut heap, &base_scope, a, c)?;

    let mut spine = super::super::super::EtaSpine::new(&heap, h, a, h);
    let before_eta = (heap.slots.len(), spine.level, spine.locals.len());
    super::super::super::heap_reserve_probe::set_fail_next(Some(Target::EtaLocals));
    assert_eq!(spine.push(&mut heap, h, h), Err(Fail::Nodes.into()));
    assert_eq!(
        (heap.slots.len(), spine.level, spine.locals.len()),
        before_eta
    );
    assert!(spine.push(&mut heap, h, h).is_ok());
    assert_eq!(spine.locals.len(), 1);

    check_eta_spine_slots_oom(&mut heap, h, a, b);
    Ok(())
}

#[test]
fn pair_map_and_out_args_oom_fail_atomically() -> Result<(), Code> {
    use super::super::super::heap_reserve_probe::Target;
    const STEP_ARGS: usize = super::super::super::FLAT_APP_LIMIT.saturating_add(4);

    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let h = heap.make(Cell::Sort(LevelId(0)))?;
    let a = heap.local(1, h)?;
    let b = heap.local(2, h)?;
    let base_scope = Scope::empty();

    expect_oom(&mut heap, Target::KnownRoots, |hp| hp.root(11, 0));
    assert!(heap.known_roots.seek(11, 0).is_err());
    assert!(heap.root(11, 0)? > 0);

    expect_oom(&mut heap, Target::KnownContexts, |hp| hp.link(0, a));
    assert!(heap.known_contexts.seek(0, a.0).is_err());
    let linked = heap.link(0, a)?;
    assert!(linked > 0);

    let anchor = heap.extend_chain(0, &[b])?.ok_or(Fail::Nodes)?;
    let mut frame = base_scope;
    let outer = heap.deepen(&base_scope, a)?;
    assert!(
        heap.contexts
            .get(index(anchor))
            .is_some_and(|ctx| ctx.is_anchor())
    );
    let mandatory_before = heap.mandatory_contexts();
    expect_oom(&mut heap, Target::KnownContexts, |hp| {
        hp.deepen_pair(&outer, &mut frame, b)
    });
    assert_eq!(heap.mandatory_contexts(), mandatory_before);
    assert!(
        heap.contexts
            .get(index(anchor))
            .is_some_and(|ctx| ctx.is_anchor())
    );
    assert!(heap.known_contexts.seek(outer.context, b.0).is_err());

    let args = [a; STEP_ARGS];
    let app = heap.apply(h, &args)?;
    let mut out = Vec::new();
    super::super::super::heap_reserve_probe::set_fail_next(Some(Target::OutArgs));
    assert_eq!(heap.extend_args(app, &mut out), Err(Fail::Nodes.into()));
    assert!(!super::super::super::heap_reserve_probe::take(Target::OutArgs));
    assert_eq!(out.as_slice(), &[]);
    heap.extend_args(app, &mut out)?;
    assert_eq!(out.len(), args.len());

    let mut peeled = Vec::new();
    assert!(peeled.try_reserve_exact(1).is_ok());
    peeled.push(h);
    super::super::super::heap_reserve_probe::set_fail_next(Some(Target::OutArgs));
    assert_eq!(
        heap.peel_app_steps_chunk(app, &mut peeled, |_| Val::NONE),
        Err(Fail::Nodes.into())
    );
    assert!(!super::super::super::heap_reserve_probe::take(Target::OutArgs));
    assert_eq!(peeled.as_slice(), &[h]);
    let (_, _, walked) = heap.peel_app_steps_chunk(app, &mut peeled, |_| Val::NONE)?;
    assert!(walked > 0);
    assert_eq!(peeled.len(), 1_usize.saturating_add(walked));
    Ok(())
}
