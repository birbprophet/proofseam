use alloc::format;

use super::super::super::super::fail::Fail;
use super::super::super::super::model::script::{LIMITS, Made, Script};
use super::super::super::super::state::Core;
use super::super::super::super::term::{Node, TermId};
use super::super::super::super::value::Val;
use super::super::{Callee, DIRECT, resolve_const_tel};
use super::{HEADS, Seen, Walk, bodies, direct, general, inside, opened, root_scope, spines};

#[derive(Clone, Copy, Debug)]
struct Bounds {
    steps: u64,
    depth: u32,
    nodes: u32,
}

const OPEN: Bounds = Bounds {
    steps: LIMITS.max_steps,
    depth: LIMITS.max_depth,
    nodes: LIMITS.max_nodes,
};

fn observe(core: &mut Core<'_>, term: TermId, want: bool, at: Bounds, run: Walk) -> Option<Seen> {
    core.reset();
    core.heap.set_max_nodes_for_test(OPEN.nodes);
    (core.steps, core.ceiling, core.fault) = (0, OPEN.steps, 0);
    (core.limits.max_steps, core.limits.max_depth) = (OPEN.steps, OPEN.depth);
    let (body, scope) = opened(core, term).ok()?;
    let Node::App(f, x, _) = core.node(body) else {
        return None;
    };
    let vars = core.heap.vars_len();
    core.heap.set_max_nodes_for_test(at.nodes);
    (core.steps, core.ceiling) = (0, at.steps);
    (core.limits.max_steps, core.limits.max_depth) = (at.steps, at.depth);
    let found = core.nested(|core, _| run(core, f, x, &scope, want));
    let left = [
        core.heap.vars_len().wrapping_sub(vars),
        core.args.len(),
        core.spine.len(),
        core.heap.size(),
    ];
    let found = found
        .map(|found| (found.ty, found.value))
        .map_err(|code| code.fail(core.fault));
    Some((found, core.steps, core.depth, left))
}

fn width(core: &Core<'_>, mut term: TermId) -> (usize, Node) {
    let mut width = 0_usize;
    loop {
        match core.node(term) {
            Node::Lam(_, body, _) => term = body,
            Node::App(f, _, _) => (term, width) = (f, width.saturating_add(1)),
            node => return (width, node),
        }
    }
}

#[test]
fn direct_application_requires_storage_for_every_claimed_argument() -> Made<()> {
    let text = format!("{HEADS}(def full () A (w18{}))", " a0".repeat(18));
    inside(&Script::parse(&text)?, |core| {
        let mut head = *bodies(core).last().ok_or("missing application")?;
        let Node::App(_, arg, _) = core.node(head) else {
            return Err("missing argument".into());
        };
        let mut width = 0_usize;
        while let Node::App(f, x, _) = core.node(head) {
            assert_eq!(core.node(x), core.node(arg));
            head = f;
            width = width.saturating_add(1);
        }
        let Node::Const { name, levels } = core.node(head) else {
            return Err("missing constant".into());
        };
        assert!(width > DIRECT);
        let spine = [arg; DIRECT];
        for count in 1..=width {
            core.reset();
            let scope = root_scope(core, false).map_err(|e| format!("{e:?}"))?;
            let (span, arity) = resolve_const_tel(core, name, width).ok_or("missing telescope")?;
            let callee = Callee {
                head,
                name,
                levels,
                span,
                arity,
            };
            let result = core
                .check_direct(&callee, &spine, count, &scope, false)
                .map(|_| ())
                .map_err(|code| code.fail(core.fault));
            let expected = spine.get(..count).map(|_| ()).ok_or(Fail::Invalid);
            assert_eq!(result, expected, "claimed {count} arguments");
        }
        Ok(())
    })
}

#[test]
fn direct_applications_agree_with_the_general_path() -> Made<()> {
    let (mut wide, mut narrow, mut refused, mut accepted) = (0, 0, 0, 0);
    for seed in 1..=60 {
        inside(&spines(seed, 60)?, |core| {
            for term in bodies(core) {
                for want in [false, true] {
                    let Some(warm) = observe(core, term, want, OPEN, general) else {
                        continue;
                    };
                    let fast = observe(core, term, want, OPEN, direct);
                    let slow = observe(core, term, want, OPEN, general);
                    assert_eq!(fast, slow, "seed {seed} {term:?} {want}");
                    assert_eq!(
                        warm.0.is_ok(),
                        warm.0.is_ok_and(|found| found.0 != Val::NONE)
                    );
                    let (args, head) = width(core, term);
                    if matches!(head, Node::Const { .. }) {
                        wide += usize::from(args > DIRECT);
                        narrow += usize::from(args <= DIRECT);
                    }
                    refused += usize::from(warm.0.is_err());
                    accepted += usize::from(warm.0.is_ok());
                }
            }
            Ok(())
        })?;
    }
    let seen = (wide, narrow, refused, accepted);
    assert!(
        wide > 150 && narrow > 1500 && refused > 300 && accepted > 1500,
        "{seen:?}"
    );
    Ok(())
}

#[test]
fn direct_applications_meet_every_limit_where_the_general_path_does() -> Made<()> {
    let mut refused = [0_usize; 3];
    for seed in 70..=77 {
        inside(&spines(seed, 14)?, |core| {
            for term in bodies(core) {
                let Some(full) = observe(core, term, true, OPEN, general) else {
                    continue;
                };
                let steps = (0..=full.1.min(90)).map(|steps| (0, Bounds { steps, ..OPEN }));
                let depth = (0..=14).map(|depth| (1, Bounds { depth, ..OPEN }));
                let nodes = (0..=70).map(|nodes| {
                    (
                        2,
                        Bounds {
                            nodes: nodes * 2,
                            ..OPEN
                        },
                    )
                });
                for (kind, at) in steps.chain(depth).chain(nodes) {
                    let fast = observe(core, term, true, at, direct);
                    let slow = observe(core, term, true, at, general);
                    assert_eq!(fast, slow, "seed {seed} {term:?} {at:?}");
                    let failed = fast.is_some_and(|seen| seen.0.is_err());
                    if let Some(count) = refused.get_mut(kind) {
                        *count += usize::from(failed && full.0.is_ok());
                    }
                }
            }
            Ok(())
        })?;
    }
    assert!(refused.iter().all(|&count| count > 100), "{refused:?}");
    Ok(())
}
