use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::library::Library;
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::inner_memo::Far;
use super::{
    BIG_LIMITS, LimitSetter, TOP, Tails, assert_clean, assert_linear_steps, base_tables, push_node,
    snap, term_of,
};
use crate::expr::ExportNode;
use crate::limits::Limits;

fn cliffs(
    tables: &Tables,
    lib: &Library,
    switches: Switches,
    run: impl Fn(&mut Core<'_>) -> Res<()>,
) -> Made<[u64; 3]> {
    let mut out = [0; 3];
    let setters: [LimitSetter; 3] = [
        |l, v| Limits { max_steps: v, ..l },
        |l, v| Limits {
            max_nodes: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        },
        |l, v| Limits {
            max_depth: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        },
    ];
    for ((min, set), reason) in
        out.iter_mut()
            .zip(setters)
            .zip([Fail::Steps, Fail::Nodes, Fail::Depth])
    {
        let check = |v| {
            let mut core = Core::new(tables, lib, set(BIG_LIMITS, v), switches, true, None);
            run(&mut core).map_err(|code| code.fail(core.fault))
        };
        let (mut lo, mut hi) = (0_u64, 1_u64 << 16);
        if check(hi).is_err() {
            return Err(String::from("wide upper bound"));
        }
        while lo < hi {
            let mid = lo.midpoint(hi);
            if check(mid).is_ok() {
                hi = mid;
            } else {
                lo = mid.saturating_add(1);
            }
        }
        assert_eq!(check(lo), Ok(()));
        assert_eq!(check(lo.saturating_sub(1)), Err(reason));
        *min = lo;
    }
    Ok(out)
}

fn recalled_tail_cliffs(lib: &Library) -> Made<()> {
    for (n, main) in [(1_u32, [50, 37, 3]), (8, [79, 111, 3]), (16, [112, 343, 3])] {
        let (mut tables, prop, ty, ty1) = base_tables(BIG_LIMITS)?;
        let mut tail = push_node(&mut tables, ExportNode::BVar(32_u32.saturating_add(n)))?;
        for _ in 0..n {
            tail = push_node(&mut tables, ExportNode::Lam(ty, tail))?;
        }
        let mut applied = tail;
        for _ in 0..n {
            applied = push_node(&mut tables, ExportNode::App(applied, prop))?;
        }
        let body = push_node(&mut tables, ExportNode::Lam(prop, tail))?;
        let mut root = push_node(&mut tables, ExportNode::Let(applied, prop, body))?;
        for _ in 0..33 {
            root = push_node(&mut tables, ExportNode::Let(ty1, ty, root))?;
        }
        let term = term_of(&tables, root)?;
        let run = |core: &mut Core<'_>| core.check(term, &TOP, false).map(|_| ());
        let all = cliffs(&tables, lib, Switches::ALL, run)?;
        let none = cliffs(&tables, lib, Switches::NONE, run)?;
        for ((head, uncached), base) in all.into_iter().zip(none).zip(main) {
            assert!(
                head <= base && head <= uncached,
                "n={n} all={all:?} none={none:?} main={main:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn wide_tail_cliffs() -> Made<()> {
    let lib = Library::new(Vec::new());
    recalled_tail_cliffs(&lib)?;
    for far in [false, true] {
        let dag = Tails::new(16, far)?;
        for body in [false, true] {
            let all = cliffs(&dag.tables, &lib, Switches::ALL, |c| dag.run(c, body))?;
            let none = cliffs(&dag.tables, &lib, Switches::NONE, |c| dag.run(c, body))?;
            assert_eq!(all, [53, if far { 881 } else { 81 }, 2]);
            let baseline = match (far, body) {
                (false, _) => [293, 81, 2],
                (true, false) => [293, 881, 2],
                (true, true) => [293, 936, 2],
            };
            for ((head, uncached), main) in all.into_iter().zip(none).zip(baseline) {
                assert!(
                    head <= uncached && head <= main,
                    "far={far} body={body} all={all:?} none={none:?} main={baseline:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn wide_tail_steps_and_cache_lifecycle_match_uncached_checks() -> Made<()> {
    let lib = Library::new(Vec::new());
    for (far, last) in [(false, 64), (true, 64), (true, 2049)] {
        for body in [false, true] {
            let mut fast = Vec::new();
            let mut slow = Vec::new();
            let sizes = if last == 64 {
                [64, 128, 256]
            } else {
                [16, 32, 64]
            };
            for n in sizes {
                let dag = Tails::build(n, far, false, last)?;
                for switches in [Switches::NONE, Switches::ALL] {
                    let mut core = Core::new(&dag.tables, &lib, BIG_LIMITS, switches, true, None);
                    let run = |core: &mut Core<'_>| {
                        dag.run(core, body)
                            .map_err(|e| format!("{far} {body} {n} {switches:?}: {e:?}"))
                    };
                    run(&mut core)?;
                    let count =
                        |core: &Core<'_>| core.caches.far[0].iter().map(Far::held).sum::<usize>();
                    if switches == Switches::NONE {
                        slow.push(core.steps);
                        assert_eq!(count(&core), 0);
                        assert_eq!(core.caches.fits.held(), 0);
                        assert_eq!(core.caches.bodies.held(), 0);
                    } else {
                        fast.push(core.steps);
                        assert_eq!(count(&core), 1);
                        let steps = core.steps;
                        dag.rollback(&mut core, body)
                            .map_err(|e| format!("{e:?}"))?;
                        core.reset();
                        assert_eq!(count(&core), 0);
                        let before = core.steps;
                        run(&mut core)?;
                        assert_eq!(core.steps.saturating_sub(before), steps);
                    }
                }
            }
            assert_linear_steps(&fast, 5, 2, "wide")?;
            assert!(
                slow.windows(2)
                    .all(|w| matches!(w, [a, b] if *b >= a.saturating_mul(3))),
                "{slow:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn distinct_wrapper_domains_keep_far_pi_and_lambda_checks_linear() -> Made<()> {
    let lib = Library::new(Vec::new());
    let mut steps = Vec::new();
    for n in [64_u32, 128, 256] {
        let dag = Tails::build(n, true, true, 64)?;
        let check = |core: &mut Core<'_>| -> Res<()> {
            let prop = core.eval(dag.prop, &TOP)?;
            let mut scope = TOP;
            for _ in 0..65 {
                scope = core.heap.deepen(&scope, prop)?;
            }
            for &(lam, pi) in &dag.wrappers {
                let before = snap(core);
                let (_, expected) = core.check_sort(pi, &scope, true)?;
                core.check_goal(lam, &scope, expected, false)?;
                core.check(lam, &scope, false)?;
                assert_clean(core, before, "distinct domains");
            }
            Ok(())
        };
        let limits = Limits {
            max_nodes: n.saturating_mul(160),
            ..BIG_LIMITS
        };
        let mut core = Core::new(&dag.tables, &lib, limits, Switches::ALL, true, None);
        check(&mut core).map_err(|e| format!("{n}: {e:?}"))?;
        steps.push(core.steps);
        let mut uncached = Core::new(&dag.tables, &lib, BIG_LIMITS, Switches::NONE, true, None);
        check(&mut uncached).map_err(|e| format!("uncached {n}: {e:?}"))?;
        assert!(core.steps < uncached.steps);
    }
    assert_linear_steps(&steps, 5, 2, "distinct domains")
}
