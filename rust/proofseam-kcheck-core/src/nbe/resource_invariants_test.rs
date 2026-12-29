extern crate std;

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::mem::size_of;

use super::fail::{Code, Fail, Res};
use super::library::Library;
use super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::recall::Recall;
use super::state::{Caches, Core, Switches};
use super::tables::Tables;
use super::term::{Node, TermId};
use super::value::{Cell, Heap, Scope, Val};
use crate::env::{Declaration, InductiveFlags};
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, NameId};
use crate::limits::Limits;
use crate::nat::Nat;

const STACK_2MIB: usize = 2 * 1024 * 1024;
const DEEP_LIMITS: Limits = Limits {
    max_steps: 20_000_000,
    max_depth: 16_384,
    max_nodes: 1 << 21,
};
const ARITHMETIC: &str = include_str!("model/arithmetic.tape");
const FAMILIES: &str = include_str!("model/families.tape");
const BASE_SCRIPT: &str = r"
(axiom A () Type)
(axiom a0 () A)
(axiom b0 () A)
(axiom f () (-> A A))
(def Alias () Type A)
(data Pair () 0 0 0 - Type ((Pair.mk 2 (! (a A) (b A) Pair)))
 ((Pair.rec (u) n 1 1 ((m (-> Pair (S u))) (i (! (a A) (b A) (m (Pair.mk a b)))))
  (! (t Pair) (m t)) ((Pair.mk 2 (\ (a A) (b A) (i a b)))))))
(data Wrap () 1 0 0 - (-> Type Type) ((Wrap.mk 1 (! (X Type) (-> X (Wrap X)))))
 ((Wrap.rec (u) n 1 1 ((X Type) (m (-> (Wrap X) (S u))) (i (! (v X) (m (Wrap.mk X v)))))
  (! (t (Wrap X)) (m t)) ((Wrap.mk 1 (\ (v X) (i v)))))))
(data Triple () 0 0 0 - Type ((Triple.mk 3 (! (a A) (b A) (c A) Triple)))
 ((Triple.rec (u) n 1 1 ((m (-> Triple (S u))) (i (! (a A) (b A) (c A) (m (Triple.mk a b c)))))
  (! (t Triple) (m t)) ((Triple.mk 3 (\ (a A) (b A) (c A) (i a b c)))))))
";
const MIXED_DECLS: &str = r"
(axiom Elem () Type)
(axiom e0 () Elem)
(axiom g () (-> Elem Elem))
(def ElemAlias () Type Elem)
(def id_lam () (-> Elem Elem) (\ (x Elem) x))
(def app_val () Elem (g (id_lam e0)))
(def pi_ty () Type (! (x Elem) (-> Elem Elem)))
(data Wrap () 1 0 0 - (-> Type Type) ((Wrap.mk 1 (! (X Type) (-> X (Wrap X)))))
 ((Wrap.rec (u) n 1 1 ((X Type) (m (-> (Wrap X) (S u))) (i (! (v X) (m (Wrap.mk X v)))))
  (! (t (Wrap X)) (m t)) ((Wrap.mk 1 (\ (v X) (i v)))))))
(data Pair2 () 0 0 0 - Type ((Pair2.mk 2 (! (a Elem) (b Elem) Pair2)))
 ((Pair2.rec (u) n 1 1 ((m (-> Pair2 (S u))) (i (! (a Elem) (b Elem) (m (Pair2.mk a b)))))
  (! (t Pair2) (m t)) ((Pair2.mk 2 (\ (a Elem) (b Elem) (i a b)))))))
(def pair_val () Pair2 (Pair2.mk e0 e0))
(def proj_val () Elem (. Pair2 0 pair_val))
(def eta_ok () (! (w (Wrap Elem)) Type) (\ (w (Wrap Elem)) Elem))
";

fn on_2mib_stack(label: &str, work: impl FnOnce() -> Made<()> + Send + 'static) -> Made<()> {
    std::thread::Builder::new()
        .stack_size(STACK_2MIB)
        .spawn(work)
        .map_err(|err| format!("{label}: {err}"))?
        .join()
        .map_err(|_| format!("{label}: overflowed 2 MiB stack"))?
}

fn min_budget(label: &str, hi: u64, mut accepts: impl FnMut(u64) -> Res<bool>) -> Made<u64> {
    assert!(
        matches!(accepts(0), Ok(false)),
        "{label}: expected rejection at budget 0"
    );
    assert!(
        matches!(accepts(hi), Ok(true)),
        "{label}: expected acceptance at budget {hi}"
    );
    let (mut lo, mut high) = (0_u64, hi);
    while lo < high {
        let mid = lo.midpoint(high);
        match accepts(mid) {
            Ok(true) => high = mid,
            Ok(false) => lo = mid.saturating_add(1),
            Err(code) => return Err(format!("{label}: unexpected error {code:?} at {mid}")),
        }
    }
    assert!(matches!(accepts(lo), Ok(true)), "{label}: cliff {lo}");
    assert!(
        lo > 0 && matches!(accepts(lo.saturating_sub(1)), Ok(false)),
        "{label}: cliff {lo} not tight"
    );
    Ok(lo)
}

fn assert_budget_parity(
    label: &str,
    ceilings: Limits,
    mut run: impl FnMut(Limits, Switches) -> Res<bool>,
) -> Made<()> {
    let mut measure = |switches: Switches| -> Made<[u64; 3]> {
        let cap32 = |n: u64| u32::try_from(n).unwrap_or(u32::MAX);
        let steps = min_budget(
            &format!("{label} steps {switches:?}"),
            ceilings.max_steps,
            |s| match run(
                Limits {
                    max_steps: s,
                    ..ceilings
                },
                switches,
            ) {
                Ok(true) => Ok(true),
                Err(code) if code == Code::STEPS => Ok(false),
                other => other,
            },
        )?;
        let depth = min_budget(
            &format!("{label} depth {switches:?}"),
            u64::from(ceilings.max_depth),
            |d| match run(
                Limits {
                    max_depth: cap32(d),
                    ..ceilings
                },
                switches,
            ) {
                Ok(true) => Ok(true),
                Err(code) if code == Code::DEPTH => Ok(false),
                other => other,
            },
        )?;
        let nodes = min_budget(
            &format!("{label} nodes {switches:?}"),
            u64::from(ceilings.max_nodes),
            |n| match run(
                Limits {
                    max_nodes: cap32(n),
                    ..ceilings
                },
                switches,
            ) {
                Ok(true) => Ok(true),
                Err(code) if code == Fail::Nodes.into() => Ok(false),
                other => other,
            },
        )?;
        Ok([steps, depth, nodes])
    };
    let [a_s, a_d, a_n] = measure(Switches::ALL)?;
    let [n_s, n_d, n_n] = measure(Switches::NONE)?;
    assert!(
        a_s <= n_s && a_d <= n_d && a_n <= n_n,
        "{label}: budget regression ALL [{a_s}, {a_d}, {a_n}] > NONE [{n_s}, {n_d}, {n_n}]"
    );
    Ok(())
}

fn push_node(tables: &mut Tables, node: ExportNode) -> Made<ExportId> {
    tables.push_export(node).ok_or_else(|| String::from("push"))
}

fn term_of(tables: &Tables, id: ExportId) -> Made<TermId> {
    tables
        .resolve_export(id)
        .map(|expr| TermId(expr.0))
        .ok_or_else(|| String::from("resolve"))
}

fn named(core: &Core<'_>, text: &str) -> Res<NameId> {
    core.names.lookup(text).ok_or_else(|| Fail::Invalid.into())
}

fn const_val(core: &mut Core<'_>, text: &str) -> Res<Val> {
    let name = named(core, text)?;
    core.heap.make(Cell::Const { name, levels: 0 })
}

fn bind_locals(core: &mut Core<'_>, count: u32, ty: Val) -> Res<Scope> {
    let mut scope = Scope::empty();
    for level in 0..count {
        let local = core.heap.local(level, ty)?;
        scope = core.heap.bind(&scope, local)?;
    }
    Ok(scope)
}

fn open_script(text: &str, v320: bool, limits: Limits, switches: Switches) -> Made<Session> {
    let mut script = Script::parse(text)?;
    if v320 {
        for decl in script.items.iter_mut().flatten() {
            if let Declaration::Inductive { flags, .. } = decl {
                *flags = InductiveFlags::V320 {
                    is_impredicative: false,
                    is_k: false,
                    has_projections: true,
                    has_eta: true,
                    has_large_elim: true,
                };
            }
        }
    }
    let setup = Setup {
        switches,
        limits,
        v320,
        resets: false,
    };
    let mut session = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(&script).map_err(|e| format!("{e:?}"))?;
    Ok(session)
}

fn with_fresh_res<T>(
    session: &mut Session,
    limits: Limits,
    switches: Switches,
    work: impl FnOnce(&mut Core<'_>) -> Res<T>,
) -> Res<T> {
    let mut out = Err(Fail::Invalid.into());
    if session
        .checker
        .inside(&mut session.own.store, |base| {
            let mut core = Core::new(base.tables, base.library, limits, switches, base.v320, None);
            core.look_back(base.visible);
            out = work(&mut core);
        })
        .is_err()
    {
        return Err(Fail::Invalid.into());
    }
    out
}

fn with_fresh<T>(
    session: &mut Session,
    limits: Limits,
    switches: Switches,
    work: impl FnOnce(&mut Core<'_>) -> Res<T>,
) -> Made<T> {
    with_fresh_res(session, limits, switches, work).map_err(|e| format!("{e:?}"))
}

fn val_tree_eq(left: &Core<'_>, a: Val, right: &Core<'_>, b: Val) -> bool {
    let mut stack = vec![(a, b)];
    let mut seen = BTreeSet::new();
    while let Some((x, y)) = stack.pop() {
        if !seen.insert((x.0, y.0)) {
            continue;
        }
        match (left.heap.cell(x), right.heap.cell(y)) {
            (Cell::Sort(l1), Cell::Sort(l2)) => {
                if left.levels.get(l1) != right.levels.get(l2) {
                    return false;
                }
            }
            (
                Cell::Const {
                    name: n1,
                    levels: ls1,
                },
                Cell::Const {
                    name: n2,
                    levels: ls2,
                },
            ) => {
                if n1 != n2 {
                    return false;
                }
                let a1 = left.heap.terms.levels(ls1);
                let a2 = right.heap.terms.levels(ls2);
                if a1.len() != a2.len()
                    || !a1
                        .iter()
                        .zip(a2)
                        .all(|(&l1, &l2)| left.levels.get(l1) == right.levels.get(l2))
                {
                    return false;
                }
            }
            (Cell::Local { level: l1, ty: t1 }, Cell::Local { level: l2, ty: t2 }) => {
                if l1 != l2 {
                    return false;
                }
                stack.push((t1, t2));
            }
            (
                Cell::Proj {
                    name: n1,
                    idx: i1,
                    value: v1,
                },
                Cell::Proj {
                    name: n2,
                    idx: i2,
                    value: v2,
                },
            ) => {
                if n1 != n2 || i1 != i2 {
                    return false;
                }
                stack.push((v1, v2));
            }
            (Cell::App { .. } | Cell::AppStep { .. }, Cell::App { .. } | Cell::AppStep { .. }) => {
                let (mut xs, mut ys) = (Vec::new(), Vec::new());
                if left.heap.extend_args(x, &mut xs).is_err()
                    || right.heap.extend_args(y, &mut ys).is_err()
                {
                    return false;
                }
                if xs.len() != ys.len() {
                    return false;
                }
                stack.push((left.heap.head(x), right.heap.head(y)));
                for (ax, ay) in xs.into_iter().zip(ys) {
                    stack.push((ax, ay));
                }
            }
            (c1, c2) => {
                if c1 != c2 {
                    return false;
                }
            }
        }
    }
    true
}

fn cache_bytes(core: &Core<'_>) -> usize {
    let c = &core.caches;
    let far_bytes = c
        .far
        .iter()
        .flatten()
        .map(super::check::inner_memo::Far::size)
        .fold(0_usize, usize::saturating_add);
    [
        c.conv.size(),
        c.fits.size(),
        c.bodies.size(),
        c.levels.size(),
        c.lists.size(),
        c.rooted.size(),
        c.stuck.size(),
        far_bytes,
        c.recall.tables_size(),
        c.infer_pi.size(),
        c.proj.size(),
        c.telescopes.size(),
    ]
    .into_iter()
    .fold(0_usize, usize::saturating_add)
}

fn setup_eval_tables(limits: Limits) -> Made<(Tables, Library, NameId, NameId, ExportId)> {
    let mut tables = Tables::new(limits, limits.max_nodes);
    let comb = tables.intern_name("comb").ok_or("comb")?;
    let pair = tables.intern_name("Pair").ok_or("Pair")?;
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    Ok((tables, Library::new(Vec::new()), comb, pair, prop))
}

#[test]
fn stack_guard_eval_deep_right_nested_app() -> Made<()> {
    on_2mib_stack("stack_guard_eval", || {
        const DEPTH: usize = 6_000;
        let (mut tables, library, comb, _, prop) = setup_eval_tables(DEEP_LIMITS)?;
        let empty = tables.intern_levels(&[]).ok_or("empty")?;
        let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
        let mut cur = push_node(&mut tables, ExportNode::BVar(0))?;
        for _ in 0..DEPTH {
            cur = push_node(&mut tables, ExportNode::App(f, cur))?;
        }
        let target = term_of(&tables, cur)?;
        let prop_term = term_of(&tables, prop)?;
        let run = |switches: Switches| -> Made<(Core<'_>, Val)> {
            let mut core = Core::new(&tables, &library, DEEP_LIMITS, switches, true, None);
            let ty = core
                .eval(prop_term, &Scope::empty())
                .map_err(|e| format!("{e:?}"))?;
            let scope = bind_locals(&mut core, 1, ty).map_err(|e| format!("{e:?}"))?;
            let val = core.eval(target, &scope).map_err(|e| format!("{e:?}"))?;
            Ok((core, val))
        };
        let (core_all, val_all) = run(Switches::ALL)?;
        let (core_none, val_none) = run(Switches::NONE)?;
        assert!(val_tree_eq(&core_all, val_all, &core_none, val_none));
        let mut cur_val = val_all;
        let mut walked = 0_usize;
        while let Cell::App { .. } | Cell::AppStep { .. } = core_all.heap.cell(cur_val) {
            cur_val = core_all.heap.app_arg(cur_val, 0).ok_or("missing app arg")?;
            walked = walked.saturating_add(1);
        }
        assert_eq!(walked, DEPTH);
        Ok(())
    })
}

#[test]
fn stack_guard_check_deep_lam_pi_app_tower() -> Made<()> {
    on_2mib_stack("stack_guard_check", || {
        const DEPTH: usize = 1_200;
        let mut session = open_script(BASE_SCRIPT, true, DEEP_LIMITS, Switches::ALL)?;
        let mut results = Vec::new();
        for switches in [Switches::ALL, Switches::NONE] {
            let ok = with_fresh(&mut session, DEEP_LIMITS, switches, |c| {
                let a_name = named(c, "A")?;
                let a_term = c.con(a_name, &[])?;
                let f_term = c.con(named(c, "f")?, &[])?;
                let x_term = c.con(named(c, "a0")?, &[])?;
                let mut body = x_term;
                for _ in 0..DEPTH {
                    body = c.make(Node::App(f_term, body))?;
                }
                let mut lam = body;
                let mut pi = a_term;
                for _ in 0..DEPTH {
                    lam = c.make(Node::Lam(a_term, lam))?;
                    pi = c.make(Node::Pi(a_term, pi))?;
                }
                let pi_val = c.open_term(pi)?;
                let _ = c.check_goal(lam, &Scope::empty(), pi_val, false)?;
                let checked = c.check(lam, &Scope::empty(), false)?;
                c.conv(checked.ty, pi_val)
            })?;
            results.push(ok);
        }
        assert_eq!(results, vec![true, true]);
        Ok(())
    })
}

#[test]
fn stack_guard_infer_deep_app_pi_proj_chain() -> Made<()> {
    on_2mib_stack("stack_guard_infer", || {
        const DEPTH: usize = 1_200;
        let mut session = open_script(BASE_SCRIPT, true, DEEP_LIMITS, Switches::ALL)?;
        let mut results = Vec::new();
        for switches in [Switches::ALL, Switches::NONE] {
            let ok = with_fresh(&mut session, DEEP_LIMITS, switches, |c| {
                let a_val = const_val(c, "A")?;
                let f_val = const_val(c, "f")?;
                let x_val = const_val(c, "a0")?;
                let pair_name = named(c, "Pair")?;
                let mk_val = const_val(c, "Pair.mk")?;
                let mut app = x_val;
                for _ in 0..DEPTH {
                    app = c.heap.app(f_val, app)?;
                }
                let ty_app = c.infer(app)?;
                let mut proj_chain = x_val;
                for _ in 0..DEPTH {
                    let wrapped = c.heap.apply(mk_val, &[x_val, proj_chain])?;
                    proj_chain = c.projection(pair_name, 0, wrapped)?;
                }
                let ty_proj = c.infer(proj_chain)?;
                let a_term = c.quote(a_val)?;
                let mut pi_term = a_term;
                for _ in 0..DEPTH {
                    pi_term = c.make(Node::Pi(a_term, pi_term))?;
                }
                let pi_val = c.open_term(pi_term)?;
                let ty_pi = c.infer_pi(pi_val)?;
                let sort_one = c.levels.succ(c.levels.zero()).ok_or(Fail::Invalid)?;
                let expected_sort = c.sort(sort_one)?;
                Ok(c.conv(ty_app, a_val)? && c.conv(ty_proj, a_val)? && ty_pi == expected_sort)
            })?;
            results.push(ok);
        }
        assert_eq!(results, vec![true, true]);
        Ok(())
    })
}

#[test]
fn stack_guard_quote_deep_lam_pi_chain() -> Made<()> {
    on_2mib_stack("stack_guard_quote", || {
        const DEPTH: usize = 2_000;
        let mut session = open_script(BASE_SCRIPT, true, DEEP_LIMITS, Switches::ALL)?;
        let mut quoted_depths = Vec::new();
        for switches in [Switches::ALL, Switches::NONE] {
            let counts = with_fresh(&mut session, DEEP_LIMITS, switches, |c| {
                let a_term = c.con(named(c, "A")?, &[])?;
                let mut lam_term = c.make(Node::BVar(0))?;
                let mut pi_term = a_term;
                for _ in 0..DEPTH {
                    lam_term = c.make(Node::Lam(a_term, lam_term))?;
                    pi_term = c.make(Node::Pi(a_term, pi_term))?;
                }
                let lam_val = c.open_term(lam_term)?;
                let pi_val = c.open_term(pi_term)?;
                let q_lam = c.quote(lam_val)?;
                let q_pi = c.quote(pi_val)?;
                let (mut l_count, mut l_cur) = (0_usize, q_lam);
                while let Node::Lam(_, body) = c.node(l_cur) {
                    l_count = l_count.saturating_add(1);
                    l_cur = body;
                }
                let (mut p_count, mut p_cur) = (0_usize, q_pi);
                while let Node::Pi(_, body) = c.node(p_cur) {
                    p_count = p_count.saturating_add(1);
                    p_cur = body;
                }
                let bv0 = c.make(Node::BVar(0))?;
                Ok((l_count, l_cur == bv0, p_count))
            })?;
            quoted_depths.push(counts);
        }
        assert_eq!(
            quoted_depths,
            vec![(DEPTH, true, DEPTH), (DEPTH, true, DEPTH)]
        );
        Ok(())
    })
}

#[test]
fn stack_guard_conv_deep_pi_app_chain() -> Made<()> {
    on_2mib_stack("stack_guard_conv", || {
        const DEPTH: usize = 2_000;
        let mut session = open_script(BASE_SCRIPT, true, DEEP_LIMITS, Switches::ALL)?;
        let mut results = Vec::new();
        for switches in [Switches::ALL, Switches::NONE] {
            let outcome = with_fresh(&mut session, DEEP_LIMITS, switches, |c| {
                let a = c.con(named(c, "A")?, &[])?;
                let alias = c.con(named(c, "Alias")?, &[])?;
                let f = c.con(named(c, "f")?, &[])?;
                let mut tail_ok = c.con(named(c, "a0")?, &[])?;
                let mut tail_bad = c.con(named(c, "b0")?, &[])?;
                for _ in 0..DEPTH {
                    tail_ok = c.make(Node::App(f, tail_ok))?;
                    tail_bad = c.make(Node::App(f, tail_bad))?;
                }
                let (mut left, mut right, mut bad) = (tail_ok, tail_ok, tail_bad);
                for _ in 0..DEPTH {
                    left = c.make(Node::Pi(a, left))?;
                    right = c.make(Node::Pi(alias, right))?;
                    bad = c.make(Node::Pi(alias, bad))?;
                }
                let (lv, rv, bv) = (c.open_term(left)?, c.open_term(right)?, c.open_term(bad)?);
                Ok((c.conv(lv, rv)?, c.conv(lv, bv)?))
            })?;
            results.push(outcome);
        }
        assert_eq!(results, vec![(true, false), (true, false)]);
        Ok(())
    })
}

#[test]
fn budget_parity_wide_far_app_8_and_9_nodes() -> Made<()> {
    let (mut tables, library, comb, pair, prop) = setup_eval_tables(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v31 = push_node(&mut tables, ExportNode::BVar(31))?;
    let a1 = push_node(&mut tables, ExportNode::App(v31, v0))?;
    let a2 = push_node(&mut tables, ExportNode::App(a1, v0))?;
    let a3 = push_node(&mut tables, ExportNode::App(a2, v0))?;
    let mut proj_cur = a3;
    for _ in 0..6 {
        proj_cur = push_node(&mut tables, ExportNode::Proj(pair, 0, proj_cur))?;
    }
    let outer9 = push_node(&mut tables, ExportNode::App(proj_cur, v0))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer9))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer9))?;
    let proj1 = push_node(&mut tables, ExportNode::Proj(pair, 0, a2))?;
    let outer8 = push_node(&mut tables, ExportNode::App(proj1, v0))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer8))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer8))?;
    let prop_term = term_of(&tables, prop)?;
    for (label, id, want_size) in [
        ("wide_far_8", outer8, 8_u32),
        ("wide_far_9", outer9, 15_u32),
    ] {
        let target = term_of(&tables, id)?;
        assert_budget_parity(label, LIMITS, |limits, switches| {
            let mut core = Core::new(&tables, &library, limits, switches, true, None);
            let ty = core.eval(prop_term, &Scope::empty())?;
            let scope = bind_locals(&mut core, 32, ty)?;
            let _ = core.eval(target, &scope)?;
            Ok(true)
        })?;
        let mut core_all = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
        let mut core_none = Core::new(&tables, &library, LIMITS, Switches::NONE, true, None);
        assert_eq!(core_all.heap.terms.get(target).size(), want_size);
        let ty_all = core_all
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let ty_none = core_none
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let scope_all = bind_locals(&mut core_all, 32, ty_all).map_err(|e| format!("{e:?}"))?;
        let scope_none = bind_locals(&mut core_none, 32, ty_none).map_err(|e| format!("{e:?}"))?;
        let val_all = core_all
            .eval(target, &scope_all)
            .map_err(|e| format!("{e:?}"))?;
        let val_none = core_none
            .eval(target, &scope_none)
            .map_err(|e| format!("{e:?}"))?;
        assert!(val_tree_eq(&core_all, val_all, &core_none, val_none));
        assert_eq!(
            core_all.eval(target, &Scope::empty()),
            Err(Fail::Loose.into())
        );
        assert_eq!(
            core_none.eval(target, &Scope::empty()),
            Err(Fail::Loose.into())
        );
    }
    Ok(())
}

#[test]
fn budget_parity_deep_proj_spine_near_and_far() -> Made<()> {
    for (label, var, locals) in [
        ("proj_near_0", 0_u32, 1_u32),
        ("proj_far_31", 31_u32, 32_u32),
    ] {
        let (mut tables, library, comb, pair, prop) = setup_eval_tables(LIMITS)?;
        let empty = tables.intern_levels(&[]).ok_or("empty")?;
        let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
        let mut cur = push_node(&mut tables, ExportNode::BVar(var))?;
        for _ in 0..8 {
            cur = push_node(&mut tables, ExportNode::Proj(pair, 0, cur))?;
        }
        let shared = push_node(&mut tables, ExportNode::App(f, cur))?;
        let root = push_node(&mut tables, ExportNode::App(shared, cur))?;
        let target = term_of(&tables, root)?;
        let prop_term = term_of(&tables, prop)?;
        assert_budget_parity(label, LIMITS, |limits, switches| {
            let mut core = Core::new(&tables, &library, limits, switches, true, None);
            let ty = core.eval(prop_term, &Scope::empty())?;
            let scope = bind_locals(&mut core, locals, ty)?;
            let _ = core.eval(target, &scope)?;
            Ok(true)
        })?;
        let mut core_all = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
        let mut core_none = Core::new(&tables, &library, LIMITS, Switches::NONE, true, None);
        let ty_all = core_all
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let ty_none = core_none
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let scope_all = bind_locals(&mut core_all, locals, ty_all).map_err(|e| format!("{e:?}"))?;
        let scope_none =
            bind_locals(&mut core_none, locals, ty_none).map_err(|e| format!("{e:?}"))?;
        let va = core_all
            .eval(target, &scope_all)
            .map_err(|e| format!("{e:?}"))?;
        let vn = core_none
            .eval(target, &scope_none)
            .map_err(|e| format!("{e:?}"))?;
        assert!(val_tree_eq(&core_all, va, &core_none, vn));
        assert_eq!(
            core_all.eval(target, &Scope::empty()),
            Err(Fail::Loose.into())
        );
        assert_eq!(
            core_none.eval(target, &Scope::empty()),
            Err(Fail::Loose.into())
        );
    }
    Ok(())
}

fn build_nat_dag(session: &mut Session) -> Made<(TermId, TermId, TermId)> {
    let add_name = session.own.store.names.lookup("Nat.add").ok_or("Nat.add")?;
    let empty = session.own.store.intern_levels(&[]).ok_or("empty")?;
    let add_fn = push_node(&mut session.own.store, ExportNode::Const(add_name, empty))?;
    let base_val = Nat::ONE.shl(4096).add(&Nat::ONE);
    let base_lit = session
        .own
        .store
        .intern_nat(base_val.clone())
        .ok_or("lit")?;
    let mut cur_id = push_node(&mut session.own.store, ExportNode::Lit(base_lit))?;
    let mut cur_val = base_val;
    for step in 1_u64..=3 {
        let off_lit = session
            .own
            .store
            .intern_nat(Nat::from_u64(step))
            .ok_or("off")?;
        let off_id = push_node(&mut session.own.store, ExportNode::Lit(off_lit))?;
        let t1 = push_node(&mut session.own.store, ExportNode::App(add_fn, cur_id))?;
        let sum = push_node(&mut session.own.store, ExportNode::App(t1, off_id))?;
        let t2 = push_node(&mut session.own.store, ExportNode::App(add_fn, sum))?;
        cur_id = push_node(&mut session.own.store, ExportNode::App(t2, sum))?;
        let next = cur_val.add(&Nat::from_u64(step));
        cur_val = next.add(&next);
    }
    let ok_lit = session
        .own
        .store
        .intern_nat(cur_val.clone())
        .ok_or("ok_lit")?;
    let bad_lit = session
        .own
        .store
        .intern_nat(cur_val.add(&Nat::ONE))
        .ok_or("bad_lit")?;
    let ok_id = push_node(&mut session.own.store, ExportNode::Lit(ok_lit))?;
    let bad_id = push_node(&mut session.own.store, ExportNode::Lit(bad_lit))?;
    Ok((
        term_of(&session.own.store, cur_id)?,
        term_of(&session.own.store, ok_id)?,
        term_of(&session.own.store, bad_id)?,
    ))
}

#[test]
fn budget_parity_shared_nat_arithmetic_dag() -> Made<()> {
    let mut session = open_script(
        &[FAMILIES, ARITHMETIC].concat(),
        false,
        LIMITS,
        Switches::ALL,
    )?;
    let (dag_term, ok_term, bad_term) = build_nat_dag(&mut session)?;
    assert_budget_parity("shared_nat_dag", LIMITS, |limits, switches| {
        with_fresh_res(&mut session, limits, switches, |c| {
            let lhs = c.eval(dag_term, &Scope::empty())?;
            let rhs = c.eval(ok_term, &Scope::empty())?;
            c.conv(lhs, rhs)
        })
    })?;
    for switches in [Switches::ALL, Switches::NONE] {
        let ok = with_fresh(&mut session, LIMITS, switches, |c| {
            let lhs = c.eval(dag_term, &Scope::empty())?;
            let rhs = c.eval(bad_term, &Scope::empty())?;
            c.conv(lhs, rhs)
        })?;
        assert!(!ok);
    }
    Ok(())
}

fn check_eta_conv(c: &mut Core<'_>, triple: bool, bad: bool) -> Res<bool> {
    if triple {
        let name = named(c, "Triple")?;
        let ty = const_val(c, "Triple")?;
        let local = c.heap.local(0, ty)?;
        let mut ctor = const_val(c, "Triple.mk")?;
        for idx in 0_u32..3 {
            let arg = if bad && idx == 1 {
                const_val(c, "b0")?
            } else {
                c.projection(name, idx, local)?
            };
            ctor = c.heap.app(ctor, arg)?;
        }
        return c.conv(ctor, local);
    }
    let wrap = const_val(c, "Wrap")?;
    let mk = const_val(c, "Wrap.mk")?;
    let name = named(c, "Wrap")?;
    let mut ty = const_val(c, "A")?;
    let mut tys = Vec::new();
    for _ in 0..8 {
        tys.push(ty);
        ty = c.heap.apply(wrap, &[ty])?;
    }
    let local = c.heap.local(0, ty)?;
    let mut cur = local;
    for _ in 0..8 {
        cur = c.projection(name, 0, cur)?;
    }
    let mut ctor = if bad { const_val(c, "b0")? } else { cur };
    for level in tys {
        ctor = c.heap.apply(mk, &[ctor, level])?;
    }
    c.conv(ctor, local)
}

#[test]
fn budget_parity_struct_eta_triple_and_tower() -> Made<()> {
    let mut session = open_script(BASE_SCRIPT, true, LIMITS, Switches::ALL)?;
    for (label, triple) in [("eta_triple", true), ("eta_tower_8", false)] {
        assert_budget_parity(label, LIMITS, |limits, switches| {
            with_fresh_res(&mut session, limits, switches, |c| {
                check_eta_conv(c, triple, false)
            })
        })?;
        for switches in [Switches::ALL, Switches::NONE] {
            let rejected = with_fresh(&mut session, LIMITS, switches, |c| {
                check_eta_conv(c, triple, true)
            })?;
            assert!(!rejected, "{label} {switches:?}");
        }
    }
    Ok(())
}

#[test]
fn budget_parity_shared_binder_chain() -> Made<()> {
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty = push_node(&mut tables, ExportNode::Sort(one))?;
    let capture = push_node(&mut tables, ExportNode::BVar(45))?;
    let mut inner_lam = prop;
    let mut inner_pi = ty;
    let mut inner_bad = prop;
    for i in 0..10 {
        let dom = if i == 0 { capture } else { prop };
        inner_lam = push_node(&mut tables, ExportNode::Lam(dom, inner_lam))?;
        inner_pi = push_node(&mut tables, ExportNode::Forall(dom, inner_pi))?;
        inner_bad = push_node(&mut tables, ExportNode::Forall(dom, inner_bad))?;
    }
    let warm_lam = push_node(&mut tables, ExportNode::Lam(ty, inner_lam))?;
    let warm_pi = push_node(&mut tables, ExportNode::Forall(ty, inner_pi))?;
    let next_lam = push_node(&mut tables, ExportNode::Lam(prop, inner_lam))?;
    let next_pi = push_node(&mut tables, ExportNode::Forall(prop, inner_pi))?;
    let next_bad = push_node(&mut tables, ExportNode::Forall(prop, inner_bad))?;
    let ids = (
        term_of(&tables, warm_lam)?,
        term_of(&tables, warm_pi)?,
        term_of(&tables, next_lam)?,
        term_of(&tables, next_pi)?,
        term_of(&tables, next_bad)?,
        term_of(&tables, prop)?,
    );
    let library = Library::new(Vec::new());
    let run_check = |limits: Limits, switches: Switches, bad: bool| -> Res<bool> {
        let mut core = Core::new(&tables, &library, limits, switches, true, None);
        let sort_val = core.eval(ids.5, &Scope::empty())?;
        let scope = bind_locals(&mut core, 46, sort_val)?;
        let warm_goal = core.eval(ids.1, &scope)?;
        let _ = core.check_goal(ids.0, &scope, warm_goal, false)?;
        let goal_term = if bad { ids.4 } else { ids.3 };
        let goal = core.eval(goal_term, &scope)?;
        match core.check_goal(ids.2, &scope, goal, false) {
            Ok(_) => Ok(true),
            Err(err) if matches!(err.fail(0), Fail::Mismatch(_)) => Ok(false),
            Err(err) => Err(err),
        }
    };
    assert_budget_parity("shared_binder_chain", LIMITS, |limits, switches| {
        run_check(limits, switches, false)
    })?;
    for switches in [Switches::ALL, Switches::NONE] {
        assert_eq!(run_check(LIMITS, switches, true), Ok(false));
    }
    Ok(())
}

#[test]
fn layout_constants_match_expected() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(size_of::<Core<'_>>(), 5560);
        assert_eq!(size_of::<Heap<'_>>(), 1456);
        assert!(size_of::<Recall>() <= 952);
        assert!(size_of::<Caches>() <= 4096);
    }
    #[cfg(target_pointer_width = "32")]
    {
        assert!(size_of::<Core<'_>>() <= 2960);
        assert!(size_of::<Heap<'_>>() <= 768);
    }
}

fn run_mixed_batch(c: &mut Core<'_>) -> Res<()> {
    let elem_term = c.con(named(c, "Elem")?, &[])?;
    let alias_term = c.con(named(c, "ElemAlias")?, &[])?;
    let alias = c.open_term(alias_term)?;
    let elem_val = c.open_term(elem_term)?;
    let g_term = c.con(named(c, "g")?, &[])?;
    let e0_term = c.con(named(c, "e0")?, &[])?;
    let bv0 = c.make(Node::BVar(0))?;
    let lam_body = c.make(Node::App(g_term, bv0))?;
    let lam = c.make(Node::Lam(elem_term, lam_body))?;
    let pi = c.make(Node::Pi(elem_term, elem_term))?;
    let pi_val = c.open_term(pi)?;
    let _ = c.check_goal(lam, &Scope::empty(), pi_val, false)?;
    let app = c.make(Node::App(lam, e0_term))?;
    let v_app = c.eval(app, &Scope::empty())?;
    let pair_name = named(c, "Pair2")?;
    let mk = const_val(c, "Pair2.mk")?;
    let e0_val = const_val(c, "e0")?;
    let pair = c.heap.apply(mk, &[e0_val, v_app])?;
    let proj = c.projection(pair_name, 0, pair)?;
    assert!(c.conv(proj, v_app)?);
    assert!(c.conv(elem_val, alias)?);
    let wrap = const_val(c, "Wrap")?;
    let wrap_mk = const_val(c, "Wrap.mk")?;
    let wrap_name = named(c, "Wrap")?;
    let wrapped_ty = c.heap.apply(wrap, &[elem_val])?;
    let local = c.heap.local(0, wrapped_ty)?;
    let field = c.projection(wrap_name, 0, local)?;
    let ctor = c.heap.apply(wrap_mk, &[field, elem_val])?;
    assert!(c.conv(ctor, local)?);
    Ok(())
}

fn check_reused_batches(
    session: &mut Session,
    run_batch: impl Fn(&mut Core<'_>) -> Res<()>,
) -> Made<()> {
    let mut none_retire = false;
    let mut all_bytes = Vec::new();
    let mut all_retire = false;
    session
        .checker
        .inside(&mut session.own.store, |base| {
            let mut none = Core::new(
                base.tables,
                base.library,
                LIMITS,
                Switches::NONE,
                base.v320,
                None,
            );
            none.look_back(base.visible);
            assert_eq!(cache_bytes(&none), 0);
            for _ in 0..6 {
                assert_eq!(run_batch(&mut none), Ok(()));
                assert_eq!(cache_bytes(&none), 0);
                assert_eq!(none.caches.recall.tables_size(), 0);
                assert!(none.caches.held().into_iter().all(|n| n == 0));
                none.reset();
                assert_eq!(cache_bytes(&none), 0);
            }
            none_retire = none.retire().is_some();

            let mut all = Core::new(
                base.tables,
                base.library,
                LIMITS,
                Switches::ALL,
                base.v320,
                None,
            );
            all.look_back(base.visible);
            for _ in 0..6 {
                assert_eq!(run_batch(&mut all), Ok(()));
                all_bytes.push(cache_bytes(&all));
                all.reset();
                assert!(all.caches.held().into_iter().all(|n| n == 0));
            }
            all_retire = all.retire().is_some();
        })
        .map_err(|e| format!("{e:?}"))?;
    assert!(none_retire);
    assert!(all_retire);
    let second = all_bytes.get(1).copied().unwrap_or(0);
    let last = all_bytes.last().copied().unwrap_or(usize::MAX);
    assert!(
        last <= second,
        "retained cache grew across batches: {all_bytes:?}"
    );
    Ok(())
}

#[test]
fn reused_core_none_allocates_zero_and_all_stays_bounded() -> Made<()> {
    let mut mixed = open_script(MIXED_DECLS, true, LIMITS, Switches::ALL)?;
    check_reused_batches(&mut mixed, run_mixed_batch)?;
    let mut nat_session = open_script(
        &[FAMILIES, ARITHMETIC].concat(),
        false,
        LIMITS,
        Switches::ALL,
    )?;
    let (nat_dag, nat_ok, _) = build_nat_dag(&mut nat_session)?;
    check_reused_batches(&mut nat_session, |c| {
        let lhs = c.eval(nat_dag, &Scope::empty())?;
        let rhs = c.eval(nat_ok, &Scope::empty())?;
        assert!(c.conv(lhs, rhs)?);
        Ok(())
    })
}
