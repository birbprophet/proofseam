extern crate std;

mod budget_parity_test;
mod layout_and_reuse_test;
mod stack_guards_test;

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};

use super::fail::{Fail, Res};
use super::library::Library;
use super::model::script::{Made, Script, Session, Setup};
use super::state::{Core, Switches};
use super::tables::Tables;
use super::term::TermId;
use super::value::{Cell, Reach, Scope, Val};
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

fn on_2mib_stack(label: &str, work: impl FnOnce() -> Made<()> + Send + 'static) -> Made<()> {
    std::thread::Builder::new()
        .stack_size(STACK_2MIB)
        .spawn(work)
        .map_err(|err| format!("{label}: {err}"))?
        .join()
        .map_err(|_| format!("{label}: overflowed 2 MiB stack"))?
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
                if Reach::position(l1) != Reach::position(l2) {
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
