use alloc::format;
use alloc::vec::Vec;
use core::mem::size_of;

use super::super::fail::Res;
use super::super::model::script::{LIMITS, Made, Session};
use super::super::recall::Recall;
use super::super::state::{Caches, Core, Switches};
use super::super::term::Node;
use super::super::value::{Heap, Scope};
use super::{ARITHMETIC, FAMILIES, build_nat_dag, cache_bytes, const_val, named, open_script};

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

#[test]
fn layout_constants_match_expected() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(size_of::<Core<'_>>(), 5464);
        assert_eq!(size_of::<Heap<'_>>(), 1456);
        assert!(size_of::<Recall>() <= 856);
        assert!(size_of::<Caches>() <= 4096);
    }
    #[cfg(target_pointer_width = "32")]
    {
        assert!(size_of::<Core<'_>>() <= 2912);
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
