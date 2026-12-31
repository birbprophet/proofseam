use alloc::format;
use alloc::vec;
use alloc::vec::Vec;

use super::{Code, Draft, Kind, Library, Made, Meter, Node, Own, Proof, TermId, index};
use crate::check::KernelError;
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, NameId};
use crate::nbe::model::script::{LIMITS, Made as Result, Random, Script, Session, Setup, Shape};
use crate::nbe::{Switches, Tables};

impl Draft<'_> {
    fn reference_proofs(&mut self, ty: TermId) -> (u64, Proof) {
        let mut binders = Vec::new();
        let (mut skip, mut bit) = (0_u64, 1_u64);
        let mut term = ty;
        while let Node::Pi(domain, body) = self.node(term) {
            if bit != 0 && self.reference_inhabits_prop(domain, &mut binders) == Proof::Always {
                skip |= bit;
            }
            bit = bit.wrapping_shl(1);
            binders.push(domain);
            term = body;
        }
        let proof = self.reference_inhabits_prop(term, &mut binders);
        (skip, proof)
    }

    fn reference_inhabits_prop(&mut self, ty: TermId, binders: &mut Vec<TermId>) -> Proof {
        let depth = binders.len();
        let mut term = ty;
        while let Node::Pi(domain, body) = self.node(term) {
            binders.push(domain);
            term = body;
        }
        let found = self.reference_tail_in_prop(term, binders);
        binders.truncate(depth);
        found
    }

    fn reference_tail_in_prop(&mut self, term: TermId, binders: &[TermId]) -> Proof {
        let (mut head, mut count) = (term, 0_usize);
        while let Node::App(f, _) = self.node(head) {
            count = count.saturating_add(1);
            head = f;
        }
        match self.node(head) {
            Node::Sort(_) if count == 0 => Proof::Never,
            Node::Const { name, levels } => {
                let Some(&constant) = self.constant(name) else {
                    return Proof::Maybe;
                };
                let Some(level) = self.sort_after(constant.ty, count) else {
                    return Proof::Maybe;
                };
                let library = self.library;
                let names = library.params(constant.params).unwrap_or_default();
                self.level_proof(level, Some((names, levels)), &mut 0)
            }
            Node::BVar(idx) => {
                let place = binders.len().checked_sub(index(idx).saturating_add(1));
                let Some(level) = place
                    .and_then(|at| binders.get(at))
                    .and_then(|&ty| self.sort_after(ty, count))
                else {
                    return Proof::Maybe;
                };
                self.level_proof(level, None, &mut 0)
            }
            _ => Proof::Maybe,
        }
    }

    fn compare(&mut self, params: &[NameId], id: ExportId, kind: Kind) -> Result<Made> {
        let ty = self.source.exported(id.0).ok_or("unresolved")?;
        *self.meter.steps = 0;
        let expected = self.reference_proofs(ty);
        let cost = *self.meter.steps;
        *self.meter.steps = 0;
        self.meter.ceiling = cost.saturating_sub(1);
        assert!(matches!(self.made(params, ty, kind), Err(Code::STEPS)));
        *self.meter.steps = 0;
        self.meter.ceiling = cost;
        let made = self.made(params, ty, kind).map_err(|e| format!("{e:?}"))?;
        assert_eq!((made.constant.skip, made.constant.proof), expected);
        assert_eq!(*self.meter.steps, cost);
        self.meter.ceiling = u64::MAX;
        Ok(made)
    }
}

const fn draft<'a>(
    library: &'a Library,
    tables: &'a Tables,
    own: &'a mut Own,
    steps: &'a mut u64,
) -> Draft<'a> {
    Draft {
        library,
        visible: library.constants.len(),
        own,
        source: &tables.terms,
        levels: &tables.levels,
        meter: Meter {
            steps,
            ceiling: u64::MAX,
        },
    }
}

fn push(tables: &mut Tables, node: ExportNode) -> Result<ExportId> {
    tables.push_export(node).ok_or_else(|| "export".into())
}

fn commit(
    library: &mut Library,
    tables: &Tables,
    name: NameId,
    params: &[NameId],
    ty: ExportId,
) -> Result<()> {
    library.note_params(params).map_err(|_| "params")?;
    let made =
        draft(library, tables, &mut Own::default(), &mut 0).compare(params, ty, Kind::Axiom)?;
    library.add(name, made).map_err(|_| "commit".into())
}

#[test]
fn shared_domains_match_unmemoized_masks_and_budgets() -> Result<()> {
    for seed in 1..=16 {
        let mut random = Random::new(seed);
        let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
        let mut library = Library::new(vec![]);
        let u = tables.intern_name("u").ok_or("u")?;
        let zero = tables.push_level(Level::Zero).ok_or("zero")?;
        let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
        let param = tables.push_level(Level::Param(u)).ok_or("param")?;
        let max = tables.push_level(Level::Max(zero, zero)).ok_or("max")?;
        let imax = tables.push_level(Level::IMax(param, zero)).ok_or("imax")?;
        let levels = [zero, one, param, max, imax];
        let mut terms = Vec::new();
        let prop = push(&mut tables, ExportNode::Sort(zero))?;
        let var = push(&mut tables, ExportNode::BVar(0))?;
        terms.extend([prop, var, push(&mut tables, ExportNode::BVar(65))?]);
        for (i, level) in levels.into_iter().enumerate() {
            let name = tables.intern_name(&format!("C{i}")).ok_or("C")?;
            let mut ty = push(&mut tables, ExportNode::Sort(level))?;
            terms.push(ty);
            for _ in 0..i {
                ty = push(&mut tables, ExportNode::Forall(prop, ty))?;
            }
            commit(&mut library, &tables, name, &[u], ty)?;
            for args in [&[][..], &[zero], &[one], &[param], &[imax], &[one, zero]] {
                let list = tables.intern_levels(args).ok_or("list")?;
                let mut app = push(&mut tables, ExportNode::Const(name, list))?;
                for _ in 0..=i {
                    terms.push(app);
                    app = push(&mut tables, ExportNode::App(app, prop))?;
                }
                terms.push(app);
            }
        }
        for i in 0..80 {
            let name = tables.intern_name(&format!("D{i}")).ok_or("D")?;
            let mut ty = random.pick(&terms)?;
            for _ in 0..random.below(110) {
                let a = random.pick(&terms)?;
                let b = random.pick(&terms)?;
                let domain = match random.below(6) {
                    0 => push(&mut tables, ExportNode::Forall(a, b))?,
                    1 => push(&mut tables, ExportNode::Let(prop, a, b))?,
                    2 => push(&mut tables, ExportNode::App(var, a))?,
                    _ => a,
                };
                ty = push(&mut tables, ExportNode::Forall(domain, ty))?;
            }
            commit(&mut library, &tables, name, &[u], ty)?;
            let args = tables.intern_levels(&[zero]).ok_or("zero")?;
            terms.push(push(&mut tables, ExportNode::Const(name, args))?);
        }
        assert!(library.domains.values().any(|&(p, _)| p == Proof::Always));
        assert!(library.domains.values().any(|&(p, _)| p == Proof::Never));
        assert!(!library.domains.contains_key(&TermId(var.0)));
    }
    Ok(())
}

#[test]
fn visibility_and_pending_changes_match_fresh_traversals() -> Result<()> {
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let prop = push(&mut tables, ExportNode::Sort(zero))?;
    let ty = push(&mut tables, ExportNode::Sort(one))?;
    let name = tables.intern_name("future").ok_or("future")?;
    let empty = tables.intern_levels(&[]).ok_or("args")?;
    let domain = push(&mut tables, ExportNode::Const(name, empty))?;
    let arrow = push(&mut tables, ExportNode::Forall(domain, domain))?;
    for (first, second) in [(prop, ty), (ty, prop)] {
        let mut library = Library::new(vec![]);
        commit(&mut library, &tables, NameId(10), &[], arrow)?;
        assert!(!library.domains.contains_key(&TermId(domain.0)));
        commit(&mut library, &tables, name, &[], first)?;
        commit(&mut library, &tables, NameId(11), &[], arrow)?;
        assert!(library.domains.contains_key(&TermId(domain.0)));
        let mut own = Own::default();
        for pending in [second, first] {
            let mut steps = 0;
            let mut d = draft(&library, &tables, &mut own, &mut steps);
            d.visible = 1;
            d.compare(&[], arrow, Kind::Axiom)?;
            let made = d.compare(&[], pending, Kind::Pending)?;
            d.own.add(name, made);
            d.compare(&[], arrow, Kind::Axiom)?;
            d.own.clear();
            assert!(d.made(&[], TermId(u32::MAX), Kind::Axiom).is_err());
        }
        commit(&mut library, &tables, name, &[], second)?;
        commit(&mut library, &tables, NameId(12), &[], arrow)?;
    }
    Ok(())
}

#[test]
fn proof_irrelevance_requires_a_prop_domain_in_fresh_checkers() -> Result<()> {
    for (level, proof) in [
        ("0", true),
        ("(imax 1 0)", true),
        ("1", false),
        ("(max 0 1)", false),
    ] {
        let mut script = Script::parse(&format!(
            "(axiom C (u) (S u)) (axiom a () (@ C {level})) (axiom b () (@ C {level}))
             (axiom P () (-> (@ C {level}) Prop)) (axiom h () (P a)) (thm test () (P b) h)"
        ))?;
        let shared = script.header_of(1).ok_or("a")?.ty;
        script.header_of(2).ok_or("b")?.ty = shared;
        let predicate = script.header_of(3).ok_or("P")?.ty;
        let Some(Shape::Pi(domain, _)) = script.shapes.get_mut(index(predicate.0)) else {
            return Err("predicate domain".into());
        };
        *domain = shared.0;
        for v320 in [false, true] {
            let (theorem, prefix) = script.items.split_last().ok_or("theorem")?;
            for switches in [Switches::ALL, Switches::NONE] {
                let check = || {
                    let mut session = Session::open(
                        &script,
                        Setup {
                            switches,
                            v320,
                            ..Setup::PLAIN
                        },
                    )?;
                    for item in prefix {
                        assert_eq!(session.admit(item), Ok(()));
                    }
                    session.admit(theorem)
                };
                let result = check();
                assert_eq!(result, check());
                if proof {
                    assert_eq!(result, Ok(()));
                } else {
                    assert!(
                        matches!(result, Err(KernelError::TypeMismatch { .. })),
                        "{result:?}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn prop_arg_erasure_deduplicates_proofs_and_rejects_ill_typed_arguments() -> Result<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let script = Script::parse(
        "(axiom P () Prop) (axiom Q () Prop) (axiom p1 () P) (axiom p2 () P) (axiom q () Q)
         (axiom A () Type) (axiom a () A) (axiom f () (-> P A))
         (axiom U (u) (S u)) (axiom fpoly (u) (-> (@ U u) A))
         (def usep () (-> P P) (\\ (h P) h))
         (def deadp () (-> P A) (\\ (_ P) a))
         (axiom R () (-> A Prop)) (axiom hp () (R (f p1)))
         (thm ok () (R (f p2)) hp)
         (thm bad_prop () (R (f q)) hp)
         (thm bad_type () (R (f A)) hp)",
    )?;
    for switches in [Switches::ALL, Switches::NONE] {
        let mut session = Session::open(
            &script,
            Setup {
                switches,
                ..Setup::PLAIN
            },
        )
        .map_err(fail)?;
        let prefix = script.items.get(..14).ok_or("prefix")?;
        for item in prefix {
            session.admit(item).map_err(fail)?;
        }
        let ok_item = script.items.get(14).ok_or("ok")?;
        let bad_prop = script.items.get(15).ok_or("bad_prop")?;
        let bad_type = script.items.get(16).ok_or("bad_type")?;
        session.admit(ok_item).map_err(fail)?;
        let f_name = session.own.store.intern_name("f").ok_or("f")?;
        let fpoly_name = session.own.store.intern_name("fpoly").ok_or("fpoly")?;
        let usep_name = session.own.store.intern_name("usep").ok_or("usep")?;
        let deadp_name = session.own.store.intern_name("deadp").ok_or("deadp")?;
        let p1_name = session.own.store.intern_name("p1").ok_or("p1")?;
        let p2_name = session.own.store.intern_name("p2").ok_or("p2")?;
        let empty = session.own.store.intern_levels(&[]).ok_or("empty")?;
        let f_ex = push(&mut session.own.store, ExportNode::Const(f_name, empty))?;
        let p1_ex = push(&mut session.own.store, ExportNode::Const(p1_name, empty))?;
        let p2_ex = push(&mut session.own.store, ExportNode::Const(p2_name, empty))?;
        let app1_ex = push(&mut session.own.store, ExportNode::App(f_ex, p1_ex))?;
        let app2_ex = push(&mut session.own.store, ExportNode::App(f_ex, p2_ex))?;
        let app1 = TermId(
            session
                .own
                .store
                .resolve_export(app1_ex)
                .ok_or("resolve1")?
                .0,
        );
        let app2 = TermId(
            session
                .own
                .store
                .resolve_export(app2_ex)
                .ok_or("resolve2")?
                .0,
        );
        session
            .checker
            .inside(&mut session.own.store, |core| {
                assert_eq!(core.constant(f_name).map(|c| c.pmask), Some(1));
                assert_eq!(core.constant(fpoly_name).map(|c| c.pmask), Some(0));
                assert_eq!(core.constant(usep_name).map(|c| c.pmask), Some(0));
                assert_eq!(core.constant(deadp_name).map(|c| c.pmask), Some(1));
                core.set_erase(true);
                let v1 = core.open_term(app1);
                let v2 = core.open_term(app2);
                core.set_erase(false);
                assert!(v1.is_ok() && v1 == v2, "{v1:?} vs {v2:?}");
                if let Ok(val) = v1 {
                    let arg0 = core.heap.app_arg(val, 0);
                    assert_eq!(
                        arg0.map(|a| core.heap.cell(a)),
                        Some(super::super::value::Cell::Erased)
                    );
                }
            })
            .map_err(fail)?;
        for bad in [bad_prop, bad_type] {
            let mut bad_session = Session::open(
                &script,
                Setup {
                    switches,
                    ..Setup::PLAIN
                },
            )
            .map_err(fail)?;
            for item in prefix {
                bad_session.admit(item).map_err(fail)?;
            }
            let res = bad_session.admit(bad);
            assert!(
                matches!(res, Err(KernelError::TypeMismatch { .. })),
                "{res:?}"
            );
        }
    }
    Ok(())
}

const ERASURE_PRELUDE: &str = "\
(data Eq (u) 2 1 0 - (! (A (S u)) (a A) (b A) Prop) ((Eq.refl 0 (! (A (S u)) (a A) ((@ Eq u) A a a))))
  ((Eq.rec (v u) k 1 1 ((A (S u)) (a A) (m (! (b A) (h ((@ Eq u) A a b)) (S v))) (r (m a ((@ Eq.refl u) A a))))
    (! (b A) (h ((@ Eq u) A a b)) (m b h)) ((Eq.refl 0 r)))))
(quot Quot type (u) (! (A (S u)) (r (-> A A Prop)) (S u)))
(quot Quot.mk ctor (u) (! (A (S u)) (r (-> A A Prop)) (a A) ((@ Quot u) A r)))
(quot Quot.lift lift (u v) (! (A (S u)) (r (-> A A Prop)) (B (S v)) (f (-> A B))
  (h (! (a A) (b A) (e (r a b)) ((@ Eq v) B (f a) (f b)))) (q ((@ Quot u) A r)) B))
(data S () 3 0 0 - (! (P Prop) (F (-> P Type)) (h P) Type)
  ((S.mk 1 (! (P Prop) (F (-> P Type)) (h P) (x (F h)) (S P F h))))
  ((S.rec (u) n 1 1 ((P Prop) (F (-> P Type)) (h P) (m (-> (S P F h) (S u))) (f (! (x (F h)) (m (S.mk P F h x)))))
    (! (t (S P F h)) (m t)) ((S.mk 1 (\\ (x (F h)) (f x)))))))
(axiom P () Prop) (axiom Q () Prop) (axiom p1 () P) (axiom p2 () P) (axiom q () Q)
(axiom A () Type) (axiom a () A) (axiom r () (-> A A Prop)) (axiom idA () (-> A A))
(axiom h1 () (! (x A) (y A) (e (r x y)) ((@ Eq 1) A (idA x) (idA y))))
(axiom h2 () (! (x A) (y A) (e (r x y)) ((@ Eq 1) A (idA x) (idA y))))
(opaque op () (-> P A) (\\ (_ P) a))
(axiom R () (-> A Prop))
(axiom hop () (R (op p1)))
(axiom hql () (R ((@ Quot.lift 1 1) A r A idA h1 ((@ Quot.mk 1) A r a))))";

#[test]
fn prop_arg_erasure_covers_opaque_quot_lift_and_dependent_structure_proj() -> Result<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let script = Script::parse(&format!(
        "{ERASURE_PRELUDE}
         (thm op_ok () (R (op p2)) hop)
         (thm ql_ok () (R ((@ Quot.lift 1 1) A r A idA h2 ((@ Quot.mk 1) A r a))) hql)
         (def s_proj () (! (P Prop) (F (-> P Type)) (h P) (s (S P F h)) (F h))
           (\\ (P Prop) (F (-> P Type)) (h P) (s (S P F h)) (. S 0 s)))
         (thm op_bad () (R (op q)) hop)
         (thm ql_bad () (R ((@ Quot.lift 1 1) A r A idA p1 ((@ Quot.mk 1) A r a))) hql)"
    ))?;
    let split = script.items.len().saturating_sub(5);
    let prefix = script.items.get(..split).ok_or("prefix")?;
    let tail = script.items.get(split..).ok_or("tail")?;
    let [op_ok, ql_ok, s_proj, op_bad, ql_bad] = tail else {
        return Err("tail".into());
    };
    for switches in [Switches::ALL, Switches::NONE] {
        let mut session = Session::open(
            &script,
            Setup {
                switches,
                ..Setup::PLAIN
            },
        )
        .map_err(fail)?;
        for item in prefix {
            session.admit(item).map_err(fail)?;
        }
        for good in [op_ok, ql_ok, s_proj] {
            session.admit(good).map_err(fail)?;
        }
        let op_name = session.own.store.intern_name("op").ok_or("op")?;
        let ql_name = session.own.store.intern_name("Quot.lift").ok_or("ql")?;
        let s_name = session.own.store.intern_name("S").ok_or("S")?;
        let smk_name = session.own.store.intern_name("S.mk").ok_or("S.mk")?;
        let p1_name = session.own.store.intern_name("p1").ok_or("p1")?;
        let p2_name = session.own.store.intern_name("p2").ok_or("p2")?;
        let empty = session.own.store.intern_levels(&[]).ok_or("empty")?;
        let op_ex = push(&mut session.own.store, ExportNode::Const(op_name, empty))?;
        let p1_ex = push(&mut session.own.store, ExportNode::Const(p1_name, empty))?;
        let p2_ex = push(&mut session.own.store, ExportNode::Const(p2_name, empty))?;
        let e1 = push(&mut session.own.store, ExportNode::App(op_ex, p1_ex))?;
        let e2 = push(&mut session.own.store, ExportNode::App(op_ex, p2_ex))?;
        let op1 = TermId(session.own.store.resolve_export(e1).ok_or("op1")?.0);
        let op2 = TermId(session.own.store.resolve_export(e2).ok_or("op2")?.0);
        session
            .checker
            .inside(&mut session.own.store, |core| {
                assert_eq!(core.constant(op_name).map(|c| c.pmask), Some(1));
                assert_eq!(core.constant(ql_name).map(|c| c.pmask), Some(0x10));
                assert_eq!(core.constant(s_name).map(|c| c.pmask), Some(0));
                assert_eq!(core.constant(smk_name).map(|c| c.pmask), Some(0));
                core.set_erase(true);
                let v1 = core.open_term(op1);
                let v2 = core.open_term(op2);
                core.set_erase(false);
                assert!(v1.is_ok() && v1 == v2, "{v1:?} vs {v2:?}");
                if let Ok(val) = v1 {
                    assert_eq!(
                        core.heap.app_arg(val, 0).map(|a| core.heap.cell(a)),
                        Some(super::super::value::Cell::Erased)
                    );
                }
            })
            .map_err(fail)?;
        for bad in [op_bad, ql_bad] {
            let mut bad_session = Session::open(
                &script,
                Setup {
                    switches,
                    ..Setup::PLAIN
                },
            )
            .map_err(fail)?;
            for item in prefix {
                bad_session.admit(item).map_err(fail)?;
            }
            let res = bad_session.admit(bad);
            assert!(
                matches!(res, Err(KernelError::TypeMismatch { .. })),
                "{res:?}"
            );
        }
    }
    Ok(())
}

fn spine_decl(name: &str, width: usize, is_prop: impl Fn(usize) -> bool) -> alloc::string::String {
    let mut out = format!("(axiom {name} () (->");
    for idx in 0..width {
        out.push_str(if is_prop(idx) { " P" } else { " A" });
    }
    out.push_str(" A))");
    out
}

fn spine_app(
    name: &str,
    width: usize,
    arg_at: impl Fn(usize) -> &'static str,
) -> alloc::string::String {
    let mut out = format!("({name}");
    for idx in 0..width {
        out.push(' ');
        out.push_str(arg_at(idx));
    }
    out.push(')');
    out
}

fn build_f66_pair(
    store: &mut Tables,
    f66_name: NameId,
    wide: impl Fn(usize) -> bool,
) -> Result<(TermId, TermId)> {
    let a_name = store.intern_name("a").ok_or("a")?;
    let p1_name = store.intern_name("p1").ok_or("p1")?;
    let p2_name = store.intern_name("p2").ok_or("p2")?;
    let empty = store.intern_levels(&[]).ok_or("empty")?;
    let f66_ex = push(store, ExportNode::Const(f66_name, empty))?;
    let a_ex = push(store, ExportNode::Const(a_name, empty))?;
    let p1_ex = push(store, ExportNode::Const(p1_name, empty))?;
    let p2_ex = push(store, ExportNode::Const(p2_name, empty))?;
    let (mut t1, mut t2) = (f66_ex, f66_ex);
    for idx in 0..66_usize {
        let arg1 = if wide(idx) { p1_ex } else { a_ex };
        let arg2 = if matches!(idx, 0 | 10 | 63) {
            p2_ex
        } else if wide(idx) {
            p1_ex
        } else {
            a_ex
        };
        t1 = push(store, ExportNode::App(t1, arg1))?;
        t2 = push(store, ExportNode::App(t2, arg2))?;
    }
    let term1 = TermId(store.resolve_export(t1).ok_or("t1")?.0);
    let term2 = TermId(store.resolve_export(t2).ok_or("t2")?.0);
    Ok((term1, term2))
}

#[test]
fn prop_arg_erasure_handles_ten_arg_mixed_spine() -> Result<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let odd = |idx: usize| idx & 1 == 1;
    let f10_decl = spine_decl("f10", 10, odd);
    let f10_p1 = spine_app("f10", 10, |i| if odd(i) { "p1" } else { "a" });
    let f10_p2 = spine_app("f10", 10, |i| if odd(i) { "p2" } else { "a" });
    let f10_bad = spine_app("f10", 10, |i| {
        if i == 9 {
            "q"
        } else if odd(i) {
            "p1"
        } else {
            "a"
        }
    });
    let script = Script::parse(&format!(
        "(axiom P () Prop) (axiom Q () Prop) (axiom p1 () P) (axiom p2 () P) (axiom q () Q)
         (axiom A () Type) (axiom a () A) (axiom R () (-> A Prop))
         {f10_decl} (axiom h10 () (R {f10_p1}))
         (thm ok10 () (R {f10_p2}) h10)
         (thm bad10 () (R {f10_bad}) h10)"
    ))?;
    let split = script.items.len().saturating_sub(2);
    let prefix = script.items.get(..split).ok_or("prefix")?;
    let [ok10, bad10] = script.items.get(split..).ok_or("tail")? else {
        return Err("tail".into());
    };
    let mut session = Session::open(&script, Setup::PLAIN).map_err(fail)?;
    for item in prefix {
        session.admit(item).map_err(fail)?;
    }
    session.admit(ok10).map_err(fail)?;
    let f10_name = session.own.store.intern_name("f10").ok_or("f10")?;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            assert_eq!(core.constant(f10_name).map(|c| c.pmask), Some(0x2aa));
        })
        .map_err(fail)?;
    let mut bad_session = Session::open(&script, Setup::PLAIN).map_err(fail)?;
    for item in prefix {
        bad_session.admit(item).map_err(fail)?;
    }
    let res = bad_session.admit(bad10);
    assert!(
        matches!(res, Err(KernelError::TypeMismatch { .. })),
        "{res:?}"
    );
    Ok(())
}

#[test]
fn prop_arg_erasure_handles_66_arg_spine_beyond_mask() -> Result<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let wide = |idx: usize| matches!(idx, 0 | 10 | 63 | 64 | 65);
    let f66_decl = spine_decl("f66", 66, wide);
    let f66_p1 = spine_app("f66", 66, |i| if wide(i) { "p1" } else { "a" });
    let f66_p2 = spine_app("f66", 66, |i| if wide(i) { "p2" } else { "a" });
    let f66_bad63 = spine_app("f66", 66, |i| {
        if i == 63 {
            "q"
        } else if wide(i) {
            "p1"
        } else {
            "a"
        }
    });
    let f66_bad65 = spine_app("f66", 66, |i| {
        if i == 65 {
            "q"
        } else if wide(i) {
            "p1"
        } else {
            "a"
        }
    });
    let script = Script::parse(&format!(
        "(axiom P () Prop) (axiom Q () Prop) (axiom p1 () P) (axiom p2 () P) (axiom q () Q)
         (axiom A () Type) (axiom a () A) (axiom R () (-> A Prop))
         {f66_decl} (axiom h66 () (R {f66_p1}))
         (thm ok66 () (R {f66_p2}) h66)
         (thm bad63 () (R {f66_bad63}) h66)
         (thm bad65 () (R {f66_bad65}) h66)"
    ))?;
    let split = script.items.len().saturating_sub(3);
    let prefix = script.items.get(..split).ok_or("prefix")?;
    let [ok66, bad63, bad65] = script.items.get(split..).ok_or("tail")? else {
        return Err("tail".into());
    };
    let mut session = Session::open(&script, Setup::PLAIN).map_err(fail)?;
    for item in prefix {
        session.admit(item).map_err(fail)?;
    }
    session.admit(ok66).map_err(fail)?;
    let f66_name = session.own.store.intern_name("f66").ok_or("f66")?;
    let (term1, term2) = build_f66_pair(&mut session.own.store, f66_name, wide)?;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            assert_eq!(
                core.constant(f66_name).map(|c| c.pmask),
                Some(1_u64 | 0x400_u64 | 0x8000_0000_0000_0000_u64)
            );
            core.set_erase(true);
            let v1 = core.open_term(term1);
            let v2 = core.open_term(term2);
            core.set_erase(false);
            assert!(v1.is_ok() && v1 == v2, "{v1:?} vs {v2:?}");
            if let Ok(val) = v1 {
                assert_eq!(
                    core.heap.app_arg(val, 2).map(|x| core.heap.cell(x)),
                    Some(super::super::value::Cell::Erased)
                );
                assert_ne!(
                    core.heap.app_arg(val, 1).map(|x| core.heap.cell(x)),
                    Some(super::super::value::Cell::Erased)
                );
                assert_ne!(
                    core.heap.app_arg(val, 0).map(|x| core.heap.cell(x)),
                    Some(super::super::value::Cell::Erased)
                );
            }
        })
        .map_err(fail)?;
    for bad in [bad63, bad65] {
        let mut bad_session = Session::open(&script, Setup::PLAIN).map_err(fail)?;
        for item in prefix {
            bad_session.admit(item).map_err(fail)?;
        }
        let res = bad_session.admit(bad);
        assert!(
            matches!(res, Err(KernelError::TypeMismatch { .. })),
            "{res:?}"
        );
    }
    Ok(())
}

#[test]
fn prop_arg_erasure_agrees_with_erase_disabled_on_valid_and_invalid_batch() -> Result<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let script = Script::parse(&format!(
        "{ERASURE_PRELUDE}
         (axiom f () (-> P A))
         (def usep () (-> P P) (\\ (h P) h))
         (def deadp () (-> P A) (\\ (_ P) a))
         (axiom hf () (R (f p1)))
         (axiom hd () (R (deadp p1)))
         (thm ok_ax () (R (f p2)) hf)
         (thm ok_op () (R (op p2)) hop)
         (thm ok_dead () (R (deadp p2)) hd)
         (thm ok_use () P (usep p1))
         (thm ok_ql () (R ((@ Quot.lift 1 1) A r A idA h2 ((@ Quot.mk 1) A r a))) hql)
         (def ok_proj () (! (P Prop) (F (-> P Type)) (h P) (s (S P F h)) (F h))
           (\\ (P Prop) (F (-> P Type)) (h P) (s (S P F h)) (. S 0 s)))
         (thm bad_ax () (R (f q)) hf)
         (thm bad_op () (R (op q)) hop)
         (thm bad_dead () (R (deadp q)) hd)
         (thm bad_ql () (R ((@ Quot.lift 1 1) A r A idA p1 ((@ Quot.mk 1) A r a))) hql)"
    ))?;
    let split = script.items.len().saturating_sub(10);
    let prefix = script.items.get(..split).ok_or("prefix")?;
    let cases = script.items.get(split..).ok_or("cases")?;
    let expected = [
        true, true, true, true, true, true, false, false, false, false,
    ];
    let mut session = Session::open(&script, Setup::PLAIN).map_err(fail)?;
    for item in prefix {
        session.admit(item).map_err(fail)?;
    }
    let mut pairs = Vec::new();
    for item in cases {
        let decls = session.own.declarations(item).ok_or("decls")?;
        let decl = decls.first().ok_or("decl")?;
        let (ty_id, val_id) = match decl {
            crate::env::Declaration::Definition { header, value, .. }
            | crate::env::Declaration::Theorem {
                header,
                value: crate::expr::Proof::Term(value),
                ..
            } => (header.ty, *value),
            _ => return Err("unexpected decl".into()),
        };
        pairs.push((TermId(ty_id.0), TermId(val_id.0)));
    }
    session
        .checker
        .inside(&mut session.own.store, |core| {
            for (&(ty, val), &want_ok) in pairs.iter().zip(&expected) {
                let mut results = [false; 2];
                for (slot, erase) in results.iter_mut().zip([false, true]) {
                    core.reset();
                    core.set_erase(erase);
                    let res = core.sort_term(ty).and_then(|_| {
                        core.open_term(ty).and_then(|goal| {
                            core.check_goal(val, &super::super::value::Scope::empty(), goal, false)
                        })
                    });
                    core.set_erase(false);
                    *slot = res.is_ok();
                }
                let [off, on] = results;
                assert_eq!(off, want_ok);
                assert_eq!(on, want_ok);
            }
        })
        .map_err(fail)?;
    Ok(())
}
