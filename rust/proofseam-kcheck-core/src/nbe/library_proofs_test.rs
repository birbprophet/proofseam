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
