use alloc::format;

use super::super::TermId;
use super::{ERASURE_PRELUDE, push};
use crate::check::KernelError;
use crate::expr::ExportNode;
use crate::level::NameId;
use crate::nbe::Switches;
use crate::nbe::model::script::{Made as Result, Script, Session, Setup};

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
                        Some(super::super::super::value::Cell::Erased)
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
                for (name, _) in (0..).zip(&core.library.by_name) {
                    let wanted = core.constant(NameId(name)).map_or(0, |c| c.pmask);
                    assert_eq!(core.pmask(NameId(name)), wanted, "{name}");
                }
                assert!(
                    [op_name, ql_name]
                        .iter()
                        .all(|&at| core.library.may_mask(at))
                );
                assert!(
                    [s_name, smk_name]
                        .iter()
                        .all(|&at| !core.library.may_mask(at))
                );
                let v1 = core.open_term(op1);
                let v2 = core.open_term(op2);
                core.set_erase(false);
                assert!(v1.is_ok() && v1 == v2, "{v1:?} vs {v2:?}");
                if let Ok(val) = v1 {
                    assert_eq!(
                        core.heap.app_arg(val, 0).map(|a| core.heap.cell(a)),
                        Some(super::super::super::value::Cell::Erased)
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
