use alloc::format;
use alloc::vec::Vec;

use super::super::super::value::Scope;
use super::super::TermId;
use super::{ERASURE_PRELUDE, push};
use crate::check::KernelError;
use crate::expr::ExportNode;
use crate::level::NameId;
use crate::nbe::Tables;
use crate::nbe::model::script::{Made as Result, Script, Session, Setup};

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
                    Some(super::super::super::value::Cell::Erased)
                );
                assert_ne!(
                    core.heap.app_arg(val, 1).map(|x| core.heap.cell(x)),
                    Some(super::super::super::value::Cell::Erased)
                );
                assert_ne!(
                    core.heap.app_arg(val, 0).map(|x| core.heap.cell(x)),
                    Some(super::super::super::value::Cell::Erased)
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
                            core.check_goal(val, &Scope::empty(), goal, false)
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
