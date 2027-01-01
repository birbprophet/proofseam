mod elim_and_isolation_test;
mod limits_and_model_test;

use alloc::format;

use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::term::{Node, TermId};
use super::super::value::Scope;
use super::super::words::Word;
use crate::expr::{ExportNode, Literal};
use crate::limits::Limits;

const ARITHMETIC: &str = include_str!("../model/arithmetic.tape");

const FAMILIES: &str = include_str!("../model/families.tape");

const TEXT: &str = include_str!("../model/text.tape");

const TOP: Scope = Scope::empty();

const CHAR_DECL: &str = "(data Char () 0 0 0 - Type ((Char.mk 1 (-> Nat Char)))
   ((Char.rec (u) n 1 1 ((m (-> Char (S u))) (f (! (n Nat) (m (Char.mk n))))) (! (t Char) (m t)) ((Char.mk 1 (\\ (n Nat) (f n)))))))";

const CHAR_OF_NAT: &str = "(def Char.ofNat () (-> Nat Char) Char.mk)";

const STR_IND: &str = "(data String () 0 0 0 - Type ((String.ofList 1 (-> ((@ List 0) Char) String)))
   ((String.rec (u) n 1 1 ((m (-> String (S u))) (f (! (l ((@ List 0) Char)) (m (String.ofList l))))) (! (t String) (m t)) ((String.ofList 1 (\\ (l ((@ List 0) Char)) (f l)))))))";

fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

fn base_script() -> Made<Script> {
    Script::parse(&[FAMILIES, ARITHMETIC, TEXT].concat())
}

fn session_with(script: &Script, switches: Switches, limits: Limits) -> Made<Session> {
    let setup = Setup {
        switches,
        limits,
        ..Setup::PLAIN
    };
    let mut session = Session::open(script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    Ok(session)
}

fn intern_lit(session: &mut Session, word: Word, text: &str) -> Made<TermId> {
    let id = session
        .own
        .store
        .intern_text(text)
        .ok_or("intern_text failed")?;
    let lit = if word == Word::Str {
        Literal::Str(id)
    } else {
        Literal::Bytes(id)
    };
    let export = session
        .own
        .store
        .push_export(ExportNode::Lit(lit))
        .ok_or("push_export failed")?;
    let expr = session
        .own
        .store
        .resolve_export(export)
        .ok_or("resolve_export failed")?;
    Ok(TermId(expr.0))
}

fn inside_ok<T>(session: &mut Session, f: impl FnOnce(&mut Core<'_>) -> Made<T>) -> Made<T> {
    let mut out: Option<Made<T>> = None;
    let own = &mut session.own.store;
    session
        .checker
        .inside(own, |core| {
            out = Some(f(core));
        })
        .map_err(|e| format!("{e:?}"))?;
    out.ok_or("missing inside output")?
}

fn rec_app(core: &mut Core<'_>, word: Word, lit: TermId) -> Made<TermId> {
    let (rec_name, elem_word, wrap_name) = if word == Word::Str {
        ("String.rec", Word::Char, "List")
    } else {
        ("ByteArray.rec", Word::Byte, "Array")
    };
    let rec = core
        .names
        .lookup(rec_name)
        .ok_or_else(|| format!("missing {rec_name}"))?;
    let wrap = core
        .names
        .lookup(wrap_name)
        .ok_or_else(|| format!("missing {wrap_name}"))?;
    let zero_lvl = core.levels.zero();
    let one_lvl = core.levels.succ(zero_lvl).ok_or("levels.succ exhausted")?;
    let zero_list = core
        .heap
        .terms
        .level_list(&[zero_lvl])
        .map_err(|e| format!("{e:?}"))?;
    let one_list = core
        .heap
        .terms
        .level_list(&[one_lvl])
        .map_err(|e| format!("{e:?}"))?;
    let rec_term = core
        .make(Node::Const {
            name: rec,
            levels: one_list,
        })
        .map_err(|e| format!("{e:?}"))?;
    let target_ty = core.word_app(word, &[]).map_err(|e| format!("{e:?}"))?;
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let zero = core
        .word_app(Word::Zero, &[])
        .map_err(|e| format!("{e:?}"))?;
    let motive = core
        .make(Node::Lam(target_ty, nat))
        .map_err(|e| format!("{e:?}"))?;
    let elem = core
        .word_app(elem_word, &[])
        .map_err(|e| format!("{e:?}"))?;
    let wrap_const = core
        .make(Node::Const {
            name: wrap,
            levels: zero_list,
        })
        .map_err(|e| format!("{e:?}"))?;
    let field_ty = core.app(wrap_const, elem).map_err(|e| format!("{e:?}"))?;
    let minor = core
        .make(Node::Lam(field_ty, zero))
        .map_err(|e| format!("{e:?}"))?;
    core.apps(rec_term, &[motive, minor, lit])
        .map_err(|e| format!("{e:?}"))
}
