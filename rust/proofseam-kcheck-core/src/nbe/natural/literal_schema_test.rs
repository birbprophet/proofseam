mod rollback_and_model_test;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail};
use super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::state::{Core, Switches};
use super::super::term::TermId;
use super::super::value::{Scope, Val};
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
const UINT8_DECL: &str = "(data UInt8 () 0 0 0 - Type ((UInt8.mk 1 (-> Nat UInt8)))
   ((UInt8.rec (u) n 1 1 ((m (-> UInt8 (S u))) (f (! (n Nat) (m (UInt8.mk n))))) (! (t UInt8) (m t)) ((UInt8.mk 1 (\\ (n Nat) (f n)))))))";
const UINT8_OF_NAT: &str = "(def UInt8.ofNat () (-> Nat UInt8) UInt8.mk)";
const ARRAY_DECL: &str = "(data Array (u) 1 0 0 - (-> (S (s u)) (S (s u))) ((Array.mk 1 (! (A (S (s u))) (l ((@ List u) A)) ((@ Array u) A))))
   ((Array.rec (v u) n 1 1 ((A (S (s u))) (m (-> ((@ Array u) A) (S v))) (f (! (l ((@ List u) A)) (m ((@ Array.mk u) A l))))) (! (t ((@ Array u) A)) (m t)) ((Array.mk 1 (\\ (l ((@ List u) A)) (f l)))))))";
const BYTES_IND: &str = "(data ByteArray () 0 0 0 - Type ((ByteArray.mk 1 (-> ((@ Array 0) UInt8) ByteArray)))
   ((ByteArray.rec (u) n 1 1 ((m (-> ByteArray (S u))) (f (! (a ((@ Array 0) UInt8)) (m (ByteArray.mk a))))) (! (t ByteArray) (m t)) ((ByteArray.mk 1 (\\ (a ((@ Array 0) UInt8)) (f a)))))))";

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

fn check_term(core: &mut Core<'_>, term: TermId) -> Result<(Val, Val), Code> {
    core.check(term, &TOP, true)
        .map(|found| (found.ty, found.value))
}

const fn literal_verified(core: &Core<'_>, word: Word) -> bool {
    match word {
        Word::Str => core.caches.literal_ok & 1 != 0,
        Word::Bytes => core.caches.literal_ok & 2 != 0,
        _ => false,
    }
}

#[derive(Clone, Copy)]
enum Expect {
    Ok,
    Missing,
    Mismatch,
}

fn intern_batch(session: &mut Session, word: Word, payloads: &[String]) -> Made<Vec<TermId>> {
    payloads
        .iter()
        .map(|payload| intern_lit(session, word, payload))
        .collect()
}

fn probe_batch(
    core: &mut Core<'_>,
    terms: &[TermId],
    word: Word,
    expected_kind: Expect,
) -> (Result<(), Fail>, bool, u64) {
    core.steps = 0;
    let vars_before = core.heap.vars_len();
    let var_types_before = core.var_types.len();
    let level_before = core.fresh_level;
    let mut last = Ok((Val::NONE, Val::NONE));
    let mut first_steps = 0_u64;
    for (round, &term) in terms.iter().enumerate() {
        last = check_term(core, term);
        if round == 0 {
            first_steps = core.steps;
        }
        assert_eq!(core.heap.vars_len(), vars_before);
        assert_eq!(core.var_types.len(), var_types_before);
        assert_eq!(core.fresh_level, level_before);
        match expected_kind {
            Expect::Ok => {
                assert!(last.is_ok(), "{last:?}");
            }
            Expect::Missing => {
                assert!(
                    matches!(last, Err(err) if matches!(err.fail(core.fault), Fail::Unknown(_))),
                    "{last:?}"
                );
                assert!(!literal_verified(core, word));
            }
            Expect::Mismatch => {
                assert!(
                    matches!(last, Err(err) if matches!(err.fail(core.fault), Fail::Mismatch(_))),
                    "{last:?}"
                );
                assert!(!literal_verified(core, word));
            }
        }
    }
    let normalized = last.map(|_| ()).map_err(|c| match c.fail(core.fault) {
        Fail::Mismatch(_) => Fail::Mismatch(0),
        other => other,
    });
    (normalized, literal_verified(core, word), first_steps)
}

fn run_session_probe(
    script: &Script,
    switches: Switches,
    word: Word,
    payloads: &[String],
    expected_kind: Expect,
) -> Made<(Result<(), Fail>, bool, u64)> {
    let mut session = session_with(script, switches, LIMITS)?;
    let terms = intern_batch(&mut session, word, payloads)?;
    let mut out = None;
    let own = &mut session.own.store;
    session
        .checker
        .inside(own, |core| {
            out = Some(probe_batch(core, &terms, word, expected_kind));
        })
        .map_err(|e| format!("{e:?}"))?;
    out.ok_or_else(|| "missing probe output".into())
}

fn run_control(tape: &str, word: Word, expected_kind: Expect) -> Made<()> {
    let script = Script::parse(tape)?;
    let text = if word == Word::Str { "ab" } else { "0aff" };
    let payloads: Vec<String> = (0..8_u32)
        .map(|round| {
            if word == Word::Str {
                format!("{text}{round}")
            } else {
                format!("{round:02x}ff")
            }
        })
        .collect();
    let (fast_res, fast_bit, fast_steps) =
        run_session_probe(&script, Switches::ALL, word, &payloads, expected_kind)?;
    let (slow_res, slow_bit, slow_steps) =
        run_session_probe(&script, Switches::NONE, word, &payloads, expected_kind)?;
    let (unshared_res, unshared_bit, unshared_steps) =
        run_session_probe(&script, without(8), word, &payloads, expected_kind)?;
    assert_eq!(fast_steps, unshared_steps);
    assert!(fast_steps <= slow_steps);
    assert!(!slow_bit);
    let expected_bit = matches!(expected_kind, Expect::Ok);
    assert_eq!(fast_bit, expected_bit);
    assert_eq!(unshared_bit, expected_bit);
    assert_eq!(fast_res, slow_res);
    assert_eq!(fast_res, unshared_res);
    Ok(())
}

fn run_negative_cases(cases: &[(&str, Word, Expect, Vec<&str>)]) -> Made<()> {
    for (label, word, expected, parts) in cases {
        let mut tape = [FAMILIES, ARITHMETIC].concat();
        for part in parts {
            tape.push_str(part);
        }
        run_control(&tape, *word, *expected).map_err(|err| format!("{label}: {err}"))?;
    }
    Ok(())
}

#[test]
fn valid_and_negative_string_schemas_match_uncached_oracle() -> Made<()> {
    let valid = [FAMILIES, ARITHMETIC, TEXT].concat();
    run_control(&valid, Word::Str, Expect::Ok)?;
    let no_char = [FAMILIES, ARITHMETIC].concat();
    run_control(&no_char, Word::Str, Expect::Missing)?;
    let cases = [
        (
            "str_without_of_list",
            Word::Str,
            Expect::Missing,
            alloc::vec![
                CHAR_DECL,
                CHAR_OF_NAT,
                "(data String () 0 0 0 - Type ((String.mk 1 (-> ((@ List 0) Char) String)))
                   ((String.rec (u) n 1 1 ((m (-> String (S u))) (f (! (l ((@ List 0) Char)) (m (String.mk l))))) (! (t String) (m t)) ((String.mk 1 (\\ (l ((@ List 0) Char)) (f l)))))))",
            ],
        ),
        (
            "str_axiom",
            Word::Str,
            Expect::Missing,
            alloc::vec![
                CHAR_DECL,
                CHAR_OF_NAT,
                "(axiom String () Type)",
                "(axiom String.ofList () (-> ((@ List 0) Char) String))",
            ],
        ),
        (
            "str_bad_of_nat",
            Word::Str,
            Expect::Mismatch,
            alloc::vec![
                CHAR_DECL,
                "(def Char.ofNat () (-> Nat Nat) (\\ (n Nat) n))",
                STR_IND,
            ],
        ),
        (
            "str_bad_of_list",
            Word::Str,
            Expect::Mismatch,
            alloc::vec![
                CHAR_DECL,
                CHAR_OF_NAT,
                "(data String () 0 0 0 - Type ((String.ofList 1 (-> ((@ List 0) Nat) String)))
                   ((String.rec (u) n 1 1 ((m (-> String (S u))) (f (! (l ((@ List 0) Nat)) (m (String.ofList l))))) (! (t String) (m t)) ((String.ofList 1 (\\ (l ((@ List 0) Nat)) (f l)))))))",
            ],
        ),
    ];
    run_negative_cases(&cases)
}

#[test]
fn valid_and_negative_bytes_schemas_match_uncached_oracle() -> Made<()> {
    let valid = [FAMILIES, ARITHMETIC, TEXT].concat();
    run_control(&valid, Word::Bytes, Expect::Ok)?;
    let no_byte = [FAMILIES, ARITHMETIC].concat();
    run_control(&no_byte, Word::Bytes, Expect::Missing)?;
    let cases = [
        (
            "bytes_axiom",
            Word::Bytes,
            Expect::Missing,
            alloc::vec![
                UINT8_DECL,
                UINT8_OF_NAT,
                ARRAY_DECL,
                "(axiom ByteArray () Type)",
                "(axiom ByteArray.mk () (-> ((@ Array 0) UInt8) ByteArray))",
            ],
        ),
        (
            "bytes_bad_of_nat",
            Word::Bytes,
            Expect::Mismatch,
            alloc::vec![
                UINT8_DECL,
                "(def UInt8.ofNat () (-> Nat Nat) (\\ (n Nat) n))",
                ARRAY_DECL,
                BYTES_IND,
            ],
        ),
        (
            "bytes_bad_array_mk",
            Word::Bytes,
            Expect::Mismatch,
            alloc::vec![
                UINT8_DECL,
                UINT8_OF_NAT,
                "(data Array (u) 1 0 0 - (-> (S (s u)) (S (s u))) ((Array.mk 2 (! (A (S (s u))) (l ((@ List u) A)) (k A) ((@ Array u) A))))
                   ((Array.rec (v u) n 1 1 ((A (S (s u))) (m (-> ((@ Array u) A) (S v))) (f (! (l ((@ List u) A)) (k A) (m ((@ Array.mk u) A l k))))) (! (t ((@ Array u) A)) (m t)) ((Array.mk 2 (\\ (l ((@ List u) A)) (k A) (f l k)))))))",
                BYTES_IND,
            ],
        ),
        (
            "bytes_missing_array_mk",
            Word::Bytes,
            Expect::Missing,
            alloc::vec![
                UINT8_DECL,
                UINT8_OF_NAT,
                "(data Array (u) 1 0 0 - (-> (S (s u)) (S (s u))) ((Array.raw 1 (! (A (S (s u))) (l ((@ List u) A)) ((@ Array u) A))))
                   ((Array.rec (v u) n 1 1 ((A (S (s u))) (m (-> ((@ Array u) A) (S v))) (f (! (l ((@ List u) A)) (m ((@ Array.raw u) A l))))) (! (t ((@ Array u) A)) (m t)) ((Array.raw 1 (\\ (l ((@ List u) A)) (f l)))))))",
                BYTES_IND,
            ],
        ),
        (
            "bytes_bad_mk",
            Word::Bytes,
            Expect::Mismatch,
            alloc::vec![
                CHAR_DECL,
                UINT8_DECL,
                UINT8_OF_NAT,
                ARRAY_DECL,
                "(data ByteArray () 0 0 0 - Type ((ByteArray.mk 1 (-> ((@ Array 0) Char) ByteArray)))
                   ((ByteArray.rec (u) n 1 1 ((m (-> ByteArray (S u))) (f (! (a ((@ Array 0) Char)) (m (ByteArray.mk a))))) (! (t ByteArray) (m t)) ((ByteArray.mk 1 (\\ (a ((@ Array 0) Char)) (f a)))))))",
            ],
        ),
        (
            "bytes_missing_uint8_of_nat",
            Word::Bytes,
            Expect::Missing,
            alloc::vec![UINT8_DECL, ARRAY_DECL, BYTES_IND],
        ),
    ];
    run_negative_cases(&cases)
}

#[test]
fn bad_hex_bytes_are_rejected_without_caching_or_leaking() -> Made<()> {
    let script = base_script()?;
    let mut session = session_with(&script, Switches::ALL, LIMITS)?;
    let bad_terms: Vec<TermId> = ["0", "abc", "0g", "ZZ"]
        .into_iter()
        .map(|bad| intern_lit(&mut session, Word::Bytes, bad))
        .collect::<Made<_>>()?;
    let own = &mut session.own.store;
    session
        .checker
        .inside(own, |core| {
            let vars_before = core.heap.vars_len();
            let var_types_before = core.var_types.len();
            let level_before = core.fresh_level;
            for term in bad_terms {
                let res = check_term(core, term);
                assert!(matches!(res, Err(code) if code.fail(core.fault) == Fail::Invalid));
                assert!(!literal_verified(core, Word::Bytes));
                assert_eq!(core.heap.vars_len(), vars_before);
                assert_eq!(core.var_types.len(), var_types_before);
                assert_eq!(core.fresh_level, level_before);
            }
        })
        .map_err(|e| format!("{e:?}"))
}
