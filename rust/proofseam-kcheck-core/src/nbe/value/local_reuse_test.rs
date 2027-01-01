use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::error::KernelError;
use crate::nbe::Switches;
use crate::nbe::model::script::{Made, Script, Session, Setup};

const BASE: &str = "(axiom E () Type) (axiom P () (-> E Prop)) ";
const WIDTHS: [usize; 7] = [2, 13, 30, 31, 32, 33, 40];

fn repeated(count: usize, each: impl Fn(usize) -> String) -> String {
    (0..count).map(each).collect::<Vec<_>>().join(" ")
}

fn telescope(count: usize) -> String {
    repeated(count, |at| format!("(x{at} E)"))
}

fn picks(count: usize) -> Vec<usize> {
    let last = count.saturating_sub(1);
    let mut all = Vec::from([0, 1, count >> 1, last.saturating_sub(1), last]);
    all.sort_unstable();
    all.dedup();
    all
}

fn judge(text: &str, sound: bool) -> Made<()> {
    let script = Script::parse(text)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..Setup::PLAIN
        };
        let verdict = Session::open(&script, setup).and_then(|mut own| own.run(&script));
        let fits = if sound {
            verdict.is_ok()
        } else {
            matches!(
                verdict,
                Err(KernelError::TypeMismatch { .. } | KernelError::InvalidInductive(_))
            )
        };
        assert!(fits, "{sound} {verdict:?} {text}");
    }
    Ok(())
}

#[test]
fn nested_binders_of_one_domain_never_share_a_local() -> Made<()> {
    for count in WIDTHS {
        let open = telescope(count);
        for have in picks(count) {
            for want in picks(count) {
                let text = format!(
                    "{BASE}(thm t () (! {open} (h (P x{have})) (P x{want}))
                      (\\ {open} (h (P x{have})) h))"
                );
                judge(&text, have == want)?;
            }
        }
    }
    Ok(())
}

#[test]
fn closed_functions_of_one_domain_compare_by_the_binder_they_return() -> Made<()> {
    for count in WIDTHS {
        let (open, arrows) = (telescope(count), repeated(count, |_| String::from("E")));
        for have in picks(count) {
            for want in picks(count) {
                let text = format!(
                    "{BASE}(axiom Q () (-> E (-> {arrows} E) Prop))
                     (axiom h () (! (y E) (z E) (Q y (\\ {open} x{have}))))
                     (thm t () (! (z E) (y E) (Q y (\\ {open} x{want}))) (\\ (z E) (y E) (h y z)))"
                );
                judge(&text, have == want)?;
            }
        }
    }
    Ok(())
}

#[test]
fn captured_locals_stay_apart_from_binders_opened_beside_them() -> Made<()> {
    for (left, right) in [("y", "y"), ("y", "z"), ("z", "z"), ("z", "w"), ("w", "y")] {
        for (own, other) in [("a", "a"), ("a", "b"), ("b", "b")] {
            let text = format!(
                "{BASE}(axiom Q () (-> E (-> E E E) Prop)) (axiom g () (-> E E E))
                 (thm t ()
                  (! (w E) (y E) (z E) (h (Q y (\\ (a E) (b E) (g {left} {own}))))
                   (Q y (\\ (a E) (b E) (g {right} {other}))))
                  (\\ (w E) (y E) (z E) (h (Q y (\\ (a E) (b E) (g {left} {own})))) h))"
            );
            judge(&text, (left, own) == (right, other))?;
        }
    }
    Ok(())
}

#[test]
fn one_body_tells_apart_environments_that_differ_in_a_used_variable() -> Made<()> {
    let count = 44_usize;
    let (open, arrows) = (telescope(count), repeated(count, |_| String::from("E")));
    let tiny = Vec::from([43, 29]);
    let spread = Vec::from([43, 38, 30, 21, 14, 13]);
    let far = Vec::from([43, 20, 13, 12, 11, 2, 0]);
    let near = (30..44).collect::<Vec<_>>();
    let wide = (27..44).collect::<Vec<_>>();
    for uses in [tiny, spread, far, near, wide] {
        let taken = repeated(uses.len(), |_| String::from("E"));
        let used = repeated(uses.len(), |at| {
            format!("x{}", uses.get(at).copied().unwrap_or(0))
        });
        let given = |moved: Option<usize>| {
            repeated(count, |at| {
                String::from(if moved == Some(at) { "b" } else { "a" })
            })
        };
        let same = given(None);
        for body in [
            format!("(R (f {used}) (f {used}))"),
            format!("(A (\\ (z E) (R (f {used}) (g z (f {used})))))"),
        ] {
            for moved in uses.iter().copied().chain([1, 25]) {
                let other = given(Some(moved));
                let text = format!(
                    "{BASE}(axiom a () E) (axiom b () E) (axiom f () (-> {taken} E))
                     (axiom g () (-> E E E)) (axiom R () (-> E E Prop))
                     (axiom A () (-> (-> E Prop) Prop))
                     (def F () (-> {arrows} Prop) (\\ {open} {body}))
                     (thm t () (-> (F {same}) (F {other})) (\\ (h (F {same})) h))"
                );
                judge(&text, !uses.contains(&moved))?;
            }
        }
    }
    Ok(())
}

#[test]
fn wide_level_lists_are_told_apart_in_every_place() -> Made<()> {
    let count = 16;
    let names = repeated(count, |at| format!("u{at}"));
    let levels = |skip: Option<usize>| {
        repeated(count, |at| {
            let bump = usize::from(skip == Some(at));
            format!("{}", (at & 1).saturating_add(bump))
        })
    };
    let own = levels(None);
    for skip in (0..count).map(Some).chain([None]) {
        let other = levels(skip);
        let text = format!(
            "(axiom C ({names}) (-> Type Type)) (def D ({names}) (-> Type Type) (@ C {names}))
             (def t () (! (X Type) (x ((@ D {own}) X)) ((@ C {other}) X))
              (\\ (X Type) (x ((@ D {own}) X)) x))"
        );
        judge(&text, skip.is_none())?;
    }
    Ok(())
}

#[test]
fn recursor_fields_of_one_domain_keep_their_own_tokens() -> Made<()> {
    for count in [2, 31, 33] {
        let open = telescope(count);
        let names = |swap: Option<usize>| {
            repeated(count, |at| match swap {
                Some(from) if at == from => format!("x{}", from.saturating_add(1)),
                Some(from) if at == from.saturating_add(1) => format!("x{from}"),
                _ => format!("x{at}"),
            })
        };
        let fields = names(None);
        for swap in [Some(0), Some(count.saturating_sub(2)), None] {
            let given = names(swap);
            let text = format!(
                "{BASE}(data D () 0 0 0 - Type ((D.mk {count} (! {open} D)))
                  ((D.rec (u) n 1 1 ((m (-> D (S u))) (i (! {open} (m (D.mk {fields})))))
                    (! (t D) (m t)) ((D.mk {count} (\\ {open} (i {given})))))))"
            );
            judge(&text, swap.is_none())?;
        }
    }
    Ok(())
}
