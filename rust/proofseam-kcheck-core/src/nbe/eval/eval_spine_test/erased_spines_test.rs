use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::super::constant::bit_set;
use super::super::super::model::script::{Made, Script, Session, Setup};
use super::super::super::state::Core;
use super::super::super::term::TermId;
use super::super::super::value::{Cell, SHORT_APP, Scope, Val};
use super::{apply_all, general, push, term_of};
use crate::expr::ExportNode;

const MASKS: [u64; 6] = [0, 1, 2, 3, 0b10_1010, 0b1_0101_0101];
const WIDTH: usize = SHORT_APP + 2;
const HELD: usize = 1;

struct Family {
    mask: u64,
    head: TermId,
    partial: TermId,
    lambdas: [TermId; 2],
    spines: Vec<TermId>,
}

fn script() -> Made<String> {
    let mut text = String::from(
        "(axiom P () Prop) (axiom p () P) (axiom A () Type) (axiom a () A) (axiom B () Type)",
    );
    for (at, &mask) in MASKS.iter().enumerate() {
        write!(text, " (axiom k{at} () (->").map_err(|e| format!("{e:?}"))?;
        for idx in 0..WIDTH {
            text.push_str(if bit_set(mask, idx) { " P" } else { " A" });
        }
        text.push_str(" B))");
    }
    Ok(text)
}

fn families(session: &mut Session) -> Made<Vec<Family>> {
    let store = &mut session.own.store;
    let empty = store.intern_levels(&[]).ok_or("empty")?;
    let a = store.intern_name("a").ok_or("a")?;
    let a = push(store, ExportNode::Const(a, empty))?;
    let ty = store.intern_name("A").ok_or("A")?;
    let ty = push(store, ExportNode::Const(ty, empty))?;
    let bound = push(store, ExportNode::BVar(0))?;
    let mut made = Vec::new();
    for (at, &mask) in MASKS.iter().enumerate() {
        let name = store.intern_name(&format!("k{at}")).ok_or("name")?;
        let head = push(store, ExportNode::Const(name, empty))?;
        let partial = apply_all(store, head, &[a; HELD])?;
        let applied = push(store, ExportNode::App(head, bound))?;
        let constant = push(store, ExportNode::Lam(ty, head))?;
        let eta = push(store, ExportNode::Lam(ty, applied))?;
        let mut spines = Vec::new();
        for callee in [None, Some(2), Some(3), Some(4), Some(5)] {
            let callee = match callee {
                Some(idx) => push(store, ExportNode::BVar(idx))?,
                None => head,
            };
            for width in 1..=WIDTH {
                let args = (0..width)
                    .map(|idx| {
                        let idx = u32::from(idx & 1 != 0);
                        push(store, ExportNode::BVar(idx))
                    })
                    .collect::<Made<Vec<_>>>()?;
                let spine = apply_all(store, callee, &args)?;
                spines.push(term_of(store, spine)?);
            }
        }
        made.push(Family {
            mask,
            head: term_of(store, head)?,
            partial: term_of(store, partial)?,
            lambdas: [term_of(store, constant)?, term_of(store, eta)?],
            spines,
        });
    }
    Ok(made)
}

fn check_family(core: &mut Core<'_>, family: &Family) -> Made<[usize; 2]> {
    let fail = |err| -> String { format!("{err:?}") };
    let top = Scope::empty();
    let head = core.eval(family.head, &top).map_err(fail)?;
    let partial = core.eval(family.partial, &top).map_err(fail)?;
    let [constant, eta] = family.lambdas.map(|term| core.eval(term, &top));
    let ty = core.infer(partial).map_err(fail)?;
    let inner = core.heap.local(1, ty).map_err(|e| format!("{e:?}"))?;
    let outer = core.heap.local(2, ty).map_err(|e| format!("{e:?}"))?;
    let values = [
        eta.map_err(fail)?,
        constant.map_err(fail)?,
        partial,
        head,
        outer,
        inner,
    ];
    let mut scope = top;
    for value in values {
        scope = core
            .heap
            .bind(&scope, value)
            .map_err(|e| format!("{e:?}"))?;
    }
    let mut seen = [0_usize; 2];
    for &spine in &family.spines {
        let found = core.eval(spine, &scope).map_err(fail)?;
        assert_eq!(general(core, spine, &scope), Ok(found), "{spine:?}");
        assert_eq!(core.heap.head(found), head);
        let arity = core.arity(found);
        for idx in 0..arity {
            let past = arity.wrapping_sub(idx).wrapping_sub(1);
            let arg: Val = core.heap.app_arg(found, past).ok_or("arg")?;
            let erased = core.heap.cell(arg) == Cell::Erased;
            assert_eq!(erased, bit_set(family.mask, idx), "{spine:?} at {idx}");
            let [kept, gone] = &mut seen;
            let count = if erased { gone } else { kept };
            *count = count.wrapping_add(1);
        }
        assert_eq!((core.depth, core.args.len()), (0, 0));
    }
    Ok(seen)
}

#[test]
fn short_spines_erase_exactly_the_masked_arguments_under_every_head() -> Made<()> {
    let script = Script::parse(&script()?)?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|e| format!("{e:?}"))?;
    session.run(&script).map_err(|e| format!("{e:?}"))?;
    let families = families(&mut session)?;
    let mut out = Err(String::from("not entered"));
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.set_erase(true);
            out = families
                .iter()
                .map(|family| check_family(core, family))
                .collect::<Made<Vec<_>>>();
            core.set_erase(false);
        })
        .map_err(|e| format!("{e:?}"))?;
    let (kept, gone) = out?.iter().fold((0_usize, 0_usize), |sum, seen| {
        (sum.0.wrapping_add(seen[0]), sum.1.wrapping_add(seen[1]))
    });
    assert!(kept > 500 && gone > 200, "{kept} kept, {gone} erased");
    Ok(())
}
