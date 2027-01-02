use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail};
use super::super::library::Library;
use super::super::source::Source;
use super::super::state::Core;
use super::super::term::{Node, TermId};
use super::{Cell, Heap, Reach, Scope, Shape, Spare, Val};
use crate::error::KernelError;
use crate::level::{LevelArena, LevelId, NameId};
use crate::limits::Limits;
use crate::nbe::model::script::{LIMITS, Made, Random, Script, Session, Setup, renewed};
use crate::nbe::{Switches, Tables};

const BASE: &str = "(axiom E () Type) (axiom P () (-> E Prop)) ";
const WIDTHS: [usize; 7] = [2, 13, 30, 31, 32, 33, 40];
const SLOTS: Switches = Switches(1 << 11);
const MODES: [Switches; 4] = [
    Switches::ALL,
    Switches::NONE,
    Switches(Switches::ALL.0 ^ SLOTS.0),
    SLOTS,
];
const NODES: u32 = 1 << 16;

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
    for switches in MODES {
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
        assert!(fits, "{sound} {switches:?} {verdict:?} {text}");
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

#[test]
fn every_simultaneous_local_is_told_apart_across_the_slot_limit() -> Made<()> {
    for count in [29, 30, 31, 32, 33, 64, 130] {
        let (open, arrows) = (telescope(count), repeated(count, |_| String::from("E")));
        let given = |swap: Option<(usize, usize)>| {
            repeated(count, |at| match swap {
                Some((from, to)) if at == from => format!("x{to}"),
                Some((from, to)) if at == to => format!("x{from}"),
                _ => format!("x{at}"),
            })
        };
        let (own, last) = (given(None), count.saturating_sub(1));
        for swap in [
            None,
            Some((0, last)),
            Some((0, 1)),
            Some((last.saturating_sub(1), last)),
            Some((1, 29.min(last))),
        ] {
            let other = given(swap.filter(|&(from, to)| from != to));
            let sound = own == other;
            for (left, right) in [
                (format!("(f {own})"), format!("(f {other})")),
                (
                    format!("(k (\\ (y E) (f {own})))"),
                    format!("(k (\\ (y E) (f {other})))"),
                ),
            ] {
                judge(
                    &format!(
                        "{BASE}(axiom f () (-> {arrows} E)) (axiom k () (-> (-> E E) E))
                         (thm t () (! {open} (h (P {left})) (P {right}))
                          (\\ {open} (h (P {left})) h))"
                    ),
                    sound,
                )?;
            }
            judge(
                &format!(
                    "{BASE}(axiom f () (-> {arrows} E)) (axiom F () (-> (-> {arrows} E) Prop))
                     (thm t () (-> (F f) (F (\\ {open} (f {other})))) (\\ (h (F f)) h))"
                ),
                sound,
            )?;
        }
    }
    Ok(())
}

#[test]
fn shadowed_binders_resolve_to_the_innermost_local() -> Made<()> {
    for (goal, sound) in [("y", true), ("x", false)] {
        judge(
            &format!(
                "{BASE}(thm t () (! (x E) (y E) (h (P y)) (P {goal}))
                  (\\ (x E) (x E) (h (P x)) h))"
            ),
            sound,
        )?;
        judge(
            &format!(
                "{BASE}(axiom F () (-> (-> E E E) Prop))
                 (thm t () (-> (F (\\ (x E) (x E) x)) (F (\\ (x E) (y E) {goal})))
                  (\\ (h (F (\\ (x E) (x E) x))) h))"
            ),
            sound,
        )?;
    }
    Ok(())
}

#[test]
fn inferred_body_types_follow_the_argument_they_are_applied_to() -> Made<()> {
    for (given, goal) in [("a", "a"), ("a", "b"), ("b", "a"), ("x", "x"), ("x", "y")] {
        for function in [
            "(\\ (z E) (p z))",
            "(\\ (z E) ((\\ (w E) (p w)) z))",
            "(let q (! (z E) (P z)) (\\ (z E) (p z)) q)",
        ] {
            judge(
                &format!(
                    "{BASE}(axiom a () E) (axiom b () E) (axiom p () (! (z E) (P z)))
                     (thm t () (! (x E) (y E) (P {goal})) (\\ (x E) (y E) ({function} {given})))"
                ),
                given == goal,
            )?;
        }
    }
    Ok(())
}

fn cliffs(script: &Script, switches: Switches) -> Made<[u32; 3]> {
    let adjusts: [fn(&mut Limits, u32); 3] = [
        |limits, most| limits.max_steps = u64::from(most),
        |limits, most| limits.max_depth = most,
        |limits, most| limits.max_nodes = most,
    ];
    let mut found = [0; 3];
    for (adjust, (most, least)) in adjusts
        .iter()
        .zip([1 << 16, 400, 1 << 18].iter().zip(&mut found))
    {
        let (mut low, mut high) = (0_u32, *most);
        while low < high {
            let middle = low.midpoint(high);
            let mut limits = LIMITS;
            adjust(&mut limits, middle);
            let setup = Setup {
                switches,
                limits,
                ..Setup::PLAIN
            };
            match renewed(script, setup) {
                Ok(()) => high = middle,
                Err(
                    KernelError::StepLimitExceeded
                    | KernelError::DepthLimitExceeded
                    | KernelError::ArenaExhausted,
                ) => low = middle.saturating_add(1),
                Err(error) => return Err(format!("{error:?}")),
            }
        }
        assert!(low < *most, "{switches:?} {low}");
        *least = low;
    }
    Ok(found)
}

#[test]
fn reused_slots_never_raise_a_budget_cliff() -> Made<()> {
    let mut lowered = 0_u32;
    for count in [1, 3, 12, 31, 40] {
        let open = telescope(count);
        let fields = repeated(count, |at| format!("x{at}"));
        let makers = repeated(8, |at| {
            format!("(def d{at} () (! {open} D) (\\ {open} (D.mk {fields})))")
        });
        let proofs = repeated(8, |at| {
            format!("(thm t{at} () (! {open} (h (P x0)) (P x0)) (\\ {open} (h (P x0)) h))")
        });
        let family = format!(
            "(data D () 0 0 0 - Type ((D.mk {count} (! {open} D)))
              ((D.rec (u) n 1 1 ((m (-> D (S u))) (i (! {open} (m (D.mk {fields})))))
                (! (t D) (m t)) ((D.mk {count} (\\ {open} (i {fields})))))))"
        );
        let nested =
            (0..count.saturating_mul(4)).fold(String::from("y"), |own, _| format!("(q {own})"));
        let alone = format!(
            "(axiom F () Type) (axiom q () (-> F F)) (axiom R () (-> E F Prop)) (axiom T () (-> F Prop))
             (thm a () (! (x E) (y F) (h (R x {nested})) (R x {nested}))
              (\\ (x E) (y F) (h (R x {nested})) h))
             (thm b () (! (y F) (h (T {nested})) (T {nested})) (\\ (y F) (h (T {nested})) h))"
        );
        for text in [
            format!("{BASE}{alone}"),
            format!("{BASE}{family} {makers}"),
            format!("{BASE}{proofs}"),
            format!("{BASE}{family} {makers} {proofs}"),
        ] {
            let script = Script::parse(&text)?;
            let slots = cliffs(&script, Switches::ALL)?;
            let plain = cliffs(&script, Switches(Switches::ALL.0 ^ SLOTS.0))?;
            for (own, other) in slots.into_iter().zip(plain) {
                assert!(own <= other, "{count} {slots:?} {plain:?} {text}");
                lowered += u32::from(own < other);
            }
        }
    }
    assert!(lowered > 0);
    Ok(())
}

#[test]
fn each_replay_core_drops_the_next_removable_switch() -> Result<(), Code> {
    let tables = Tables::new(Limits::DEFAULT, 1);
    let library = Library::new(Vec::new());
    for switches in MODES {
        let core = Core::new(&tables, &library, Limits::DEFAULT, switches, true, None);
        let mut again = core.afresh();
        let first = [13, 12, 11].into_iter().find(|&bit| switches.has(bit));
        for bit in 0..14 {
            let left = switches.has(bit) && Some(bit) != first;
            assert_eq!(again.caches.enabled(bit), left, "{bit}");
        }
        again = again.afresh().afresh();
        assert!([11, 12, 13].iter().all(|&bit| !again.caches.enabled(bit)));
        for core in [&mut again, &mut core.afresh().afresh().afresh()] {
            let ty = core.sort(core.levels.zero())?;
            let local = core.open_with(&[], ty)?;
            assert!(core.heap.level(local).is_unique(), "{switches:?}");
        }
    }
    Ok(())
}

#[derive(Clone)]
enum Tree {
    Var(usize),
    Pair(Box<[Self; 2]>),
    Bind(Box<Self>),
}

impl Tree {
    fn drawn(random: &mut Random, open: usize, fuel: usize) -> Self {
        match random.below(5) {
            _ if fuel == 0 => Self::Var(random.below(open)),
            0 => Self::Var(random.below(open)),
            1 | 2 => {
                let fuel = fuel.saturating_sub(1).min(4);
                Self::Pair(Box::new([0; 2].map(|_| Self::drawn(random, open, fuel))))
            }
            _ => {
                let inner = Self::drawn(random, open.saturating_add(1), fuel.saturating_sub(1));
                Self::Bind(Box::new(inner))
            }
        }
    }

    fn leaves(&self) -> usize {
        match self {
            Self::Var(_) => 1,
            Self::Pair(both) => both.iter().map(Self::leaves).sum(),
            Self::Bind(inner) => inner.leaves(),
        }
    }

    fn moved(&mut self, open: usize, at: &mut usize, by: usize) {
        match self {
            Self::Var(var) => {
                if *at == 0 {
                    *var = var.saturating_add(by).checked_rem(open).unwrap_or(0);
                }
                *at = at.wrapping_sub(1);
            }
            Self::Pair(both) => both.iter_mut().for_each(|own| own.moved(open, at, by)),
            Self::Bind(inner) => inner.moved(open.saturating_add(1), at, by),
        }
    }

    fn text(&self, open: usize, bound: &str) -> String {
        match self {
            Self::Var(var) => {
                if *var < CONTEXT {
                    format!("x{var}")
                } else {
                    format!("{bound}{var}")
                }
            }
            Self::Pair(both) => {
                let [left, right] = both.each_ref().map(|own| own.text(open, bound));
                format!("(g {left} {right})")
            }
            Self::Bind(inner) => {
                let body = inner.text(open.saturating_add(1), bound);
                format!("(k (\\ ({bound}{open} E) {body}))")
            }
        }
    }
}

const CONTEXT: usize = 3;

#[test]
fn random_nested_functions_match_exactly_when_their_variables_do() -> Made<()> {
    let open = telescope(CONTEXT);
    let (mut same, mut apart, mut deep) = (0_u32, 0_u32, 0_u32);
    for seed in 0..240 {
        let mut random = Random::new(seed);
        let fuel = if seed % 4 == 0 { 60 } else { 7 };
        let mut own = Tree::drawn(&mut random, CONTEXT, fuel);
        if seed % 4 == 0 {
            for at in 0..34 {
                let var = Tree::Var(CONTEXT.saturating_add(33).saturating_sub(at));
                own = Tree::Pair(Box::new([var, own]));
            }
            for _ in 0..34 {
                own = Tree::Bind(Box::new(own));
            }
            deep += 1;
        }
        let mut other = own.clone();
        let moved = random.below(3) != 0;
        if moved {
            let mut at = random.below(own.leaves());
            other.moved(CONTEXT, &mut at, 1);
        }
        let (left, right) = (own.text(CONTEXT, "b"), other.text(CONTEXT, "c"));
        let axioms = "(axiom g () (-> E E E)) (axiom k () (-> (-> E E) E))
            (axiom p () (! (x E) (P x)))";
        for body in [
            format!("(! {open} (h (P {left})) (P {right})) (\\ {open} (h (P {left})) h)"),
            format!("(! {open} (P {right})) (\\ {open} ((\\ (x E) (p x)) {left}))"),
        ] {
            judge(&format!("{BASE}{axioms} (thm t () {body})"), !moved)?;
        }
        *(if moved { &mut apart } else { &mut same }) += 1;
    }
    assert!(same > 50 && apart > 100 && deep > 50, "{same} {apart}");
    Ok(())
}

type Free = BTreeMap<u32, BTreeSet<u32>>;

fn union(free: &Free, values: &[Val]) -> BTreeSet<u32> {
    let sets = values.iter().filter_map(|at| free.get(&at.0));
    sets.flatten().copied().collect()
}

fn usage(heap: &mut Heap<'_>, levels: &LevelArena, uses: &[u32]) -> Result<TermId, Code> {
    let name = NameId(0);
    let mut term = heap.terms.make(levels, Node::Const { name, levels: 0 })?;
    for &idx in uses {
        let variable = heap.terms.make(levels, Node::BVar(idx))?;
        term = heap.terms.app(term, variable)?;
    }
    Ok(term)
}

fn grown(
    heap: &mut Heap<'_>,
    random: &mut Random,
    values: &[Val],
    free: &Free,
) -> Result<(Val, BTreeSet<u32>), Code> {
    let drawn = |random: &mut Random, most: usize| -> Vec<Val> {
        (0..=random.below(most))
            .filter_map(|_| values.get(random.below(values.len())).copied())
            .collect()
    };
    let base = *values
        .get(random.below(values.len()))
        .ok_or(Fail::Invalid)?;
    Ok(match random.below(6) {
        0 | 1 => {
            let wide = random.below(4) == 0;
            let near = drawn(random, if wide { 120 } else { 6 });
            let used = near
                .iter()
                .map(|&at| heap.level(at))
                .fold(heap.level(base), Reach::max);
            let local = heap.fresh(used, base)?;
            let taken = union(free, &[near.as_slice(), &[base]].concat());
            assert!(!taken.contains(&local.0), "{local:?} {taken:?}");
            assert!(used.misses(heap.mark(local)));
            for &at in &taken {
                assert_ne!(heap.mark(Val(at)), heap.mark(local), "{at} {local:?}");
            }
            let mut own = union(free, &[base]);
            own.insert(local.0);
            (local, own)
        }
        2 => {
            let args = drawn(random, 4);
            let set = union(free, &[args.as_slice(), &[base]].concat());
            (heap.apply(base, &args)?, set)
        }
        3 | 4 => {
            let levels = LevelArena::new();
            let deep = random.below(8) == 0;
            let held = drawn(random, if deep { 140 } else { 36 });
            let linked = random.below(2) == 0;
            let mut scope = Scope::empty();
            for &value in held.iter().rev() {
                scope = if linked {
                    heap.deepen(&scope, value)?
                } else {
                    heap.bind(&scope, value)?
                };
            }
            let uses: Vec<usize> = (0..=random.below(5))
                .map(|_| random.below(held.len()))
                .collect();
            let wanted: Vec<u32> = uses
                .iter()
                .filter_map(|&at| u32::try_from(at).ok())
                .collect();
            let term = usage(heap, &levels, &wanted)?;
            let shape = [Shape::Lam, Shape::Pi, Shape::Thunk];
            let shape = shape.get(random.below(3)).copied().unwrap_or(Shape::Lam);
            let reach = heap.reach(term, &scope)?;
            let made = heap.close(shape, term, &scope)?;
            assert!(reach.within(heap.level(made)));
            if linked {
                assert_eq!(reach, heap.level(made));
            }
            let taken: Vec<Val> = uses
                .iter()
                .filter_map(|&at| held.get(at).copied())
                .collect();
            (made, union(free, &taken))
        }
        _ => {
            let (name, idx, value) = (NameId(0), 0, base);
            let cell = if random.below(2) == 0 {
                Cell::PiOf(base)
            } else {
                Cell::Proj { name, idx, value }
            };
            (heap.make(cell)?, union(free, &[base]))
        }
    })
}

#[test]
fn replay_invariant_fresh_locals_are_absent_from_every_captured_value() -> Result<(), Code> {
    let (mut slotted, mut unique, mut reused, mut skipped) = (0_u32, 0_u32, 0_u32, 0_u32);
    for seed in 0..160 {
        for slots in [true, false] {
            let mut random = Random::new(seed);
            let source = Source::new(NODES);
            let modes = [true, true, slots];
            let mut heap = Heap::over(&source, NODES, modes, Spare::default());
            let (mut values, mut free) = (Vec::new(), Free::new());
            for level in 0..3 {
                let sort = heap.make(Cell::Sort(LevelId(level)))?;
                free.insert(sort.0, BTreeSet::new());
                values.push(sort);
            }
            for _ in 0..260 {
                let (made, mut set) = grown(&mut heap, &mut random, &values, &free)?;
                if let Some(old) = free.get(&made.0) {
                    reused += u32::from(matches!(heap.cell(made), Cell::Local { .. }));
                    set.extend(old);
                }
                if let Cell::Local { level, .. } = heap.cell(made) {
                    let apart = level >= Reach::UNIQUE.word();
                    assert!(slots || apart);
                    unique += u32::from(slots && apart);
                    slotted += u32::from(!apart);
                }
                let level = heap.level(made);
                for &at in &set {
                    assert!(!level.misses(heap.mark(Val(at))), "{seed} {made:?} {at}");
                }
                free.insert(made.0, set);
                values.push(made);
                let pick = |random: &mut Random| {
                    let at = random.below(values.len());
                    values.get(at).copied().unwrap_or(made)
                };
                let (left, right) = (pick(&mut random), pick(&mut random));
                let (own, other) = (union(&free, &[left]), union(&free, &[right]));
                if heap.level(left).within(heap.level(right)) {
                    let opened = heap.fresh(heap.level(right), Val(1))?;
                    assert!(!own.contains(&opened.0), "{seed} {left:?} {right:?}");
                    free.entry(opened.0)
                        .or_insert_with(|| BTreeSet::from([opened.0]));
                }
                let wanted = other
                    .iter()
                    .map(|&at| heap.mark(Val(at)))
                    .fold(Reach::VOID, Reach::either);
                if heap.level(left).misses(wanted) {
                    assert!(own.is_disjoint(&other), "{seed} {left:?} {right:?}");
                    skipped += u32::from(!own.is_empty() && !other.is_empty());
                }
            }
        }
    }
    assert!(
        slotted > 1_000 && unique > 100 && reused > 500 && skipped > 200,
        "{slotted} {unique} {reused} {skipped}"
    );
    Ok(())
}

#[test]
fn replay_invariant_simultaneous_locals_fall_back_to_unique_numbers() -> Result<(), Code> {
    for slots in [true, false] {
        for sort in 0..40 {
            let source = Source::new(NODES);
            let mut heap = Heap::over(&source, NODES, [true, true, slots], Spare::default());
            let mut ty = Val::NONE;
            for level in 0..=sort {
                ty = heap.make(Cell::Sort(LevelId(level)))?;
            }
            let (mut used, mut seen) = (Reach::EMPTY, BTreeSet::new());
            let (mut numbers, mut whole) = (Vec::new(), ty);
            for count in 0..100_u32 {
                let local = heap.fresh(used, ty)?;
                let Cell::Local { level, ty: own } = heap.cell(local) else {
                    return Err(Fail::Invalid.into());
                };
                assert_eq!(own, ty);
                assert!(seen.insert(local.0), "{count} {local:?}");
                assert!(used.misses(heap.mark(local)), "{count} {used:?}");
                assert_eq!(heap.fresh(used, ty)?, local);
                assert_eq!(heap.fresh(Reach::EMPTY, local), Err(Fail::Invalid.into()));
                used = used.max(heap.level(local));
                whole = heap.app(whole, local)?;
                for &at in &seen {
                    let mark = heap.mark(Val(at));
                    assert!(!heap.level(whole).misses(mark), "{count} {at}");
                    assert!(!heap.level(whole).misses(mark.either(Reach::VOID)));
                    assert!(!mark.misses(mark.either(heap.mark(local))));
                    assert!(!heap.mark(local).misses(mark.either(heap.mark(local))));
                }
                if level >= Reach::UNIQUE.word() {
                    numbers.push(level);
                }
            }
            let small = if slots { 30 } else { 0 };
            assert_eq!(numbers.len(), 100_usize.saturating_sub(small));
            let wanted: Vec<u32> = (Reach::UNIQUE.word()..).take(numbers.len()).collect();
            assert_eq!(numbers, wanted);
            assert_eq!(heap.fresh(Reach::VOID, ty), Err(Fail::Nodes.into()));
        }
    }
    Ok(())
}

#[test]
fn replay_invariant_inductive_tokens_are_unique_beside_reused_slots() -> Result<(), Code> {
    let tables = Tables::new(Limits::DEFAULT, 1);
    let library = Library::new(Vec::new());
    for switches in MODES {
        let mut core = Core::new(&tables, &library, Limits::DEFAULT, switches, true, None);
        let sort = core.make(Node::Sort(core.levels.zero()))?;
        let ty = core.sort(core.levels.zero())?;
        let mut tokens = BTreeSet::new();
        for count in 0..70_usize {
            let token = core.var_val(sort, ty)?;
            let Node::FVar { id, level } = core.node(token) else {
                return Err(Fail::Invalid.into());
            };
            assert!(tokens.insert(id), "{count}");
            assert_eq!(level, core.heap.level(Val(id)));
            assert!(Reach::UNIQUE.misses(level));
            let beside = core.open_with(&[], ty)?;
            let under = core.open_with(&[Val(id)], ty)?;
            assert!(!tokens.contains(&under.0), "{count}");
            let merged = switches.has(8) && !switches.has(11);
            assert_eq!(tokens.contains(&beside.0), merged, "{count}");
        }
    }
    Ok(())
}
