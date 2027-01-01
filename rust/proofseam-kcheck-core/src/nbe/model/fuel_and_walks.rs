use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};

use super::super::conv::ALIGN_BUDGET;
use super::super::fail::{Code, Fail};
use super::super::state::{Core, Mode, STRIDE_BITS, Switches};
use super::super::term::Node;
use super::super::value::{Cell, FLAT_APP_LIMIT, Reach, Scope, Val};
use super::super::words::Word;
use super::script::{Made, Random, Script, Session, Setup, Verdict};
use super::tapes::FAMILIES;
use super::{STYLES, agreed, count, library, opened, setups, without};
use crate::check::KernelError;
use crate::level::{LevelId, NameId};

fn filled(core: &mut Core<'_>, random: &mut Random) -> Result<bool, Code> {
    let nat = core.named(Word::Nat)?;
    let name = core.word(Word::Eq);
    let mut found = Vec::new();
    let mut level = core.levels.zero();
    let mut rooted = false;
    for _ in 0..=random.below(5) {
        for _ in 0..random.below(3) {
            level = core.levels.succ(level).ok_or(Fail::Nodes)?;
        }
        let levels = core.heap.terms.level_list(&[level])?;
        found.push(core.heap.make(Cell::Const { name, levels })?);
    }
    for &at in &found {
        for step in 0..random.below(5) {
            let ty = core.infer(at)?;
            rooted = true;
            match step {
                0 => core.whnf(ty, Mode::Full).map(|_| ())?,
                1 => core.infer(ty).map(|_| ())?,
                2 => core.quote(ty).map(|_| ())?,
                3 => {
                    if let Some(constant) = core.constant(name) {
                        core.imported(constant.ty).map(|_| ())?;
                    }
                }
                _ => assert!(!core.conv(at, nat)?),
            }
        }
    }
    Ok(rooted)
}

#[test]
fn clearing_the_heap_empties_every_cache_whatever_filled_it() -> Made<()> {
    let mut session = opened(&library(STYLES[0])?)?;
    let work = |core: &mut Core<'_>| {
        let mut used = 0_usize;
        for seed in 0..400 {
            let mut random = Random::new(seed);
            core.steps = 0;
            let mut rooted = false;
            let pending = random.below(2) == 0;
            for before in [true, false] {
                if before || random.below(3) != 0 {
                    let found = filled(core, &mut random);
                    assert!(found.is_ok(), "{seed} {found:?}");
                    rooted |= found == Ok(true);
                }
                if before && pending {
                    core.caches.begin_pending();
                }
            }
            let held: usize = core.caches.held().iter().sum();
            assert_eq!(core.heap.root_parts(1).is_some(), rooted, "{seed}");
            assert!(held > 0 || !rooted, "{seed}");
            used += usize::from(rooted);
            core.reset();
            for ended in [false, true] {
                if ended && pending {
                    core.caches.end_pending();
                }
                assert_eq!(core.caches.held().iter().sum::<usize>(), 0, "{seed}");
                assert_eq!(core.quote_map.held(), 0, "{seed}");
                assert_eq!(core.import_cache.held(), 0, "{seed}");
                assert_eq!(core.heap.root_parts(1), None);
            }
        }
        assert!(used > 200, "{used}");
    };
    let own = &mut session.own.store;
    let result = session.checker.inside(own, work);
    result.map_err(|err| format!("{err:?}"))
}

#[test]
fn handles_are_stored_exactly_when_their_table_has_them() -> Made<()> {
    let mut session = opened(&library(STYLES[0])?)?;
    let work = |core: &mut Core<'_>| {
        let invalid = Code::from(Fail::Invalid);
        let (mut kept, mut refused) = (0, 0);
        for seed in 0..2_000 {
            let mut random = Random::new(seed);
            core.steps = 0;
            let sizes = [
                core.levels.len(),
                core.library.params_len(),
                core.heap.size(),
                core.heap.size(),
            ];
            let kind = random.below(sizes.len());
            let len = sizes.get(kind).copied().unwrap_or(0);
            let past = random.below(3) != 0;
            let id = match (past, random.below(2)) {
                (false, _) => u32::try_from(random.below(len)).unwrap_or(0),
                (true, 0) => u32::try_from(len + random.below(1 << 20)).unwrap_or(0),
                _ => u32::MAX - u32::try_from(random.below(1 << 20)).unwrap_or(0),
            };
            let (level, size) = (Reach::UNIQUE, core.heap.size());
            let cell = core.heap.cell(Val(id));
            let (found, known) = match kind {
                0 => (core.sort(LevelId(id)).map(|_| ()), !past),
                1 => (core.root(id, 0).map(|_| ()), !past),
                2 => {
                    let term = core.make(Node::FVar { id, level });
                    let found = term.and_then(|term| core.eval(term, &Scope::empty()));
                    (found.map(|_| ()), matches!(cell, Cell::Local { .. }))
                }
                _ => {
                    if cell != Cell::Void {
                        continue;
                    }
                    assert_eq!(core.whnf(Val(id), Mode::Full), Err(invalid));
                    (core.infer(Val(id)).map(|_| ()), false)
                }
            };
            assert_eq!(found, if known { Ok(()) } else { Err(invalid) }, "{seed}");
            if !known && kind < 2 {
                assert_eq!(core.heap.size(), size, "{seed}");
            }
            count(if known { &mut kept } else { &mut refused });
        }
        assert!(kept > 200 && refused > 800, "{kept} {refused}");
    };
    let own = &mut session.own.store;
    let result = session.checker.inside(own, work);
    result.map_err(|err| format!("{err:?}"))
}

#[test]
fn a_failed_checker_stays_failed() -> Made<()> {
    let base = library(STYLES[0])?;
    for item in 0..base.items.len() {
        let mut script = base.clone();
        script.items.truncate(item);
        let mut session = opened(&script)?;
        let next = base.items.get(item).cloned().unwrap_or_default();
        let twice = [next.as_slice(), &next].concat();
        assert!(session.admit(&twice).is_err());
        assert_eq!(session.admit(&next), Err(KernelError::InvalidExpr));
    }
    Ok(())
}

#[test]
fn deep_lambdas_in_empty_and_nested_scopes_agree_with_the_tree_checker() -> Made<()> {
    let all = setups();
    for depth in [130_usize, 160] {
        for nested in [false, true] {
            for broken in [false, true] {
                let mut ty = format!("#{depth}");
                let mut body = if broken {
                    format!("#{depth}")
                } else {
                    String::from("#0")
                };
                for idx in (0..depth).rev() {
                    ty = format!("(! (_ #{idx}) {ty})");
                    body = format!("(\\ (_ #{idx}) {body})");
                }
                ty = format!("(! (_ Prop) {ty})");
                body = format!("(\\ (_ Prop) {body})");
                let text = if nested {
                    format!(
                        "(def deepTy () Prop {ty})\n(def deep () (! (_ Prop) (_ Prop) (_ Prop) (_ Prop) deepTy) (\\ (_ Prop) (_ Prop) (_ Prop) (_ Prop) {body}))\n"
                    )
                } else {
                    format!("(def deep () {ty} {body})\n")
                };
                let script = Script::parse(&text)?;
                let found = agreed("deep_lambda", &script, &all)?;
                let expected = if broken {
                    Verdict::Reject
                } else {
                    Verdict::Accept
                };
                assert_eq!(
                    found, expected,
                    "depth={depth} nested={nested} broken={broken}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn work_on_an_application_costs_a_step_for_each_argument() -> Made<()> {
    let mut session = opened(&library(STYLES[0])?)?;
    session
        .checker
        .inside(&mut session.own.store, |c| {
            for count in [1_usize, 2, 3, 7, 64, 1_000, 20_000] {
                let ty = c.named(Word::Nat).unwrap_or(Val::NONE);
                let [h, o] = [0, 1].map(|l| c.heap.local(l, ty).unwrap_or(Val::NONE));
                let at = c.heap.apply(h, &vec![o; count]).unwrap_or(Val::NONE);
                let (least, before) = (u64::try_from(count).unwrap_or(u64::MAX), c.heap.size());
                c.steps = 0;
                let ok = c
                    .applied(at, o)
                    .is_ok_and(|v| c.arity(v) == count.saturating_add(1));
                assert!(
                    ok && if count <= FLAT_APP_LIMIT {
                        c.steps >= least
                    } else {
                        c.steps == 0 && c.heap.size().saturating_sub(before) <= 1
                    }
                );
                c.steps = 0;
                assert!(
                    c.run(at, c.args.len(), Mode::Full, None)
                        .is_ok_and(|n| n.value() == at)
                        && c.steps >= least
                );
                c.steps = 0;
                assert!(c.quote(at).is_ok() && c.steps >= least);
            }
        })
        .map_err(|err| format!("{err:?}"))
}

#[derive(Clone, Copy, Debug)]
enum Walk {
    Evaluate,
    Extend,
    Infer,
    Check,
    Fit,
    SharedPrefix,
    SkippedPrefix,
    Unfold,
    StructEta,
    RecursorEta,
    Descend,
    Pick,
    Search,
    Family,
}

const WALKS: [Walk; 14] = [
    Walk::Evaluate,
    Walk::Extend,
    Walk::Infer,
    Walk::Check,
    Walk::Fit,
    Walk::SharedPrefix,
    Walk::SkippedPrefix,
    Walk::Unfold,
    Walk::StructEta,
    Walk::RecursorEta,
    Walk::Descend,
    Walk::Pick,
    Walk::Search,
    Walk::Family,
];

fn wide(count: usize) -> Made<Script> {
    let many = |text: &str| format!("{text} ").repeat(count);
    let numbered = |make: &dyn Fn(usize) -> String| (0..count).map(make).collect::<String>();
    let fields = numbered(&|at| format!("(x{at} N) "));
    let names = numbered(&|at| format!("x{at} "));
    Script::parse(&format!(
        "(axiom N () Type) (axiom o () N) (axiom P () (-> N Prop)) (axiom Q () Prop)
        (axiom c () (-> {ns} N)) (def d () (-> {ns} N) c) (axiom q () (-> {qs} N))
        (def w () (-> N N) (\\ (x N) (c {xs})))
        (data T () 0 0 0 - Type ((T.mk {count} (-> {ns} T)))
          ((T.rec (u) n 1 1 ((m (-> T (S u))) (f (! {fields} (m (T.mk {names}))))) (! (t T) (m t))
            ((T.mk {count} (\\ {fields} (f {names})))))))
        (def e () (-> N T) (\\ (x N) (T.mk {xs})))
        (data K () {count} 1 0 - (! {fields} (z N) Prop) ((K.mk 0 (! {fields} (K {names} o))))
          ((K.rec (u) k 1 1 ({fields} (m (! (z N) (h (K {names} z)) (S u))) (f (m o (K.mk {names}))))
            (! (z N) (h (K {names} z)) (m z h)) ((K.mk 0 f)))))",
        ns = many("N"),
        qs = many("Q"),
        xs = many("x"),
    ))
}

struct Spine {
    ty: Val,
    head: Val,
    locals: [Val; 3],
    args: Vec<Val>,
    whole: Val,
    function: super::super::term::TermId,
    arg: super::super::term::TermId,
}

fn named(core: &Core<'_>, text: &str) -> Result<NameId, Code> {
    core.names
        .lookup(text)
        .ok_or_else(|| Code::from(Fail::Invalid))
}

fn constant(core: &mut Core<'_>, text: &str) -> Result<Val, Code> {
    let name = named(core, text)?;
    core.heap.make(Cell::Const { name, levels: 0 })
}

fn spine(core: &mut Core<'_>, count: usize) -> Result<Spine, Code> {
    let ty = constant(core, "N")?;
    let domain = core.quote(ty)?;
    let mut arrows = domain;
    for _ in 0..=count {
        arrows = core.make(Node::Pi(domain, arrows))?;
    }
    let arrows = core.open_term(arrows)?;
    let head = core.heap.local(0, arrows)?;
    let [first, second, third] = [1, 2, 3].map(|level| core.heap.local(level, ty));
    let locals = [first?, second?, third?];
    let args = vec![locals[0]; count];
    Ok(Spine {
        ty,
        head,
        locals,
        whole: core.heap.apply(head, &args)?,
        args,
        function: core.make(Node::BVar(1))?,
        arg: core.make(Node::BVar(0))?,
    })
}

fn typed(core: &mut Core<'_>, left: Val, right: Val) -> Result<(Val, Val), Code> {
    core.infer(left)?;
    core.infer(right)?;
    Ok((left, right))
}

fn fitting(core: &mut Core<'_>, own: &Spine) -> Result<(Val, Val), Code> {
    let (family, last) = (constant(core, "P")?, constant(core, "o")?);
    let subject = core.heap.app(own.whole, last)?;
    let claim = core.heap.app(family, subject)?;
    let proof = core.heap.local(4, claim)?;
    let (family, last, result) = (core.quote(family)?, core.quote(last)?, core.quote(own.ty)?);
    let subject = core.heap.terms.app(own.arg, last)?;
    let claim = core.heap.terms.app(family, subject)?;
    let arrow = core.make(Node::Pi(claim, result))?;
    let scope = core.heap.bind(&Scope::empty(), own.whole)?;
    let arrow = core.eval(arrow, &scope)?;
    Ok((core.heap.local(5, arrow)?, proof))
}

fn expanded(core: &mut Core<'_>, own: &Spine, recursor: bool) -> Result<(Val, Val), Code> {
    let ty = constant(core, "T")?;
    let subject = core.heap.local(8, ty)?;
    if recursor {
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        let levels = core.heap.terms.level_list(&[one])?;
        let name = named(core, "T.rec")?;
        let head = core.heap.make(Cell::Const { name, levels })?;
        let args = [subject, own.head, own.locals[1]];
        return Ok((core.heap.apply(head, &args)?, subject));
    }
    let (name, maker) = (named(core, "T")?, constant(core, "T.mk")?);
    let mut fields = Vec::new();
    for idx in (0..own.args.len()).rev() {
        let idx = u32::try_from(idx).map_err(|_| Fail::Nodes)?;
        fields.push(core.projection(name, idx, subject)?);
    }
    let built = core.heap.apply(maker, &fields)?;
    typed(core, built, subject)
}

fn goal(core: &mut Core<'_>, walk: Walk, own: &Spine) -> Result<(Val, Val), Code> {
    let [first, second, third] = own.locals;
    Ok(match walk {
        Walk::Evaluate | Walk::Extend | Walk::Check => (own.head, first),
        Walk::Infer => {
            let head = constant(core, "c")?;
            core.infer(head)?;
            (core.heap.apply(head, &own.args)?, first)
        }
        Walk::Fit => fitting(core, own)?,
        Walk::SharedPrefix => {
            let left = core.heap.app(own.whole, second)?;
            let right = core.heap.app(own.whole, third)?;
            let key = super::super::table::pair(second.0, third.0);
            core.caches.conv.set(key, 1);
            typed(core, left, right)?
        }
        Walk::SkippedPrefix => {
            let (head, claim) = (constant(core, "q")?, constant(core, "Q")?);
            let proofs = [core.heap.local(6, claim)?, core.heap.local(7, claim)?];
            let [left, right] = proofs.map(|proof| vec![proof; own.args.len()]);
            let left = core.heap.apply(head, &left)?;
            let right = core.heap.apply(head, &right)?;
            typed(core, left, right)?
        }
        Walk::Unfold => {
            let (defined, head) = (constant(core, "d")?, constant(core, "c")?);
            let left = core.heap.apply(defined, &own.args)?;
            let right = core.heap.apply(head, &own.args)?;
            typed(core, left, right)?
        }
        Walk::StructEta | Walk::RecursorEta => {
            expanded(core, own, matches!(walk, Walk::RecursorEta))?
        }
        Walk::Descend => {
            let head = constant(core, "w")?;
            (core.heap.app(head, first)?, first)
        }
        Walk::Search => {
            let head = constant(core, "d")?;
            (core.heap.apply(head, &own.args)?, third)
        }
        Walk::Family => {
            let (head, last) = (constant(core, "K")?, constant(core, "o")?);
            let whole = [&[last], own.args.as_slice()].concat();
            let claim = core.heap.apply(head, &whole)?;
            (core.heap.local(4, claim)?, first)
        }
        Walk::Pick => {
            let head = constant(core, "e")?;
            let subject = core.heap.app(head, first)?;
            let name = named(core, "T")?;
            (core.projection(name, 0, subject)?, first)
        }
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Walked {
    found: Result<(), Code>,
    steps: u64,
    built: usize,
}

fn walked(
    core: &mut Core<'_>,
    walk: Walk,
    count: usize,
    budget: Option<u64>,
) -> Result<Walked, Code> {
    (core.steps, core.ceiling) = (0, core.limits.max_steps);
    core.reset();
    let own = spine(core, count)?;
    let (left, right) = goal(core, walk, &own)?;
    let times = if matches!(walk, Walk::Fit) { 1 } else { count };
    let mut term = own.function;
    for _ in 0..times {
        term = core.heap.terms.app(term, own.arg)?;
    }
    let outer = core.heap.bind(&Scope::empty(), left)?;
    let scope = core.heap.bind(&outer, right)?;
    let look = core.look(left)?;
    let size = core.heap.size();
    (core.steps, core.ceiling) = (0, budget.unwrap_or(core.limits.max_steps));
    let found = match walk {
        Walk::Evaluate => core.eval(term, &scope).map(|found| found == own.whole),
        Walk::Extend => core
            .applied(own.whole, right)
            .map(|f| core.arity(f) == count.saturating_add(1)),
        Walk::Infer => core.infer(left).map(|found| found == own.ty),
        Walk::Check | Walk::Fit => core.check(term, &scope, false).map(|_| true),
        Walk::RecursorEta | Walk::Descend => {
            core.whnf(left, Mode::Full).map(|f| core.arity(f) == count)
        }
        Walk::Pick => core.whnf(left, Mode::Full).map(|found| found == right),
        Walk::Search => core.returns(left, &look, right).map(|found| !found),
        Walk::Family => core.k_applies(left, named(core, "K")?, named(core, "K.mk")?, count),
        _ => core.conv(left, right),
    };
    Ok(Walked {
        found: found.map(|right| assert!(right, "{walk:?} {count}")),
        steps: core.steps,
        built: core.heap.size().saturating_sub(size),
    })
}

#[test]
fn no_path_walks_arguments_it_has_not_paid_for() -> Made<()> {
    for count in [8_usize, 9, 63, 64, 120] {
        let mut session = opened(&wide(count)?)?;
        session
            .checker
            .inside(&mut session.own.store, |core| {
                let least = u64::try_from(count.wrapping_shr(STRIDE_BITS)).unwrap_or(u64::MAX);
                for walk in WALKS {
                    let free = walked(core, walk, count, None);
                    if matches!(walk, Walk::Extend) && count > FLAT_APP_LIMIT {
                        assert!(
                            free.is_ok_and(|f| f.found.is_ok() && f.steps == 0 && f.built <= 1)
                        );
                        continue;
                    }
                    let whole = free.map_or(0, |f| f.steps);
                    let floor = if matches!(walk, Walk::Fit) && count >= FLAT_APP_LIMIT {
                        1
                    } else {
                        least
                    };
                    assert!(
                        free.is_ok_and(|f| f.found.is_ok()) && whole >= floor,
                        "{walk:?} {count}"
                    );
                    assert_eq!(walked(core, walk, count, Some(whole)), free);
                    for b in (0..floor).chain([whole >> 1, whole - 1]) {
                        let (r, cap) = (
                            walked(core, walk, count, Some(b)),
                            usize::try_from(b + 1).unwrap_or(0) << STRIDE_BITS,
                        );
                        assert!(r.is_ok_and(|r| r.found == Err(Code::BUDGET)
                            && r.built <= cap
                            && (!matches!(walk, Walk::Search) || r.steps == b + 1)));
                    }
                }
                (core.steps, core.ceiling) = (0, core.limits.max_steps);
                let far = spine(core, 50_000).and_then(|own| {
                    let look = core.look(own.whole)?;
                    core.steps = 0;
                    Ok((core.returns(own.whole, &look, own.locals[2])?, core.steps))
                });
                assert_eq!(far, Ok((false, ALIGN_BUDGET + 1)));
            })
            .map_err(|err| format!("{err:?}"))?;
    }
    Ok(())
}

fn deep_telescope(first: &str, depth: usize, uses: usize) -> String {
    let var = |at: usize, under: usize| {
        let outer = depth.saturating_sub(1).saturating_sub(at);
        format!("(P #{})", outer.saturating_add(under))
    };
    let mut text = format!(
        "(! (_ (-> {} {})) {})",
        var(uses, 0),
        var(uses, 1),
        var(0, 1)
    );
    for at in (0..depth).rev() {
        let domain = if at == 0 { first } else { "N" };
        text = format!("(! (_ {domain}) {text})");
    }
    text
}

#[test]
fn convertible_telescopes_agree_with_the_tree_checker_at_every_depth() -> Made<()> {
    let all = setups();
    for depth in [2_usize, 31, 32, 33, 127, 128, 129, 130, 161] {
        for (own, other) in [("N", "I"), ("I", "N")] {
            for (uses, claimed) in [(0, 0), (1, 1), (0, 1), (1, 0)] {
                let known = deep_telescope(own, depth, uses);
                let goal = deep_telescope(other, depth, claimed);
                let text = format!(
                    "(axiom N () Type) (axiom P () (-> N Prop)) (def I () Type N)
                    (axiom t () {known}) (thm h () {goal} t)"
                );
                let found = agreed("deep_telescope", &Script::parse(&text)?, &all)?;
                let expected = if uses == claimed {
                    Verdict::Accept
                } else {
                    Verdict::Reject
                };
                assert_eq!(found, expected, "{depth} {own} {uses} {claimed}");
            }
        }
    }
    Ok(())
}

#[test]
fn batched_binder_quoting_and_min_level_pruning_preserve_open_and_shadowed_binders() -> Made<()> {
    let mut text = String::from(FAMILIES);
    text.push_str(
        "(def mixed () (! (n Nat) (_ (Vec n)) (_ Nat) (_ Nat) (-> Nat (Vec n))) (\\ (n Nat) (v (Vec n)) (_ Nat) (_ Nat) (_ Nat) v))\n",
    );
    text.push_str(
        "(def shadow () (! (_ Nat) (_ Nat) (_ Nat) (_ Nat) Nat) (\\ (_ Nat) (_ Nat) (_ Nat) (w Nat) w))\n",
    );
    text.push_str(
        "(def shadow_outer () (! (n Nat) (_ (Vec n)) (_ Nat) (_ Nat) Nat) (\\ (n Nat) (_ (Vec n)) (_ Nat) (_ Nat) n))\n",
    );
    let script = Script::parse(&text)?;
    let all = setups();
    assert_eq!(agreed("batched_quote", &script, &all)?, Verdict::Accept);

    let broken = Script::parse(&format!(
        "{text}(def bad () (! (_ Nat) (_ Nat) (n Nat) (_ (Vec n)) (Vec n)) (\\ (a Nat) (_ Nat) (n Nat) (v (Vec n)) (Vec.cons a n v)))\n"
    ))?;
    assert_eq!(agreed("batched_quote_bad", &broken, &all)?, Verdict::Reject);

    for switches in [Switches::ALL, without(7), without(8), Switches::NONE] {
        let setup = Setup {
            switches,
            ..Setup::PLAIN
        };
        let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let own = &mut session.own.store;
        session
            .checker
            .inside(own, |core| {
                let defs: Vec<_> = core
                    .library
                    .constants
                    .iter()
                    .rev()
                    .take(3)
                    .copied()
                    .collect();
                for constant in defs {
                    let imported_a = core.imported(constant.ty);
                    let imported_b = core.imported(constant.ty);
                    assert_eq!(imported_a, imported_b, "{switches:?}");
                    let ty_term = imported_a.unwrap_or(constant.ty);
                    if let Ok(val) = core.open_term(ty_term)
                        && let Ok(quoted_term) = core.quote(val)
                    {
                        assert_eq!(core.equal(ty_term, quoted_term), Ok(true), "{switches:?}");
                    }
                    if let super::super::constant::Kind::Definition { value, .. } = constant.kind {
                        let val_term = core.imported(value).unwrap_or(value);
                        if let Ok(val) = core.open_term(val_term) {
                            let quoted_val = core.quote(val);
                            assert!(quoted_val.is_ok(), "{switches:?}");
                            if let Ok(quoted_val) = quoted_val {
                                assert_eq!(
                                    core.equal(val_term, quoted_val),
                                    Ok(true),
                                    "{switches:?}"
                                );
                            }
                            if let Ok(domain) = core.domain(val)
                                && let Ok(outer) = core.open_with(&[val], domain)
                                && let Ok(partial) = core.codomain(val, outer)
                                && let Ok(quoted_open) = core.quote(partial)
                                && let Ok(reopened) = core.open_term(quoted_open)
                            {
                                assert_eq!(core.conv(partial, reopened), Ok(true), "{switches:?}");
                                let closed = core.abstracted(quoted_open, &[outer.0]);
                                assert!(closed.is_ok(), "{switches:?}");
                            }
                        }
                    }
                    core.reset();
                    assert_eq!(core.quote_map.held(), 0);
                    assert_eq!(core.import_cache.held(), 0);
                }
            })
            .map_err(|err| format!("{err:?}"))?;
    }
    Ok(())
}

fn assert_depends_ceilings(core: &mut Core<'_>, switches: Switches) -> Made<()> {
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let zero = core
        .word_app(Word::Zero, &[])
        .map_err(|e| format!("{e:?}"))?;
    let x = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let y = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let closed_app = core
        .word_app(Word::Succ, &[zero])
        .map_err(|e| format!("{e:?}"))?;
    let open_hit = core
        .word_app(Word::Add, &[x, nat])
        .map_err(|e| format!("{e:?}"))?;
    let open_miss = core
        .word_app(Word::Add, &[y, nat])
        .map_err(|e| format!("{e:?}"))?;
    let dag_closed = core
        .word_app(Word::Add, &[nat, nat])
        .map_err(|e| format!("{e:?}"))?;
    let single_x = [x];
    let single_y = [y];
    let empty: [super::super::term::TermId; 0] = [];
    let cases: [(
        &str,
        super::super::term::TermId,
        &[super::super::term::TermId],
        bool,
        bool,
    ); 8] = [
        ("closed_nat", nat, &single_x, false, true),
        ("direct_var_hit", x, &single_x, true, true),
        ("direct_var_below_min", x, &single_y, false, true),
        ("empty_vars", nat, &empty, false, true),
        ("closed_app", closed_app, &single_x, false, true),
        ("open_hit", open_hit, &single_x, true, false),
        ("open_miss", open_miss, &single_x, false, false),
        ("dag_closed", dag_closed, &single_x, false, true),
    ];
    let saved_max = core.limits.max_steps;
    let saved_ceiling = core.ceiling;
    for (label, term, vars, expected, exact_one) in cases {
        core.limits.max_steps = core.steps.saturating_add(10_000);
        core.ceiling = core.steps;
        assert_eq!(
            super::super::fuel::depends(core, term, vars),
            Err(Code::BUDGET),
            "{label} {switches:?} budget=0"
        );
        core.limits.max_steps = core.steps;
        core.ceiling = core.steps;
        assert_eq!(
            super::super::fuel::depends(core, term, vars),
            Err(Code::STEPS),
            "{label} {switches:?} max_steps=0"
        );
        core.limits.max_steps = core.steps.saturating_add(10_000);
        core.ceiling = core.limits.max_steps;
        let start = core.steps;
        let found = super::super::fuel::depends(core, term, vars);
        let needed = core.steps.saturating_sub(start);
        assert_eq!(found, Ok(expected), "{label} {switches:?}");
        assert!(needed >= 1, "{label} {switches:?} charged {needed}");
        if exact_one {
            assert_eq!(needed, 1, "{label} {switches:?}");
        }
        for budget in 0..needed {
            core.limits.max_steps = core.steps.saturating_add(10_000);
            core.ceiling = core.steps.saturating_add(budget);
            assert_eq!(
                super::super::fuel::depends(core, term, vars),
                Err(Code::BUDGET),
                "{label} {switches:?} budget={budget}/{needed}"
            );
        }
        core.limits.max_steps = core.steps.saturating_add(10_000);
        core.ceiling = core.steps.saturating_add(needed);
        assert_eq!(
            super::super::fuel::depends(core, term, vars),
            Ok(expected),
            "{label} {switches:?} exact budget={needed}"
        );
    }
    core.limits.max_steps = saved_max;
    core.ceiling = saved_ceiling;
    Ok(())
}

fn assert_closed_bit_step(
    core: &mut Core<'_>,
    switches: Switches,
    word: Word,
    found_loop: &super::super::fuel::Loop,
    closed_step: super::super::term::TermId,
    vars: [super::super::term::TermId; 3],
) {
    let [k, sx, sy] = vars;
    let before_max = core.limits.max_steps;
    let before_ceiling = core.ceiling;
    core.limits.max_steps = core.steps.saturating_add(10_000);
    core.ceiling = core.steps;
    assert_eq!(
        super::super::fuel::bit_step(core, word, found_loop, closed_step, k, sx, sy),
        Err(Code::BUDGET),
        "closed bit_step {word:?} {switches:?} budget=0"
    );
    core.limits.max_steps = core.steps;
    core.ceiling = core.steps;
    assert_eq!(
        super::super::fuel::bit_step(core, word, found_loop, closed_step, k, sx, sy),
        Err(Code::STEPS),
        "closed bit_step {word:?} {switches:?} max_steps=0"
    );
    core.limits.max_steps = core.steps.saturating_add(10_000);
    core.ceiling = core.steps.saturating_add(1);
    assert_eq!(
        super::super::fuel::bit_step(core, word, found_loop, closed_step, k, sx, sy),
        Err(Code::BUDGET),
        "closed bit_step {word:?} {switches:?} budget=1"
    );
    core.limits.max_steps = core.steps.saturating_add(10_000);
    core.ceiling = core.limits.max_steps;
    let start = core.steps;
    assert_eq!(
        super::super::fuel::bit_step(core, word, found_loop, closed_step, k, sx, sy),
        Ok(false),
        "closed bit_step {word:?} {switches:?}"
    );
    assert!(
        core.steps.saturating_sub(start) >= 2,
        "closed bit_step {word:?} {switches:?} undercharged"
    );
    core.limits.max_steps = before_max;
    core.ceiling = before_ceiling;
}

fn assert_real_bit_step(
    core: &mut Core<'_>,
    switches: Switches,
    word: Word,
    found_loop: &super::super::fuel::Loop,
    step: super::super::term::TermId,
    vars: [super::super::term::TermId; 3],
) {
    let [k, sx, sy] = vars;
    let before_max = core.limits.max_steps;
    let before_ceiling = core.ceiling;
    core.limits.max_steps = core.steps.saturating_add(500_000);
    core.ceiling = core.steps;
    assert_eq!(
        super::super::fuel::bit_step(core, word, found_loop, step, k, sx, sy),
        Err(Code::BUDGET),
        "real bit_step {word:?} {switches:?} budget=0"
    );
    core.limits.max_steps = core.steps;
    core.ceiling = core.steps;
    assert_eq!(
        super::super::fuel::bit_step(core, word, found_loop, step, k, sx, sy),
        Err(Code::STEPS),
        "real bit_step {word:?} {switches:?} max_steps=0"
    );
    core.limits.max_steps = core.steps.saturating_add(500_000);
    core.ceiling = core.limits.max_steps;
    let start = core.steps;
    assert_eq!(
        super::super::fuel::bit_step(core, word, found_loop, step, k, sx, sy),
        Ok(true),
        "real bit_step {word:?} {switches:?}"
    );
    let needed = core.steps.saturating_sub(start);
    assert!(needed > 0, "real bit_step {word:?} charged 0");
    if switches == Switches::NONE {
        let probes = [
            0_u64,
            1,
            2,
            3,
            7,
            15,
            needed.wrapping_shr(1),
            needed.saturating_sub(1),
        ];
        for budget in probes {
            if budget >= needed {
                continue;
            }
            core.limits.max_steps = core.steps.saturating_add(500_000);
            core.ceiling = core.steps.saturating_add(budget);
            assert_eq!(
                super::super::fuel::bit_step(core, word, found_loop, step, k, sx, sy),
                Err(Code::BUDGET),
                "real bit_step {word:?} budget={budget}/{needed}"
            );
        }
        core.limits.max_steps = core.steps.saturating_add(500_000);
        core.ceiling = core.steps.saturating_add(needed);
        assert_eq!(
            super::super::fuel::bit_step(core, word, found_loop, step, k, sx, sy),
            Ok(true),
            "real bit_step {word:?} exact budget={needed}"
        );
    }
    core.limits.max_steps = before_max;
    core.ceiling = before_ceiling;
}

fn assert_bit_step_ceilings(core: &mut Core<'_>, switches: Switches) -> Made<()> {
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let zero = core
        .word_app(Word::Zero, &[])
        .map_err(|e| format!("{e:?}"))?;
    let x = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let y = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let k = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let sx = core
        .word_app(Word::Succ, &[x])
        .map_err(|e| format!("{e:?}"))?;
    let sy = core
        .word_app(Word::Succ, &[y])
        .map_err(|e| format!("{e:?}"))?;
    let sk = core
        .word_app(Word::Succ, &[k])
        .map_err(|e| format!("{e:?}"))?;
    let closed_lam = core
        .make(Node::Lam(nat, zero))
        .map_err(|e| format!("{e:?}"))?;
    core.open_term(nat).map_err(|e| format!("{e:?}"))?;
    core.reduce(zero).map_err(|e| format!("{e:?}"))?;

    for word in [Word::Land, Word::Lor, Word::Xor] {
        let constant = core
            .constant(core.word(word))
            .ok_or_else(|| format!("missing {word:?}"))?;
        let super::super::constant::Kind::Definition { value, .. } = constant.kind else {
            return Err(format!("not def {word:?}"));
        };
        let imported = core.imported(value).map_err(|e| format!("{e:?}"))?;
        let found_loop = super::super::fuel::find_loop(core, imported, x, y, sx)
            .map_err(|e| format!("{e:?}"))?
            .ok_or_else(|| format!("missing loop {word:?}"))?;
        let step = super::super::fuel::enter_loop(core, &found_loop, sk, sx, sy)
            .map_err(|e| format!("{e:?}"))?;
        for closed_step in [zero, closed_lam] {
            assert_closed_bit_step(core, switches, word, &found_loop, closed_step, [k, sx, sy]);
        }
        assert_real_bit_step(core, switches, word, &found_loop, step, [k, sx, sy]);
    }
    Ok(())
}

#[test]
fn fuel_depends_and_bit_step_fail_closed_at_exhausted_step_ceilings() -> Made<()> {
    let script = library(STYLES.first().copied().ok_or("missing style")?)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..Setup::PLAIN
        };
        let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let own = &mut session.own.store;
        let mut outcome: Made<()> = Ok(());
        session
            .checker
            .inside(own, |core| {
                outcome = assert_depends_ceilings(core, switches)
                    .and_then(|()| assert_bit_step_ceilings(core, switches));
            })
            .map_err(|err| format!("{err:?}"))?;
        outcome?;
    }
    Ok(())
}
