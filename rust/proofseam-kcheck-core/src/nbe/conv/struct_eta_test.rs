mod pair_eta_cliffs_test;
mod spill_and_trim_test;
mod tower_and_rollback_test;

use alloc::format;
use alloc::vec::Vec;

use super::super::constant::Traits;
use super::super::model::script::{Made, Script, Session, Setup};
use super::super::state::Switches;
use super::{Cell, Code, Core, Fail, Res, Step, Val, key};
use crate::env::{Declaration, InductiveFlags};
use crate::limits::Limits;

const TYPES: &str = r"
(axiom A () Type)
(axiom x () A)
(axiom y () A)
(def Alias () Type A)
(axiom P () Prop)
(axiom p () P)
(data Wrap () 1 0 0 - (-> Type Type) ((Wrap.mk 1 (! (X Type) (-> X (Wrap X)))))
 ((Wrap.rec (u) n 1 1 ((X Type) (m (-> (Wrap X) (S u))) (i (! (v X) (m (Wrap.mk X v)))))
  (! (t (Wrap X)) (m t)) ((Wrap.mk 1 (\ (v X) (i v)))))))
(data Pair () 2 0 0 - (-> Type Type Type) ((Pair.mk 2 (! (X Type) (Y Type) (-> X Y (Pair X Y)))))
 ((Pair.rec (u) n 1 1 ((X Type) (Y Type) (m (-> (Pair X Y) (S u))) (i (! (a X) (b Y) (m (Pair.mk X Y a b)))))
  (! (t (Pair X Y)) (m t)) ((Pair.mk 2 (\ (a X) (b Y) (i a b)))))))
(data Triple () 0 0 0 - Type ((Triple.mk 3 (! (a A) (b A) (c A) Triple)))
 ((Triple.rec (u) n 1 1 ((m (-> Triple (S u))) (i (! (a A) (b A) (c A) (m (Triple.mk a b c)))))
  (! (t Triple) (m t)) ((Triple.mk 3 (\ (a A) (b A) (c A) (i a b c)))))))
(data Empty () 0 0 0 - Type ((Empty.mk 0 Empty))
 ((Empty.rec (u) n 1 1 ((m (-> Empty (S u))) (i (m Empty.mk)))
  (! (t Empty) (m t)) ((Empty.mk 0 i)))))
(data Witness () 0 0 0 - Type ((Witness.mk 1 (-> P Witness)))
 ((Witness.rec (u) n 1 1 ((m (-> Witness (S u))) (i (! (v P) (m (Witness.mk v)))))
  (! (t Witness) (m t)) ((Witness.mk 1 (\ (v P) (i v)))))))
";

fn fresh<T>(
    switches: Switches,
    max_nodes: u32,
    run: impl FnOnce(&mut Core<'_>) -> Res<T>,
) -> Made<T> {
    let mut script = Script::parse(TYPES)?;
    for decl in script.items.iter_mut().flatten() {
        if let Declaration::Inductive { flags, .. } = decl {
            *flags = InductiveFlags::V320 {
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: true,
                has_large_elim: true,
            };
        }
    }
    let setup = Setup {
        switches,
        limits: Limits {
            max_nodes,
            ..Limits::DEFAULT
        },
        v320: true,
        resets: false,
    };
    let mut session = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(&script).map_err(|e| format!("{e:?}"))?;
    let mut out = Err(Code::from(Fail::Invalid));
    session
        .checker
        .inside(&mut session.own.store, |c| {
            c.reset();
            out = run(c);
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|e| format!("{e:?}"))
}

fn constant(c: &mut Core<'_>, name: &str) -> Res<Val> {
    let name = c.names.lookup(name).ok_or(Fail::Invalid)?;
    c.heap.make(Cell::Const { name, levels: 0 })
}

type Pair = (Val, Val);

fn tower(c: &mut Core<'_>, count: usize, bad: bool, alias: bool) -> Res<Vec<Pair>> {
    let wrap = constant(c, "Wrap")?;
    let mk = constant(c, "Wrap.mk")?;
    let name = c.names.lookup("Wrap").ok_or(Fail::Invalid)?;
    let mut ty = constant(c, "A")?;
    let mut levels = Vec::new();
    for _ in 0..count {
        levels.push(ty);
        ty = c.heap.apply(wrap, &[ty])?;
    }
    if alias {
        *levels.first_mut().ok_or(Fail::Invalid)? = constant(c, "Alias")?;
    }
    let mut fields = Vec::new();
    let mut at = c.heap.local(0, ty)?;
    for _ in 0..count {
        fields.push(at);
        at = c.projection(name, 0, at)?;
    }
    let mut arg = if bad { constant(c, "x")? } else { at };
    let mut pairs = Vec::new();
    for (level, field) in levels.into_iter().zip(fields.into_iter().rev()) {
        arg = c.heap.apply(mk, &[arg, level])?;
        pairs.push((arg, field));
    }
    Ok(pairs)
}

fn reference_eta(c: &mut Core<'_>, a: Val, b: Val) -> Res<bool> {
    let Some(ctor) = c.as_ctor(a) else {
        return Ok(false);
    };
    if !c
        .inductive(ctor.induct)
        .is_some_and(|i| i.traits.has(Traits::ETA))
    {
        return Ok(false);
    }
    let base = c.args.len();
    c.spread(a)?;
    let args: Vec<_> = c.args.drain(base..).collect();
    if args.len() != ctor.params.saturating_add(ctor.fields) {
        return Ok(false);
    }
    let ty = c.infer(a)?;
    let other = c.infer(b)?;
    if !c.conv(ty, other)? {
        return Ok(false);
    }
    for (idx, &arg) in (0_u32..).zip(args.iter().rev().skip(ctor.params)) {
        let field = c.projection(ctor.induct, idx, b)?;
        if !reference(c, arg, field)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn reference(c: &mut Core<'_>, a: Val, b: Val) -> Res<bool> {
    if let Some(known) = c.known_pair(a, b) {
        return Ok(known);
    }
    let start = c.steps;
    let result = c.nested(|c, _| {
        let step = c.step(a, b)?;
        let Step::Stuck(left, right) = step else {
            return c.resolve(step);
        };
        if c.congruent(left, right)? {
            return Ok(true);
        }
        let next = c.whnf(left, super::Mode::Core)?;
        let other = c.whnf(right, super::Mode::Core)?;
        assert_eq!((left, right), (next, other));
        Ok(c.eta(left, right)?
            || c.eta(right, left)?
            || reference_eta(c, left, right)?
            || reference_eta(c, right, left)?
            || c.partial_eta(left, right)?
            || c.partial_eta(right, left)?
            || c.unit_eta(left, right)?)
    });
    c.finish_pair(a, b, start, result);
    result
}

#[derive(Clone, Copy)]
enum Shape {
    Tower(usize, bool),
    Triple(Option<u32>),
    Empty,
    Witness,
}

fn build(c: &mut Core<'_>, shape: Shape) -> Res<Pair> {
    let (name, ctor) = match shape {
        Shape::Tower(n, bad) => {
            return tower(c, n, bad, true)?
                .pop()
                .ok_or_else(|| Fail::Invalid.into());
        }
        Shape::Triple(_) => ("Triple", "Triple.mk"),
        Shape::Empty => ("Empty", "Empty.mk"),
        Shape::Witness => ("Witness", "Witness.mk"),
    };
    let ty = constant(c, name)?;
    let local = c.heap.local(0, ty)?;
    let mut a = constant(c, ctor)?;
    if let Shape::Triple(bad) = shape {
        let name = c.names.lookup(name).ok_or(Fail::Invalid)?;
        for i in 0..3 {
            let arg = if Some(i) == bad {
                constant(c, "x")?
            } else {
                c.projection(name, i, local)?
            };
            a = c.heap.apply(a, &[arg])?;
        }
    } else if matches!(shape, Shape::Witness) {
        let proof = constant(c, "p")?;
        a = c.heap.apply(a, &[proof])?;
    }
    Ok((a, local))
}

#[derive(Debug, PartialEq, Eq)]
struct Trace {
    answer: Res<Option<bool>>,
    steps: u64,
    nodes: usize,
    memo: Option<u64>,
}

#[derive(Clone, Copy)]
enum Context {
    Ordinary,
    Attempt(u64),
    Pending,
}

fn run(
    switches: Switches,
    shape: Shape,
    reversed: bool,
    context: Context,
    limits: Limits,
    model: bool,
) -> Made<Trace> {
    fresh(switches, limits.max_nodes, |c| {
        let (a, b) = build(c, shape)?;
        let (a, b) = if reversed { (b, a) } else { (a, b) };
        let check = |c: &mut Core<'_>| {
            if model {
                reference(c, a, b)
            } else {
                c.conv(a, b)
            }
        };
        c.limits = limits;
        c.ceiling = limits.max_steps;
        c.steps = 0;
        let before = (
            c.args.len(),
            c.trail.len(),
            c.heap.vars_len(),
            c.spine.len(),
        );
        let answer = match context {
            Context::Ordinary => check(c).map(Some),
            Context::Attempt(budget) => c
                .attempt(budget, |c| c.attempt(u64::MAX, check))
                .map(Option::flatten),
            Context::Pending => {
                c.caches.begin_pending();
                check(c).map(Some)
            }
        };
        let memo = c.caches.conv.get(key(a, b));
        assert_eq!(
            memo,
            answer
                .ok()
                .flatten()
                .filter(|_| switches == Switches::ALL)
                .map(u64::from)
        );
        if matches!(context, Context::Pending) {
            c.caches.end_pending();
            assert_eq!(c.caches.conv.held(), 0);
        }
        assert_eq!(
            before,
            (
                c.args.len(),
                c.trail.len(),
                c.heap.vars_len(),
                c.spine.len()
            )
        );
        assert_eq!((c.depth, c.elided_depth, c.speculating), (0, 0, false));
        Ok(Trace {
            answer,
            steps: c.steps,
            nodes: c.heap.size(),
            memo,
        })
    })
}

#[derive(Clone, Copy, Debug)]
enum Nest {
    Left,
    Right,
    Mixed,
}

fn pair_tower(c: &mut Core<'_>, count: usize, nest: Nest, bad: bool) -> Res<Vec<Pair>> {
    let pair = constant(c, "Pair")?;
    let mk = constant(c, "Pair.mk")?;
    let name = c.names.lookup("Pair").ok_or(Fail::Invalid)?;
    let base = constant(c, "A")?;
    let mut ty = base;
    let mut levels = Vec::with_capacity(count);
    for i in 0..count {
        let left = match nest {
            Nest::Left => true,
            Nest::Right => false,
            Nest::Mixed => i % 2 == 0,
        };
        levels.push((ty, left));
        ty = if left {
            c.heap.apply(pair, &[base, ty])?
        } else {
            c.heap.apply(pair, &[ty, base])?
        };
    }
    let mut fields = Vec::with_capacity(count);
    let mut sibs = Vec::with_capacity(count);
    let mut at = c.heap.local(0, ty)?;
    for &(_, left) in levels.iter().rev() {
        fields.push(at);
        if left {
            sibs.push(c.projection(name, 1, at)?);
            at = c.projection(name, 0, at)?;
        } else {
            sibs.push(c.projection(name, 0, at)?);
            at = c.projection(name, 1, at)?;
        }
    }
    let mut arg = if bad { constant(c, "y")? } else { at };
    let mut pairs = Vec::with_capacity(count);
    for (((level, left), field), sib) in levels
        .into_iter()
        .zip(fields.into_iter().rev())
        .zip(sibs.into_iter().rev())
    {
        arg = if left {
            c.heap.apply(mk, &[sib, arg, base, level])?
        } else {
            c.heap.apply(mk, &[arg, sib, level, base])?
        };
        pairs.push((arg, field));
    }
    Ok(pairs)
}
