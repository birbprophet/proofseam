use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail};
use super::super::state::{Core, Mode};
use super::super::table::pair;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Scope, Val};
use crate::level::NameId;

#[derive(Clone, Copy, Debug)]
pub enum Walk {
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
    Select,
}

pub const WALKS: [Walk; 15] = [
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
    Walk::Select,
];

pub struct Spine {
    pub ty: Val,
    pub head: Val,
    pub locals: [Val; 3],
    pub args: Vec<Val>,
    pub whole: Val,
    pub function: TermId,
    pub arg: TermId,
}

pub fn named(core: &Core<'_>, text: &str) -> Result<NameId, Code> {
    core.tables
        .names
        .lookup(text)
        .ok_or_else(|| Code::from(Fail::Invalid))
}

pub fn constant(core: &mut Core<'_>, text: &str) -> Result<Val, Code> {
    let name = named(core, text)?;
    core.heap.make(Cell::Const { name, levels: 0 })
}

pub fn spine(core: &mut Core<'_>, count: usize) -> Result<Spine, Code> {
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

fn choice(core: &mut Core<'_>, own: &Spine, past: usize) -> Result<TermId, Code> {
    let count = own.args.len();
    let head = u32::try_from(count).map_err(|_| Fail::Nodes)?;
    let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let levels = core.heap.terms.level_list(&[one])?;
    let name = named(core, "T.rec")?;
    let rec = core.make(Node::Const { name, levels })?;
    let domain = core.quote(own.ty)?;
    let maker = constant(core, "T.mk")?;
    let mut major = core.quote(maker)?;
    let mut minor = core.make(Node::BVar(head.saturating_add(1)))?;
    for _ in 0..count {
        major = core.heap.terms.app(major, own.arg)?;
        minor = core.make(Node::Lam(domain, minor))?;
    }
    let mut body = core.heap.terms.app(rec, domain)?;
    body = core.heap.terms.app(body, minor)?;
    body = core.heap.terms.app(body, major)?;
    for _ in 0..past {
        body = core.heap.terms.app(body, own.arg)?;
    }
    Ok(body)
}

fn selecting(core: &mut Core<'_>, own: &Spine) -> Result<Val, Code> {
    let domain = core.quote(own.ty)?;
    let mut body = choice(core, own, own.args.len())?;
    for _ in 0..2 {
        body = core.make(Node::Lam(domain, body))?;
    }
    let function = core.eval(body, &Scope::empty())?;
    core.heap.apply(function, &[own.locals[0], own.head])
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
            let key = pair(second.0, third.0);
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
        Walk::Select => (selecting(core, own)?, own.whole),
        Walk::Pick => {
            let head = constant(core, "e")?;
            let subject = core.heap.app(head, first)?;
            let name = named(core, "T")?;
            (core.projection(name, 0, subject)?, first)
        }
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Walked {
    pub found: Result<(), Code>,
    pub steps: u64,
    pub built: usize,
}

pub fn walked(
    core: &mut Core<'_>,
    walk: Walk,
    count: usize,
    budget: Option<u64>,
) -> Result<Walked, Code> {
    core.steps = 0;
    core.ceiling = core.limits.max_steps;
    core.reset();
    let own = spine(core, count)?;
    let (left, right) = goal(core, walk, &own)?;
    let times = if matches!(walk, Walk::Fit) { 1 } else { count };
    let mut term = own.function;
    for _ in 0..times {
        term = core.heap.terms.app(term, own.arg)?;
    }
    let scope = core.heap.bind(&Scope::empty(), left)?;
    let scope = core.heap.bind(&scope, right)?;
    let names = [named(core, "K")?, named(core, "K.mk")?];
    let look = core.look(left)?;
    let size = core.heap.size();
    core.steps = 0;
    core.ceiling = budget.unwrap_or(core.limits.max_steps);
    let found = match walk {
        Walk::Evaluate => core.eval(term, &scope).map(|found| found == own.whole),
        Walk::Extend => {
            let longer = core.applied(own.whole, right);
            longer.map(|found| core.arity(found) == count.saturating_add(1))
        }
        Walk::Infer => core.infer(left).map(|found| found == own.ty),
        Walk::Check | Walk::Fit => core.check(term, &scope, false).map(|_| true),
        Walk::RecursorEta | Walk::Descend => {
            let found = core.whnf(left, Mode::Full);
            found.map(|found| core.arity(found) == count)
        }
        Walk::Pick | Walk::Select => core.whnf(left, Mode::Full).map(|found| found == right),
        Walk::Search => core.returns(left, &look, right).map(|found| !found),
        Walk::Family => core.k_applies(left, names[0], names[1], count),
        _ => core.conv(left, right),
    };
    Ok(Walked {
        found: found.map(|right| assert!(right, "{walk:?} {count}")),
        steps: core.steps,
        built: core.heap.size().saturating_sub(size),
    })
}

pub fn chosen(core: &mut Core<'_>, own: &Spine, past: usize) -> Result<(bool, u64), Code> {
    let term = choice(core, own, past)?;
    let mut frame = core.heap.root_frame(0)?;
    core.heap.grow(&mut frame, own.head)?;
    core.heap.grow(&mut frame, own.locals[0])?;
    core.args.clear();
    core.steps = 0;
    let found = core.selected(term, &frame)?.is_some();
    let steps = core.steps;
    let whole = core.args.len() == own.args.len().saturating_add(past);
    Ok((found && whole, steps))
}
