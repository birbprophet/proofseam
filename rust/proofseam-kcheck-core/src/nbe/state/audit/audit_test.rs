use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use std::panic::{AssertUnwindSafe, catch_unwind};

use super::super::super::constant::Form;
use super::super::super::fail::{Fail, Res};
use super::super::super::machine::{Next, Pick};
use super::super::super::model::script::{LIMITS, Made, Script, Session, Setup};
use super::super::super::recall::{Found, Key};
use super::super::super::table::pair;
use super::super::super::tables::Tables;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Scope, Shape, Val};
use super::super::{Core, EQUAL_LEVELS, FLAG_KEEN, FLAG_VAST, Switches};
use super::{Claim, Site, Weight, totals};
use crate::expr::{ExportId, ExportNode};
use crate::level::NameId;

extern crate std;

const ARITHMETIC: &str = include_str!("../../model/arithmetic.tape");
const FAMILIES: &str = include_str!("../../model/families.tape");
const TWICE: &str = r"
(axiom A () Type) (axiom a () A) (axiom G () (-> A A A))";
const DECLS: &str = r"
(axiom A () Type) (axiom a () A) (axiom b () A) (axiom F () (-> A Type)) (axiom fa () (F a))
(data P () 0 0 0 - Type ((P.mk 2 (-> A A P)))
  ((P.rec (u) n 1 1 ((m (-> P (S u))) (i (! (a A) (b A) (m (P.mk a b)))))
    (! (t P) (m t)) ((P.mk 2 (\ (a A) (b A) (i a b)))))))
(def P.fst () (-> P A) (\ (p P) (. P 0 p)))
(def P.swap () (-> A A P) (\ (x A) (y A) (P.mk y x)))
(def P.casesOn () (-> P A) (\ (p P) ((@ P.rec 1) (\ (_ P) A) (\ (x A) (y A) y) p)))
(def good () (-> A A) (\ (x A) x))
(def wrong () (-> A Type) F)
(def arrow () Type (-> A A))";

fn opened(text: &str) -> Made<Session> {
    let script = Script::parse(text)?;
    let setup = Setup {
        switches: Switches::ALL,
        limits: LIMITS,
        v320: false,
        resets: false,
    };
    let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    Ok(session)
}

fn within(text: &str, work: impl FnOnce(&mut Core<'_>) -> Res<()>) -> Made<()> {
    let mut session = opened(text)?;
    let mut found = Err(Fail::Invalid.into());
    session
        .checker
        .inside(&mut session.own.store, |core| found = work(core))
        .map_err(|err| format!("{err:?}"))?;
    found.map_err(|code| format!("{:?}", code.fail(0)))
}

fn named(core: &Core<'_>, text: &str) -> Res<NameId> {
    core.names.lookup(text).ok_or_else(|| Fail::Invalid.into())
}

fn constant(core: &mut Core<'_>, text: &str) -> Res<(TermId, Val)> {
    let term = core.con(named(core, text)?, &[])?;
    Ok((term, core.open_term(term)?))
}

fn body(core: &Core<'_>, text: &str) -> Res<(TermId, Form)> {
    let found = *core.constant(named(core, text)?).ok_or(Fail::Invalid)?;
    match found.kind {
        super::super::super::constant::Kind::Definition { value, .. } => Ok((value, found.form)),
        _ => Err(Fail::Invalid.into()),
    }
}

fn paired(core: &Core<'_>, held: &Claim<'_>, forged: &[Claim<'_>]) {
    assert_eq!(core.weigh(held), Weight::Holds, "{held:?}");
    for claim in forged {
        assert_eq!(core.weigh(claim), Weight::Broken, "{claim:?}");
    }
}

fn typing_claims(core: &mut Core<'_>) -> Res<()> {
    let root = Scope::empty();
    let (a_term, a) = constant(core, "a")?;
    let (_, b) = constant(core, "b")?;
    let (ty_term, ty) = constant(core, "A")?;
    let (arrow_term, arrow) = constant(core, "arrow")?;
    let (family, _) = constant(core, "F")?;
    let zero = core.make(Node::BVar(0))?;
    let same = core.make(Node::Lam(ty_term, zero))?;
    let broken = core.make(Node::App(a_term, a_term))?;
    let broken = core.make(Node::Lam(ty_term, broken))?;
    let pi = core.make(Node::Pi(ty_term, ty_term))?;
    let applied = core.make(Node::App(family, a_term))?;
    let other = core.make(Node::Pi(ty_term, applied))?;
    let (zero, one) = (core.levels.zero(), core.levels.zero());
    let one = core.levels.succ(one).ok_or(Fail::Nodes)?;
    paired(
        core,
        &Claim::Value(a_term, &root, a),
        &[Claim::Value(a_term, &root, b)],
    );
    paired(
        core,
        &Claim::Typed(a_term, &root, ty, a),
        &[
            Claim::Typed(a_term, &root, arrow, a),
            Claim::Typed(a_term, &root, ty, b),
            Claim::Typed(broken, &root, ty, Val::NONE),
        ],
    );
    paired(
        core,
        &Claim::Body(same, &root),
        &[Claim::Body(broken, &root)],
    );
    paired(
        core,
        &Claim::Fit((same, &root), (pi, &root)),
        &[
            Claim::Fit((same, &root), (other, &root)),
            Claim::Fit((broken, &root), (pi, &root)),
        ],
    );
    paired(
        core,
        &Claim::Goal(same, &root, arrow),
        &[Claim::Goal(same, &root, ty)],
    );
    paired(
        core,
        &Claim::Sort(pi, &root, one),
        &[Claim::Sort(pi, &root, zero)],
    );
    paired(
        core,
        &Claim::LevelEq(one, one, true),
        &[
            Claim::LevelEq(one, one, false),
            Claim::LevelEq(zero, one, true),
        ],
    );
    paired(
        core,
        &Claim::LevelEq(zero, one, false),
        &[Claim::LevelEq(zero, one, true)],
    );
    paired(
        core,
        &Claim::LevelImax(one, zero, zero),
        &[Claim::LevelImax(one, zero, one)],
    );
    paired(
        core,
        &Claim::LevelImax(zero, one, one),
        &[Claim::LevelImax(zero, one, zero)],
    );
    let scopes = (root, root);
    paired(
        core,
        &Claim::Pair((pi, arrow_term), &scopes, true),
        &[
            Claim::Pair((pi, arrow_term), &scopes, false),
            Claim::Pair((pi, other), &scopes, true),
        ],
    );
    Ok(())
}

fn fusion_claims(core: &mut Core<'_>) -> Res<()> {
    let root = Scope::empty();
    let (a_term, a) = constant(core, "a")?;
    let (b_term, b) = constant(core, "b")?;
    let (_, ty) = constant(core, "A")?;
    let (_, family) = constant(core, "P")?;
    let (make, _) = constant(core, "P.mk")?;
    let pair_term = core.make(Node::App(make, a_term))?;
    let pair_term = core.make(Node::App(pair_term, b_term))?;
    let subject = core.open_term(pair_term)?;
    let name = named(core, "P")?;
    let field = |idx, found| Claim::Field(pair_term, &root, Pick { name, idx }, found);
    paired(core, &field(0, a), &[field(0, b), field(1, a), field(2, a)]);
    let project = |idx, found| Claim::Projection {
        name,
        idx,
        subject,
        ty: family,
        found,
    };
    paired(
        core,
        &project(1, Ok(ty)),
        &[
            project(1, Ok(family)),
            project(2, Ok(ty)),
            project(1, Err(Fail::Invalid.into())),
        ],
    );
    paired(core, &project(2, Err(Fail::Invalid.into())), &[]);
    let base = core.args.len();
    for (text, args, miss, site) in [
        ("P.swap", Vec::from([a, b]), a, Site::CtorFn),
        ("P.casesOn", Vec::from([subject]), a, Site::CasesFn),
        ("P.fst", Vec::from([subject]), b, Site::ProjFn),
    ] {
        let (value, form) = body(core, text)?;
        core.args.extend_from_slice(&args);
        let seen = core.fused(form, base).map(|(site, _)| site);
        assert!(seen.is_none_or(|seen| seen == site), "{text} {seen:?}");
        let head = core.expand(named(core, text)?, 0, value, base, None)?;
        let head = core.wrap(head.value(), base)?;
        let claim = |next| Claim::Fused {
            value,
            root: 0,
            base,
            pick: None,
            args: &args,
            next,
        };
        let (right, wrong) = (Next::Head(head), Next::Head(miss));
        let field = Next::Field(head);
        paired(core, &claim(&right), &[claim(&wrong), claim(&field)]);
    }
    let (value, _) = body(core, "P.fst")?;
    let (head, other) = (
        core.projection(name, 0, subject)?,
        core.projection(name, 1, subject)?,
    );
    let (_, first) = constant(core, "P.fst")?;
    let at = core.heap.apply(first, &[subject])?;
    let claim = |head| Claim::Selected {
        at,
        value,
        root: 0,
        head,
    };
    paired(core, &claim(head), &[claim(other)]);
    Ok(())
}

#[test]
fn every_claim_holds_on_the_truth_and_breaks_when_forged() -> Made<()> {
    within(DECLS, typing_claims)?;
    within(DECLS, fusion_claims)
}

#[test]
fn an_audit_leaves_the_audited_core_untouched() -> Made<()> {
    within(DECLS, |core| {
        let root = Scope::empty();
        let (term, value) = constant(core, "P.casesOn")?;
        let before = (core.steps, core.depth, core.heap.size(), core.args.clone());
        let held = core.caches.held();
        for _ in 0..8 {
            core.judge(Site::RecallValue, &Claim::Value(term, &root, value));
        }
        let after = (core.steps, core.depth, core.heap.size(), core.args.clone());
        assert_eq!(before, after);
        assert_eq!(held, core.caches.held());
        Ok(())
    })
}

fn panics(work: impl FnOnce()) -> bool {
    catch_unwind(AssertUnwindSafe(work)).is_err()
}

fn shared_terms(tables: &mut Tables) -> Option<(ExportId, ExportId)> {
    let levels = tables.intern_levels(&[])?;
    let [ty, a, pair] = ["A", "a", "G"].map(|text| tables.intern_name(text));
    let ty = tables.push_export(ExportNode::Const(ty?, levels))?;
    let a = tables.push_export(ExportNode::Const(a?, levels))?;
    let pair = tables.push_export(ExportNode::Const(pair?, levels))?;
    let vars = [0, 1].map(|idx| tables.push_export(ExportNode::BVar(idx)));
    let (x, y) = (vars[0]?, vars[1]?);
    let mut join = |left, right| {
        let half = tables.push_export(ExportNode::App(pair, left))?;
        tables.push_export(ExportNode::App(half, right))
    };
    let (one, two) = (join(x, y)?, join(y, x)?);
    let open = join(one, two)?;
    join(open, open)?;
    let inner = join(x, a)?;
    let nested = join(x, inner)?;
    let body = join(x, nested)?;
    let lam = tables.push_export(ExportNode::Lam(ty, body))?;
    tables.push_export(ExportNode::App(lam, lam))?;
    Some((open, lam))
}

#[test]
fn a_poisoned_cache_stops_the_checker() -> Made<()> {
    let mut session = opened(TWICE)?;
    let store = &mut session.own.store;
    let (open, lam) = shared_terms(store).ok_or("no terms")?;
    let resolve = |id| store.resolve_export(id).map(|found| TermId(found.0));
    let (Some(open), Some(lam)) = (resolve(open), resolve(lam)) else {
        return Err("unresolved".into());
    };
    let work = |core: &mut Core<'_>| -> Res<()> {
        core.flags |= FLAG_KEEN;
        let root = Scope::empty();
        let (_, ty) = constant(core, "A")?;
        let mut scope = root;
        for level in 0..2 {
            let local = core.heap.local(level, ty)?;
            scope = core.heap.bind(&scope, local)?;
        }
        let forged = core.heap.local(4, ty)?;
        let truth = core.eval(open, &scope)?;
        assert_eq!(core.eval(open, &scope), Ok(truth));
        let mut key = Key::EMPTY;
        core.heap.key(open, &scope, &mut key)?;
        core.caches.recall(&key, forged, Val::NONE);
        assert!(panics(|| {
            let _ = core.eval(open, &scope);
        }));
        let closed = core.heap.close(Shape::Lam, lam, &root)?;
        core.caches.fits.set(pair(closed.0, ty.0), 1);
        assert!(panics(|| {
            let _ = core.check_goal(lam, &root, ty, false);
        }));
        core.flags |= FLAG_VAST;
        core.caches.sights.note(
            lam,
            0,
            Found {
                value: Val::NONE,
                ty,
            },
        );
        assert!(panics(|| {
            let _ = core.check(lam, &root, false);
        }));
        let zero = core.levels.zero();
        let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
        core.caches
            .ranked
            .keep(pair(zero.0.min(one.0) | EQUAL_LEVELS, zero.0.max(one.0)), 1);
        assert!(panics(|| {
            let _ = core.levels_equal(zero, one);
        }));
        core.caches.ranked.keep(pair(one.0, zero.0), one.0);
        assert!(panics(|| {
            let _ = core.level_imax(one, zero);
        }));
        Ok(())
    };
    let mut found = Err(Fail::Invalid.into());
    session
        .checker
        .inside(&mut session.own.store, |core| found = work(core))
        .map_err(|err| format!("{err:?}"))?;
    found.map_err(|code| format!("{:?}", code.fail(0)))
}

#[test]
fn audited_libraries_reach_the_common_sites() -> Made<()> {
    drop(opened(&[FAMILIES, ARITHMETIC].concat())?);
    let found: Vec<String> = totals()
        .filter(|tally| tally.hits > 0 && tally.held > 0)
        .map(|tally| tally.name.into())
        .collect();
    for wanted in [
        "recall type",
        "recursor-headed fusion",
        "constructor-headed fusion",
    ] {
        assert!(found.iter().any(|name| name == wanted), "{found:?}");
    }
    Ok(())
}
