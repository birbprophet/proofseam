use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write;

use super::super::constant::{Form, Kind};
use super::super::fail::{Code, Fail, Res};
use super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup, Verdict, renewed};
use super::super::state::{Core, Mode, Switches};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Val};
use super::{Next, Pick};
use crate::level::NameId;
use crate::limits::Limits;

const WIDTHS: [usize; 6] = [1, 7, 8, 63, 64, 65];
const SWITCHES: [Switches; 2] = [Switches::ALL, Switches::NONE];
const ROUNDS: usize = 6;

const FAMILIES: &str = r"
(axiom A () Type) (axiom Q () (-> A Type)) (axiom C () Prop) (axiom c0 () C)
(axiom x0 () A) (axiom x1 () A) (axiom x2 () A) (axiom q0 () (Q x0)) (axiom q1 () (Q x1))
(data P () 0 0 0 - Type ((P.mk 2 (-> A A P)))
  ((P.rec (u) n 1 1 ((m (-> P (S u))) (i (! (a A) (b A) (m (P.mk a b)))))
    (! (t P) (m t)) ((P.mk 2 (\ (a A) (b A) (i a b)))))))
(data N () 0 0 0 r Type ((N.z 0 N) (N.s 1 (-> N N)))
  ((N.rec (u) n 1 2 ((m (-> N (S u))) (z (m N.z)) (s (! (n N) (i (m n)) (m (N.s n)))))
    (! (t N) (m t)) ((N.z 0 z) (N.s 1 (\ (n N) (s n ((@ N.rec u) m z s n))))))))
(data E () 1 1 0 - (-> A A Prop) ((E.refl 0 (! (a A) (E a a))))
  ((E.rec (u) k 1 1 ((a A) (m (! (b A) (-> (E a b) (S u)))) (r (m a (E.refl a))))
    (! (b A) (h (E a b)) (m b h)) ((E.refl 0 r)))))
(axiom p0 () P) (axiom n0 () N) (axiom e0 () (E x0 x1))";

const DEFS: &str = r"
(def P.fst () (-> P A) (\ (p P) (. P 1 p)))
(def P.snd () (-> A P A) (\ (a A) (p P) (. P 0 p)))
(def P.casesOn () (-> A A A A) (\ (a A) (b A) (c A) b))
(def E.casesOn (u) (! (X (S u)) (-> X X X)) (\ (X (S u)) (a X) (b X) a))
(def N.add () (-> A A A) (\ (a A) (b A) x0))
(def P.swap () (-> A A P) (\ (a A) (b A) (P.mk b a)))
(def P.deep () (-> A P P) (\ (a A) (p P) (P.mk (P.fst p) (P.snd a p))))
(def N.casesOn () (-> N A A A) (\ (n N) (a A) (b A) ((@ N.rec 1) (\ (_ N) A) a (\ (k N) (i A) b) n)))
(def N.fold () (-> N A) (\ (n N) ((@ N.rec 1) (\ (_ N) A) x0 (\ (k N) (i A) (N.add i x1)) n)))
(def E.cast () (! (a A) (b A) (-> (E a b) A A))
  (\ (a A) (b A) (h (E a b)) (v A) ((@ E.rec 1) a (\ (b A) (h (E a b)) A) v b h)))
(def P.lets () (-> A P) (\ (a A) (let b A a (P.mk b a))))
(def P.beta () (-> A P) (\ (a A) ((\ (b A) (P.mk b a)) a)))
(def P.head () (! (f (-> A A P)) (-> A P)) (\ (f (-> A A P)) (a A) (f a a)))
(def P.none () P (P.mk x0 x1))
(def P.prf () (-> C P A) (\ (c C) (p P) (. P 0 p)))
(def P.wide () (-> A A A A A A A P A)
  (\ (a A) (b A) (c A) (d A) (e A) (f A) (g A) (p P) (. P 1 p)))
(def P.any (u) (! (X (S u)) (-> P A)) (\ (X (S u)) (p P) (. P 0 p)))
(thm C.keep () (-> C C C) (\ (a C) (b C) a))";

const NAMES: [&str; 18] = [
    "P.wide",
    "P.prf",
    "P.any",
    "P.fst",
    "P.snd",
    "P.casesOn",
    "E.casesOn",
    "N.add",
    "P.swap",
    "P.deep",
    "N.casesOn",
    "N.fold",
    "E.cast",
    "P.lets",
    "P.beta",
    "P.head",
    "P.none",
    "C.keep",
];

fn script(width: usize, tail: &str) -> Made<Script> {
    let (mut binds, mut names) = (String::new(), String::new());
    for at in 0..width {
        let _ = write!(binds, " (f{at} A)");
        let _ = write!(names, " f{at}");
    }
    let text = format!(
        "{FAMILIES}
(data W () 0 0 0 - Type ((W.mk {width} (!{binds} W)))
  ((W.rec (u) n 1 1 ((m (-> W (S u))) (i (!{binds} (m (W.mk{names})))))
    (! (t W) (m t)) ((W.mk {width} (\\{binds} (i{names})))))))
(def W.build () (!{binds} W) (\\{binds} (W.mk{names})))
{DEFS}
{tail}"
    );
    Script::parse(&text)
}

fn inside(script: &Script, work: impl FnOnce(&Core<'_>)) -> Made<()> {
    let mut session = Session::open(script, Setup::PLAIN).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    session
        .checker
        .inside(&mut session.own.store, |core| work(core))
        .map_err(|e| format!("{e:?}"))
}

fn named(core: &Core<'_>, text: &str) -> Res<NameId> {
    core.names.lookup(text).ok_or_else(|| Fail::Invalid.into())
}

fn konst(core: &mut Core<'_>, text: &str) -> Res<Val> {
    let name = named(core, text)?;
    core.heap.make(Cell::Const { name, levels: 0 })
}

fn applied(core: &mut Core<'_>, head: &str, args: &[&str]) -> Res<Val> {
    let mut made = konst(core, head)?;
    for arg in args {
        let arg = konst(core, arg)?;
        made = core.heap.app(made, arg)?;
    }
    Ok(made)
}

fn pool(core: &mut Core<'_>) -> Res<Vec<Val>> {
    let mut found = Vec::new();
    for name in ["x0", "x1", "x2", "p0", "n0", "e0", "N.z", "P.none"] {
        found.push(konst(core, name)?);
    }
    found.push(applied(core, "P.mk", &["x0", "x1"])?);
    found.push(applied(core, "P.swap", &["x0", "x1"])?);
    found.push(applied(core, "N.s", &["N.z"])?);
    found.push(applied(core, "E.refl", &["x0"])?);
    Ok(found)
}

#[derive(Clone, Copy, Debug)]
enum Way {
    Expand(Option<(&'static str, u32)>),
    Open,
    Run,
}

fn plain_expand(
    core: &mut Core<'_>,
    name: NameId,
    value: TermId,
    base: usize,
    pick: Option<Pick>,
) -> Res<Next> {
    let root = core.const_root(name, 0)?;
    let vars = core.heap.vars_len();
    let frame = core.heap.root_frame(root)?;
    let head = core.descend(value, frame, base, pick, Form::plain(value))?;
    core.heap.truncate_vars(vars);
    Ok(head)
}

fn plain_open(
    core: &mut Core<'_>,
    at: Val,
    name: NameId,
    value: TermId,
    method: usize,
) -> Res<Val> {
    let (base, arity) = (core.args.len(), core.arity(at));
    core.spread(at)?;
    if method == 0 || arity < method {
        return Ok(plain_expand(core, name, value, base, None)?.value());
    }
    core.args
        .truncate(base.saturating_add(arity.saturating_sub(method)));
    let prefix = core.heap.prefix(at, method)?;
    Ok(core
        .nested(|core, base| {
            core.spread(prefix)?;
            let head = plain_expand(core, name, value, base, None)?.value();
            core.run(head, base, Mode::Core, None)
        })?
        .value())
}

fn plain_run(core: &mut Core<'_>, at: Val) -> Res<Val> {
    let count = u64::try_from(core.arity(at)).map_err(|_| Fail::Nodes)?;
    let head = core.heap.head(at);
    core.nested(|core, base| {
        if head != at {
            core.tick()?;
            core.spend(count.saturating_sub(1))?;
            core.heap.extend_args(at, &mut core.args)?;
        }
        core.run(head, base, Mode::Full, None)
    })
    .map(Next::value)
}

type Seen = (Res<(bool, Val)>, Vec<Val>, [u64; 5]);

#[derive(Clone, Copy, Debug)]
enum Cap {
    Free,
    Steps(u64),
    Depth(u32),
    Slots(u32),
    Frames(u32),
}

struct Probe<'t> {
    text: &'t str,
    seed: u64,
    count: usize,
    way: Way,
    on: Switches,
}

fn watch(base: &Core<'_>, probe: &Probe<'_>, cap: Cap, plain: bool) -> Res<Seen> {
    let mut core = Core::new(base.tables, base.library, LIMITS, probe.on, base.v320, None);
    core.look_back(base.visible);
    core.set_erase(true);
    let name = named(&core, probe.text)?;
    let (value, method) = match core.constant(name).map(|c| c.kind) {
        Some(Kind::Definition { value, method, .. }) => (value, usize::from(method)),
        Some(Kind::Theorem { value }) => (value, 0),
        _ => return Err(Fail::Invalid.into()),
    };
    let mut random = Random::new(probe.seed);
    let pool = pool(&mut core)?;
    let args: Vec<Val> = (0..probe.count)
        .filter_map(|_| random.pick(&pool).ok())
        .collect();
    let head = core.heap.make(Cell::Const { name, levels: 0 })?;
    let at = core.heap.apply(head, &args)?;
    let size = u32::try_from(core.heap.size()).map_err(|_| Fail::Nodes)?;
    match cap {
        Cap::Free => {}
        Cap::Steps(more) => {
            core.ceiling = core.steps.saturating_add(more);
            core.limits.max_steps = core.ceiling;
        }
        Cap::Depth(more) => core.limits.max_depth = core.depth.saturating_add(more),
        Cap::Slots(more) => core.heap.set_max_nodes_for_test(size.saturating_add(more)),
        Cap::Frames(most) => core.limits.max_nodes = most,
    }
    let found = match probe.way {
        Way::Expand(pick) => {
            let pick = match pick {
                Some((family, idx)) => Some(Pick {
                    name: named(&core, family)?,
                    idx,
                }),
                None => None,
            };
            let under = konst(&mut core, "x2")?;
            core.args.push(under);
            core.args.extend(&args);
            if plain {
                plain_expand(&mut core, name, value, 1, pick)
            } else {
                core.expand(name, 0, value, 1, pick)
            }
            .map(|next| match next {
                Next::Head(at) => (false, at),
                Next::Field(at) => (true, at),
            })
        }
        Way::Run if plain => plain_run(&mut core, at).map(|at| (false, at)),
        Way::Run => core
            .nested(|core, base| core.run(at, base, Mode::Full, None))
            .map(|next| (false, next.value())),
        Way::Open if plain => plain_open(&mut core, at, name, value, method).map(|at| (false, at)),
        Way::Open => core
            .opened_by(at, name, 0, value, method)
            .map(|at| (false, at)),
    };
    let spent = [
        core.steps,
        u64::try_from(core.heap.size()).unwrap_or(u64::MAX),
        u64::from(core.depth),
        u64::from(core.elided_depth),
        u64::try_from(core.outer_eval_frames).unwrap_or(u64::MAX),
    ];
    let args = if found.is_ok() {
        core.args.clone()
    } else {
        Vec::new()
    };
    Ok((found, args, spent))
}

fn agree(base: &Core<'_>, probe: &Probe<'_>, cap: Cap) -> Seen {
    let label = format!(
        "{} seed={} count={} {:?} {:?} {cap:?}",
        probe.text, probe.seed, probe.count, probe.way, probe.on
    );
    let (fused, plain) = (
        watch(base, probe, cap, false),
        watch(base, probe, cap, true),
    );
    assert_eq!(fused, plain, "{label}");
    fused.unwrap_or_else(|code| (Err(code), Vec::new(), [0; 5]))
}

fn sweep(base: &Core<'_>, probe: &Probe<'_>) {
    let (free, _, spent) = agree(base, probe, Cap::Free);
    assert!(free.is_ok(), "{} {free:?}", probe.text);
    for more in 0..=spent.first().copied().unwrap_or(0).saturating_add(1) {
        let (found, ..) = agree(base, probe, Cap::Steps(more));
        assert!(matches!(found, Ok(_) | Err(Code::STEPS)), "{found:?}");
    }
    for more in 0..=6 {
        for cap in [Cap::Depth(more), Cap::Slots(more), Cap::Frames(more)] {
            let (found, ..) = agree(base, probe, cap);
            assert!(!matches!(found, Err(Code::STEPS)), "{cap:?}");
        }
    }
}

#[test]
fn fused_unfolding_matches_plain_unfolding_at_every_budget() -> Made<()> {
    inside(&script(3, "")?, |base| {
        let picks = [
            None,
            Some(("P", 0)),
            Some(("P", 1)),
            Some(("P", 2)),
            Some(("W", 1)),
        ];
        for on in SWITCHES {
            for text in NAMES {
                for count in 0..=9 {
                    for round in 0..ROUNDS {
                        let seed = u64::try_from(round).unwrap_or(0).saturating_add(1);
                        let ways = picks
                            .map(Way::Expand)
                            .into_iter()
                            .chain([Way::Open, Way::Run]);
                        for way in ways {
                            let probe = Probe {
                                text,
                                seed,
                                count,
                                way,
                                on,
                            };
                            let (found, ..) = agree(base, &probe, Cap::Free);
                            if round == 0 && found.is_ok() {
                                sweep(base, &probe);
                            }
                        }
                    }
                }
            }
        }
    })
}

#[test]
fn constructor_wrappers_charge_the_whole_spine_at_every_width() -> Made<()> {
    for width in WIDTHS {
        inside(&script(width, "")?, |base| {
            for on in SWITCHES {
                for idx in [0, width.saturating_sub(1), width] {
                    let idx = u32::try_from(idx).unwrap_or(u32::MAX);
                    for count in [width.saturating_sub(1), width, width.saturating_add(1)] {
                        sweep(
                            base,
                            &Probe {
                                text: "W.build",
                                seed: 3,
                                count,
                                way: Way::Expand(Some(("W", idx))),
                                on,
                            },
                        );
                    }
                }
            }
        })?;
    }
    Ok(())
}

#[test]
fn forms_describe_exactly_the_lambda_body_and_its_spine() -> Made<()> {
    for width in WIDTHS {
        inside(&script(width, "")?, |base| {
            for text in NAMES.into_iter().chain(["W.build"]) {
                let constant = named(base, text).ok().and_then(|name| base.constant(name));
                assert!(constant.is_some(), "{text} is missing");
                let Some(constant) = constant else {
                    continue;
                };
                let (mut body, mut binders) = (constant.form.body, 0_u16);
                if let Kind::Definition { value, .. } | Kind::Theorem { value } = constant.kind {
                    body = value;
                    while let Node::Lam(_, inner, _) = base.node(body) {
                        (body, binders) = (inner, binders.saturating_add(1));
                    }
                }
                let (mut head, mut spine) = (body, 0_u16);
                while let Node::App(f, _, _) = base.node(head) {
                    (head, spine) = (f, spine.saturating_add(1));
                }
                let form = constant.form;
                assert_eq!((form.body, form.binders), (body, binders), "{text}");
                let known = if spine > 64 { 0 } else { spine };
                assert_eq!(form.spine, known, "{text}");
                assert_eq!(form.walked(body), known != 0, "{text}");
                assert!(!form.walked(head) || head == body, "{text}");
                if known != 0
                    && let Node::Const { name, .. } = base.node(head)
                {
                    assert_eq!(form.head, name, "{text}");
                }
            }
        })?;
    }
    Ok(())
}

fn verdict(tail: &str, switches: Switches, limits: Limits) -> Made<Verdict> {
    let script = script(3, tail)?;
    let setup = Setup {
        switches,
        limits,
        ..Setup::PLAIN
    };
    Ok(Verdict::from(&renewed(&script, setup)))
}

#[test]
fn misleading_names_and_unread_arguments_never_change_a_verdict() -> Made<()> {
    let cases = [
        ("(def ok () (Q (P.fst (P.mk x0 x1))) q1)", true),
        ("(def no () (Q (P.fst (P.mk x0 x1))) q0)", false),
        ("(def ok () (Q (P.snd x2 (P.mk x0 x1))) q0)", true),
        ("(def no () (Q (P.snd x2 (P.mk x0 x1))) q1)", false),
        ("(def ok () (Q (P.casesOn x2 x1 x0)) q1)", true),
        ("(def no () (Q (P.casesOn x2 x1 x0)) q0)", false),
        ("(def ok () (Q (. P 0 (P.swap x0 x1))) q1)", true),
        ("(def no () (Q (. P 0 (P.swap x0 x1))) q0)", false),
        ("(def ok () (Q (N.casesOn (N.s n0) x0 x1)) q1)", true),
        ("(def no () (Q (N.casesOn (N.s n0) x0 x1)) q0)", false),
        ("(def no () (Q (N.casesOn n0 x1 x1)) q1)", false),
        ("(def ok () (Q (E.cast x0 x0 (E.refl x0) x1)) q1)", true),
        ("(def no () (Q (E.cast x0 x1 e0 x1)) q1)", false),
        ("(def ok () (Q (N.add x1 x2)) q0)", true),
        ("(def no () (Q (N.add x1 q0)) q0)", false),
        ("(def no () (Q (N.add A x2)) q0)", false),
        ("(def no () (Q (P.casesOn n0 x1 x0)) q1)", false),
        ("(def no () (Q (P.snd p0 (P.mk x0 x1))) q0)", false),
        ("(def no () (Q (P.fst n0)) q1)", false),
    ];
    for (tail, sound) in cases {
        for on in SWITCHES {
            let wanted = if sound {
                Verdict::Accept
            } else {
                Verdict::Reject
            };
            let found = verdict(tail, on, LIMITS)?;
            assert!(found.agrees(wanted), "{tail} {on:?}");
            assert_eq!(matches!(found, Verdict::Accept), sound, "{tail} {on:?}");
        }
    }
    Ok(())
}
