use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{Made, Script, Session};
use super::super::super::state::Core;
use super::super::super::term::{Node, TermId};
use super::super::mentions_cached;
use super::{
    DEEP_LIMITS, DEEP_V320, base_term, mk_const, push_node, set_v320_flags, v320_box_flags,
};
use crate::expr::{ExportNode, Literal};
use crate::level::NameId;
use crate::nat::Nat;

struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    const fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        let denom = u64::try_from(upper).unwrap_or(1);
        let rem = self.next_u64().checked_rem(denom).unwrap_or(0);
        usize::try_from(rem).unwrap_or(0)
    }
}

fn mentions_ref(core: &mut Core<'_>, root: TermId, names: &[NameId]) -> Res<bool> {
    let mut todo = Vec::from([root]);
    let mut seen = BTreeSet::new();
    while let Some(term) = todo.pop() {
        if !seen.insert(term) {
            continue;
        }
        core.tick()?;
        match core.node(term) {
            Node::Const { name, .. } => {
                if names.contains(&name) {
                    return Ok(true);
                }
            }
            Node::App(a, b, _) | Node::Lam(a, b, _) | Node::Pi(a, b, _) => todo.extend([a, b]),
            Node::Let(a, b, c) => todo.extend([a, b, c]),
            Node::Proj { value, .. } => todo.push(value),
            Node::BVar(_)
            | Node::FVar { .. }
            | Node::Sort(_)
            | Node::Nat(_)
            | Node::Str(_)
            | Node::Bytes(_) => {}
        }
    }
    Ok(false)
}

fn base_script() -> Made<Script> {
    let mut script = Script::parse(
        "(axiom A () Type)\n\
         (axiom P () (-> A Type))\n\
         (axiom Target1 () Type)\n\
         (axiom Target2 () Type)\n\
         (axiom defaultA () A)\n\
         (axiom Wrap () (-> Type Type))\n\
         (data Box () 1 0 0 - (-> Type Type)\n\
         ((Box.mk 1 (! (X Type) (x X) (Box X))))\n\
         ((Box.rec (u) n 1 1 ((X Type) (m (-> (Box X) (S u))) (h (! (x X) (m (Box.mk X x)))))\n\
         (! (t (Box X)) (m t))\n\
         ((Box.mk 1 (\\ (x X) (h x)))))))\n",
    )?;
    set_v320_flags(&mut script, "Box", v320_box_flags());
    Ok(script)
}

#[derive(Clone, Copy)]
struct DagAtoms {
    t1: TermId,
    t2: TermId,
    a_term: TermId,
    p_term: TermId,
    box_id: NameId,
    box_term: TermId,
    default_a: TermId,
    nat_term: TermId,
    str_term: TermId,
    bytes_term: TermId,
}

fn build_random_dag(
    core: &mut Core<'_>,
    rng: &mut Rng,
    pool_size: usize,
    atoms: DagAtoms,
) -> Res<Vec<TermId>> {
    let DagAtoms {
        t1,
        t2,
        a_term,
        p_term,
        box_id,
        box_term,
        default_a,
        nat_term,
        str_term,
        bytes_term,
    } = atoms;
    let sort0 = core.make(Node::Sort(core.levels.zero()))?;
    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let sort1_term = core.make(Node::Sort(sort1))?;
    let bv0 = core.make(Node::BVar(0))?;
    let bv1 = core.make(Node::BVar(1))?;
    let fvar = core.var(a_term)?;
    let mut pool = vec![
        a_term, p_term, box_term, default_a, sort0, sort1_term, bv0, bv1, fvar, nat_term, str_term,
        bytes_term,
    ];
    if rng.below(2) == 1 {
        pool.push(t1);
    }
    if rng.below(2) == 1 {
        pool.push(t2);
    }
    for _ in 0..pool_size {
        let len = pool.len();
        let x = *pool.get(rng.below(len)).ok_or(Fail::Invalid)?;
        let y = *pool.get(rng.below(len)).ok_or(Fail::Invalid)?;
        let z = *pool.get(rng.below(len)).ok_or(Fail::Invalid)?;
        let next = match rng.below(7) {
            0 => core.app(x, y)?,
            1 => core.app(x, x)?,
            2 => core.make(Node::lam(x, y))?,
            3 => core.make(Node::pi(x, y))?,
            4 => core.make(Node::Let(x, y, z))?,
            5 => core.make(Node::Proj {
                name: box_id,
                idx: 0,
                value: x,
            })?,
            _ => {
                let target = if rng.below(3) == 0 {
                    t1
                } else if rng.below(2) == 0 {
                    t2
                } else {
                    a_term
                };
                core.app(x, target)?
            }
        };
        pool.push(next);
    }
    Ok(pool)
}

fn check_aborted_walk(core: &mut Core<'_>, root: TermId, names: &[NameId]) -> Res<()> {
    let mut fresh_cache = BTreeMap::new();
    core.limits.max_steps = 3;
    core.ceiling = 3;
    core.steps = 0;
    let aborted = mentions_cached(core, root, names, &mut fresh_cache);
    core.limits = DEEP_LIMITS;
    core.ceiling = DEEP_LIMITS.max_steps;
    core.steps = 0;
    let expected = mentions_ref(core, root, names)?;
    if let Ok(val) = aborted {
        assert_eq!(val, expected);
    } else {
        assert_eq!(aborted.err(), Some(Code::STEPS));
    }
    core.steps = 0;
    assert_eq!(
        mentions_cached(core, root, names, &mut fresh_cache)?,
        expected
    );
    Ok(())
}

#[test]
fn mentions_cached_matches_reference_across_random_dags_and_aborted_walks() -> Made<()> {
    let script = base_script()?;
    let mut session = Session::open(&script, DEEP_V320).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let nat_lit = session
        .own
        .store
        .intern_nat(Nat::from(0_u64))
        .ok_or_else(|| String::from("intern nat failed"))?;
    let nat_id = push_node(&mut session, ExportNode::Lit(nat_lit))?;
    let str_lit = session
        .own
        .store
        .intern_text("k")
        .ok_or_else(|| String::from("intern str failed"))?;
    let str_id = push_node(&mut session, ExportNode::Lit(Literal::Str(str_lit)))?;
    let bytes_lit = session
        .own
        .store
        .intern_text("00")
        .ok_or_else(|| String::from("intern bytes failed"))?;
    let bytes_id = push_node(&mut session, ExportNode::Lit(Literal::Bytes(bytes_lit)))?;
    let mut out = Ok(());
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let res: Res<()> = (|| {
                core.reset();
                core.limits = DEEP_LIMITS;
                core.ceiling = DEEP_LIMITS.max_steps;
                let (t1_id, t1_term) = mk_const(core, "Target1")?;
                let (t2_id, t2_term) = mk_const(core, "Target2")?;
                let (_, a_term) = mk_const(core, "A")?;
                let (_, p_term) = mk_const(core, "P")?;
                let (box_id, box_term) = mk_const(core, "Box")?;
                let (_, default_a) = mk_const(core, "defaultA")?;
                let nat_term = base_term(nat_id);
                let str_term = base_term(str_id);
                let bytes_term = base_term(bytes_id);

                let target_sets: [Vec<NameId>; 4] =
                    [Vec::new(), vec![t1_id], vec![t2_id], vec![t1_id, t2_id]];

                for seed in 1_u64..=12 {
                    let mut rng = Rng::new(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
                    let pool = build_random_dag(
                        core,
                        &mut rng,
                        64,
                        DagAtoms {
                            t1: t1_term,
                            t2: t2_term,
                            a_term,
                            p_term,
                            box_id,
                            box_term,
                            default_a,
                            nat_term,
                            str_term,
                            bytes_term,
                        },
                    )?;
                    for names in &target_sets {
                        let mut cache = BTreeMap::new();
                        for &term in pool.iter().rev() {
                            core.limits = DEEP_LIMITS;
                            core.ceiling = DEEP_LIMITS.max_steps;
                            core.steps = 0;
                            let expected = mentions_ref(core, term, names)?;
                            let ref_steps = core.steps;

                            core.steps = 0;
                            let fresh_actual =
                                mentions_cached(core, term, names, &mut BTreeMap::new())?;
                            assert_eq!(fresh_actual, expected, "seed={seed} names={names:?}");
                            assert!(
                                core.steps <= ref_steps,
                                "fresh steps exceeded ref: seed={seed} {} > {ref_steps}",
                                core.steps
                            );

                            core.steps = 0;
                            let actual = mentions_cached(core, term, names, &mut cache)?;
                            assert_eq!(actual, expected, "seed={seed} names={names:?}");
                            assert_eq!(cache.get(&term).copied(), Some(expected));

                            core.steps = 0;
                            let hit = mentions_cached(core, term, names, &mut cache)?;
                            assert_eq!(hit, expected);
                            assert_eq!(core.steps, 0);
                        }

                        if let Some(&last) = pool.last() {
                            check_aborted_walk(core, last, names)?;
                        }
                    }
                }
                Ok(())
            })();
            out = res;
        })
        .map_err(|e| format!("{e:?}"))?;
    out.map_err(|code| format!("{code:?}"))
}
