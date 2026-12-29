use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::fail::{Fail, Res};
use super::super::model::script::{Made, Random, Script, Session, Setup};
use super::super::state::{Core, Switches};
use crate::level::{Level, LevelId, NameId};

const FAMILY: &str = "\
    (axiom none () Type) (axiom one (u) (S (s u))) (axiom same (u) (S (s (s u))))\n\
    (axiom other (v) (S (s v))) (axiom two (u v) (S (s u))) (axiom swapped (v u) (S (s u)))\n\
    (axiom three (u v w) (S (s w))) (def mine (u v) (S (s (s u))) (S (s u)))\n";

fn wanted(core: &mut Core<'_>, name: NameId, levels: &[LevelId], list: u32) -> Res<u32> {
    let constant = *core.constant(name).ok_or(Fail::Unknown(name))?;
    let names = core.params(constant.params)?.to_vec();
    assert_eq!(names.len(), constant.arity);
    if levels.len() != constant.arity {
        let count = u32::try_from(levels.len()).unwrap_or(u32::MAX);
        return Err(Fail::Arity(name, count).into());
    }
    if levels.iter().any(|&at| core.levels.get(at).is_none()) {
        return Err(Fail::Invalid.into());
    }
    let own =
        |(&level, &name): (&LevelId, &NameId)| core.levels.get(level) == Some(Level::Param(name));
    if levels.iter().zip(&names).all(own) {
        return Ok(0);
    }
    let root = core.heap.root(constant.params, list)?;
    assert_eq!(core.heap.root_parts(root), Some((constant.params, list)));
    assert_ne!(root, 0);
    Ok(root)
}

fn walk(core: &mut Core<'_>, seed: u64) -> Made<[usize; 3]> {
    let fail = |err| -> String { format!("{seed}: {err:?}") };
    let mut random = Random::new(seed);
    let names: Vec<NameId> = (0..400)
        .map(NameId)
        .filter(|&name| core.constant(name).is_some())
        .collect();
    let mut pool = Vec::from([core.levels.zero()]);
    for &name in &names {
        let params = core.constant(name).map_or(0, |found| found.params);
        for param in core.params(params).map_err(fail)?.to_vec() {
            let level = core.levels.param(param).ok_or("param")?;
            pool.push(level);
            pool.push(core.levels.succ(level).ok_or("succ")?);
        }
    }
    let mut lists = Vec::from([(Vec::new(), 0)]);
    let mut counts = [0_usize; 3];
    for _ in 0..600 {
        if random.below(80) == 0 {
            core.reset();
        }
        let (levels, list) = if random.below(3) == 0 {
            let mut levels = Vec::new();
            for _ in 0..random.below(4) {
                levels.push(random.pick(&pool)?);
            }
            if random.below(12) == 0 {
                levels.push(LevelId(u32::MAX >> 4));
            }
            let list = core.heap.terms.level_list(&levels).map_err(fail)?;
            lists.push((levels.clone(), list));
            (levels, list)
        } else {
            random.pick(&lists)?
        };
        let name = random.pick(&names)?;
        let found = core.const_root(name, list);
        let known = wanted(core, name, &levels, list);
        assert_eq!(found, known, "{seed} {name:?} {levels:?}");
        assert_eq!(core.const_root(name, list), known);
        let kind = match known {
            Err(_) => 0,
            Ok(0) => 1,
            Ok(_) => 2,
        };
        if let Some(count) = counts.get_mut(kind) {
            *count = count.saturating_add(1);
        }
    }
    Ok(counts)
}

#[test]
fn constant_roots_match_their_definition_across_resets_and_shared_lists() -> Made<()> {
    let script = Script::parse(FAMILY)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..Setup::PLAIN
        };
        let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        for seed in 0..40 {
            let mut out = Err(String::from("not entered"));
            session
                .checker
                .inside(&mut session.own.store, |core| out = walk(core, seed))
                .map_err(|err| format!("{err:?}"))?;
            assert!(out?.iter().all(|&count| count > 10));
        }
    }
    Ok(())
}
