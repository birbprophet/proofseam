use alloc::vec::Vec;

use super::{Fail, LevelArena, LevelId, Memo, NameId, pair, subst};

fn compare(arena: &LevelArena, level: LevelId, names: &[NameId], args: &[LevelId]) {
    let mut reference = arena.clone();
    let expected = reference
        .subst_params(level, names, args)
        .ok_or_else(|| Fail::Nodes.into());
    for enabled in [true, false] {
        let mut actual = arena.clone();
        let mut cache = Memo::new(1 << 17, enabled);
        let result = subst(&mut actual, &mut cache, (level, 1, enabled), names, args);
        assert_eq!(result, expected, "arity={} enabled={enabled}", names.len());
        assert_eq!(actual.len(), reference.len());
        if let Ok(value) = result {
            assert_eq!(actual.get(value), reference.get(value));
            if enabled {
                assert_eq!(cache.get(pair(level.0, 1)), Some(pair(0, value.0)));
            }
        } else {
            assert_eq!(cache.held(), 0);
        }
    }
}

#[test]
fn shared_dags_and_leaves_match_linear_substitution_across_arities() -> Result<(), &'static str> {
    let mut arena = LevelArena::new();
    let zero = arena.zero();
    let one = arena.succ(zero).ok_or("one")?;
    let first = arena.param(NameId(1)).ok_or("first")?;
    let missing = arena.param(NameId(0)).ok_or("missing")?;
    let shared = arena.max(first, missing).ok_or("shared")?;
    let raised = arena.succ(shared).ok_or("raised")?;
    let branch = arena.imax(shared, raised).ok_or("branch")?;
    for count in [0, 1, 16, 17, 64, 4096] {
        let mut names: Vec<_> = (1..=count).map(NameId).collect();
        let mut args: Vec<_> = names.iter().map(|_| one).collect();
        let last = arena.param(NameId(count)).ok_or("last")?;
        let dag = arena.max(branch, last).ok_or("dag")?;
        for level in [first, last, missing, dag] {
            compare(&arena, level, &names, &args);
        }
        if count > 1 {
            *names.last_mut().ok_or("duplicate")? = NameId(1);
            *args.last_mut().ok_or("different binding")? = zero;
            compare(&arena, first, &names, &args);
            compare(&arena, dag, &names, &args);
        }
        args.push(zero);
        compare(&arena, dag, &names, &args);
        if count > 0 {
            args.truncate(names.len().saturating_sub(1));
            compare(&arena, dag, &names, &args);
        }
    }
    Ok(())
}
