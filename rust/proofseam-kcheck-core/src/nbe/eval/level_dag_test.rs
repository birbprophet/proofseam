use alloc::vec::Vec;

use super::{Fail, HELD, Level, LevelArena, LevelId, Memo, NameId, Stack, pair, subst};

fn check_parts(
    arena: &LevelArena,
    cache: &Memo,
    level: LevelId,
    names: &[NameId],
    args: &[LevelId],
) {
    let mut wanted = arena.clone();
    let mut parts = Vec::from([level]);
    let mut met = Vec::new();
    while let Some(part) = parts.pop() {
        if met.contains(&part) {
            continue;
        }
        met.push(part);
        match arena.get(part) {
            Some(Level::Succ(inner)) => parts.push(inner),
            Some(Level::Max(left, right) | Level::IMax(left, right)) => {
                parts.extend([left, right]);
            }
            Some(Level::Zero | Level::Param(_)) | None => {}
        }
        let value = wanted.subst_params(part, names, args);
        let known = cache.find(pair(part.0, 1)).map(LevelId);
        assert_eq!(
            known.and_then(|at| wanted.get(at)),
            value.and_then(|at| wanted.get(at)),
            "{part:?}"
        );
        assert!(known.is_some(), "{part:?}");
    }
    assert_eq!(cache.held(), met.len());
}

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
                if !names.is_empty() {
                    check_parts(arena, &cache, level, names, args);
                }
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

#[test]
fn stacks_match_a_vector_and_refuse_without_losing_what_they_hold() {
    for seed in 0..200_u32 {
        let mut stack = Stack::new(0_u32);
        let mut model = Vec::new();
        let mut state = seed.wrapping_mul(0x9e37_79b9) | 1;
        for _ in 0..400 {
            state ^= state.wrapping_shl(13);
            state ^= state.wrapping_shr(17);
            state ^= state.wrapping_shl(5);
            match state.wrapping_shr(3) % 8 {
                0..=4 => {
                    assert_eq!(stack.push(state), Ok(()));
                    model.push(state);
                }
                5 if model.len() >= HELD => {
                    let refused = stack.spill_with(state, |_| false);
                    assert_eq!(refused, Err(Fail::Nodes.into()));
                }
                _ => assert_eq!(stack.pop(), model.pop()),
            }
        }
        while let Some(value) = model.pop() {
            assert_eq!(stack.pop(), Some(value));
        }
        assert_eq!(stack.pop(), None);
    }
}

#[test]
fn substitution_deeper_than_the_held_stack_matches_linear_substitution() -> Result<(), &'static str>
{
    let mut arena = LevelArena::new();
    let first = arena.param(NameId(1)).ok_or("first")?;
    let second = arena.param(NameId(2)).ok_or("second")?;
    let zero = arena.zero();
    let one = arena.succ(zero).ok_or("one")?;
    let names = [NameId(1), NameId(2)];
    let (mut left, mut right) = (first, first);
    for depth in 1..=HELD.saturating_mul(6) {
        let raised = arena.succ(left).ok_or("raised")?;
        left = if depth & 1 == 0 {
            arena.max(raised, second).ok_or("max")?
        } else {
            arena.imax(raised, second).ok_or("imax")?
        };
        right = arena.max(second, right).ok_or("right")?;
        right = arena.succ(right).ok_or("right")?;
        let both = arena.imax(left, right).ok_or("both")?;
        let grounded = arena.max(both, one).ok_or("grounded")?;
        for level in [left, right, both, grounded] {
            compare(&arena, level, &names, &[one, zero]);
            compare(&arena, level, &names, &[second, first]);
        }
    }
    Ok(())
}
