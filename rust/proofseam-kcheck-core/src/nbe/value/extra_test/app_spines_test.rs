use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::super::super::super::fail::{Code, Fail};
use super::super::super::super::source::Source;
use super::super::super::super::table::{index, split};
use super::super::super::{Cell, FLAT_APP_LIMIT, Heap, SHORT_APP, Val, hash_app_n};
use super::super::NODES;
use crate::level::LevelId;

#[test]
fn intern_app_arity_and_apply_more_match_reference_model() -> Result<(), Code> {
    use alloc::collections::BTreeMap;

    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let mut model: BTreeMap<(u32, Vec<u32>), Val> = BTreeMap::new();
    let mut heads = Vec::new();
    for i in 0..8_u32 {
        heads.push(heap.make(Cell::Sort(LevelId(i)))?);
    }
    let first_head = heads.first().copied().ok_or(Fail::Invalid)?;
    let mut atoms = Vec::new();
    for i in 0..24_u32 {
        atoms.push(heap.local(i, first_head)?);
    }
    let mut rng = 0x1234_5678_9abc_def0_u64;
    let mut next = |bound: usize| -> usize {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        usize::try_from(rng % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    };
    for step in 0..2_000_u32 {
        let func = heads.get(next(heads.len())).copied().ok_or(Fail::Invalid)?;
        let arity = match next(12) {
            0 => 0,
            1..=3 => 1,
            4..=6 => 2,
            7 => 3,
            8 => 5,
            9 => 17,
            10 => 64,
            _ => 73,
        };
        let mut args = Vec::with_capacity(arity);
        for _ in 0..arity {
            args.push(atoms.get(next(atoms.len())).copied().ok_or(Fail::Invalid)?);
        }
        let direct = heap.apply(func, &args)?;
        if arity == 0 {
            assert_eq!(direct, func);
            continue;
        }
        let key = (func.0, args.iter().map(|v| v.0).collect::<Vec<_>>());
        match model.get(&key).copied() {
            Some(prev) => assert_eq!(direct, prev, "step {step} arity {arity}"),
            None => {
                model.insert(key, direct);
            }
        }
        assert_eq!(heap.head(direct), func);
        let mut collected = Vec::new();
        heap.extend_args(direct, &mut collected)?;
        assert_eq!(collected.as_slice(), args.as_slice());
        assert_eq!(heap.app_arity(direct), args.len());
        if arity <= FLAT_APP_LIMIT {
            assert_eq!(heap.args(direct), args.as_slice());
        } else {
            assert!(matches!(heap.cell(direct), Cell::AppStep { .. }));
        }
        let expected_level = args
            .iter()
            .fold(heap.level(func), |acc, &v| acc.max(heap.level(v)));
        assert_eq!(heap.level(direct), expected_level);

        if let &[single] = args.as_slice() {
            assert_eq!(heap.app(func, single)?, direct);
        } else {
            let split = 1 + next(arity - 1);
            let (front, back) = args.split_at(split);
            let partial = heap.apply(func, back)?;
            let chained = if let &[single] = front {
                heap.app(partial, single)?
            } else {
                heap.apply(partial, front)?
            };
            assert_eq!(chained, direct, "apply_more mismatch at step {step}");
            assert_eq!(heap.prefix(direct, back.len())?, partial);
        }
    }

    let mut tight = Heap::new(&source, 8, true, true);
    let h = tight.make(Cell::Sort(LevelId(0)))?;
    let a = tight.local(1, h)?;
    let b = tight.local(2, h)?;
    let c = tight.local(3, h)?;
    let _ = tight.apply(h, &[a, b, c, a, b, c, a, b])?;
    let before = (tight.slots.len(), tight.args.len(), tight.tables_size());
    assert_eq!(tight.app(h, a), Err(Fail::Nodes.into()));
    assert_eq!(tight.apply(h, &[a, b]), Err(Fail::Nodes.into()));
    assert_eq!(tight.apply(h, &[a, b, c, b]), Err(Fail::Nodes.into()));
    assert_eq!(
        (tight.slots.len(), tight.args.len(), tight.tables_size()),
        before
    );
    Ok(())
}

fn colliding<const N: usize>(head: Val, values: &[Val]) -> Vec<[[Val; N]; 2]> {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut seen: BTreeMap<u32, [Val; N]> = BTreeMap::new();
    let mut found = Vec::new();
    for _ in 0..1 << 18 {
        let args = core::array::from_fn(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let at = index(split(state).0) & values.len().wrapping_sub(1);
            values.get(at).copied().unwrap_or(head)
        });
        if let Some(other) = seen.insert(hash_app_n(head, &args), args)
            && other != args
        {
            found.push([other, args]);
        }
    }
    found
}

fn keep_apart<const N: usize>(heap: &mut Heap<'_>, values: &[Val]) -> Result<(), Code> {
    let &function = values.first().ok_or(Fail::Invalid)?;
    let collisions = colliding::<N>(function, values);
    assert!(!collisions.is_empty(), "no collision at arity {N}");
    for both in collisions {
        let mut made = Vec::new();
        for args in both {
            let mut padded = [function; SHORT_APP];
            for (slot, arg) in padded.iter_mut().zip(args) {
                *slot = arg;
            }
            let value = heap.apply_short(function, &padded, N)?;
            assert_eq!(heap.args(value), args);
            assert_eq!(heap.apply(function, &args)?, value);
            made.push(value);
        }
        assert_ne!(made.first(), made.last(), "{both:?}");
    }
    Ok(())
}

#[test]
fn spines_with_equal_hashes_stay_apart_at_every_short_arity() -> Result<(), Code> {
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let values = (0..1 << 10)
        .map(|level| heap.make(Cell::Sort(LevelId(level))))
        .collect::<Result<Vec<_>, _>>()?;
    keep_apart::<3>(&mut heap, &values)?;
    keep_apart::<4>(&mut heap, &values)?;
    keep_apart::<5>(&mut heap, &values)?;
    keep_apart::<6>(&mut heap, &values)?;
    keep_apart::<7>(&mut heap, &values)
}

#[test]
fn full_heap_slots_refuse_app_arities_atomically() -> Result<(), Code> {
    let source = Source::new(NODES);
    let mut slot_tight = Heap::new(&source, 6, true, true);
    let sh = slot_tight.make(Cell::Sort(LevelId(0)))?;
    let sa = slot_tight.local(1, sh)?;
    let sb = slot_tight.local(2, sh)?;
    let sc = slot_tight.local(3, sh)?;
    let _ = slot_tight.app(sh, sa)?;
    let sbefore = (
        slot_tight.slots.len(),
        slot_tight.args.len(),
        slot_tight.tables_size(),
    );
    assert_eq!(slot_tight.app(sh, sb), Err(Fail::Nodes.into()));
    assert_eq!(slot_tight.apply(sh, &[sb, sc]), Err(Fail::Nodes.into()));
    assert_eq!(slot_tight.apply(sh, &[sb, sc, sa]), Err(Fail::Nodes.into()));
    assert_eq!(
        (
            slot_tight.slots.len(),
            slot_tight.args.len(),
            slot_tight.tables_size()
        ),
        sbefore
    );
    Ok(())
}

#[test]
fn the_last_difference_matches_a_walk_and_refuses_uneven_arguments() -> Result<(), Code> {
    let source = Source::new(NODES);
    let mut heap = Heap::new(&source, NODES, true, true);
    let sort = heap.make(Cell::Sort(LevelId(0)))?;
    let atoms = [heap.local(0, sort)?, heap.local(1, sort)?];
    let mut rng = 0x2545_f491_4f6c_dd1d_u64;
    let mut pick = |bound: usize| {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        usize::try_from(rng % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    };
    let mut apart = 0_usize;
    for _ in 0..600 {
        let width = 1 + pick(FLAT_APP_LIMIT);
        let own: Vec<Val> = (0..width)
            .filter_map(|_| atoms.get(pick(2)).copied())
            .collect();
        let mut other = own.clone();
        for _ in 0..pick(4) {
            if let (Some(slot), Some(&atom)) = (other.get_mut(pick(width)), atoms.get(pick(2))) {
                *slot = atom;
            }
        }
        let (left, right) = (heap.apply(sort, &own)?, heap.apply(sort, &other)?);
        assert!(heap.both_flat(left, right, width) && !heap.both_flat(left, right, width + 1));
        for until in 0..=width {
            let wanted = (0..until).rev().find_map(|at| {
                let (&x, &y) = own.get(at).zip(other.get(at))?;
                (x != y).then_some((at, x, y))
            });
            assert_eq!(heap.last_apart(left, right, until)?, wanted);
            apart = apart.saturating_add(usize::from(wanted.is_some()));
        }
        let wide = heap.last_apart(left, right, width + 1);
        assert_eq!(wide, Err(Fail::Invalid.into()));
        assert_eq!(heap.last_apart(left, sort, 1), Err(Fail::Invalid.into()));
    }
    assert!(apart > 1_000, "{apart}");
    Ok(())
}
