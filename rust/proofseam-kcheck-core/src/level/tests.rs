use alloc::boxed::Box;
use alloc::vec::Vec;

use super::{Level, LevelArena, LevelId, NameId};
use crate::limits::Limits;

#[derive(Clone, Debug, Eq, PartialEq)]
enum Term {
    Zero,
    Param(u32),
    Succ(Box<Self>),
    Max(Box<Self>, Box<Self>),
    IMax(Box<Self>, Box<Self>),
}
use Term::{Param, Zero};

fn succ(x: &Term) -> Term {
    Term::Succ(Box::new(x.clone()))
}

fn max(x: &Term, y: &Term) -> Term {
    Term::Max(Box::new(x.clone()), Box::new(y.clone()))
}

fn imax(x: &Term, y: &Term) -> Term {
    Term::IMax(Box::new(x.clone()), Box::new(y.clone()))
}

impl Term {
    fn build(&self, arena: &mut LevelArena) -> Option<LevelId> {
        match self {
            Self::Zero => Some(arena.zero()),
            Self::Param(p) => arena.param(NameId(*p)),
            Self::Succ(x) => {
                let x = x.build(arena)?;
                arena.succ(x)
            }
            Self::Max(x, y) => {
                let (x, y) = (x.build(arena)?, y.build(arena)?);
                arena.max(x, y)
            }
            Self::IMax(x, y) => {
                let (x, y) = (x.build(arena)?, y.build(arena)?);
                arena.imax(x, y)
            }
        }
    }

    fn at(&self, params: [u32; 3]) -> u32 {
        match self {
            Self::Zero => 0,
            Self::Param(p) => params
                .into_iter()
                .zip(0..)
                .fold(0, |found, (value, id)| if id == *p { value } else { found }),
            Self::Succ(x) => x.at(params).saturating_add(1),
            Self::Max(x, y) => x.at(params).max(y.at(params)),
            Self::IMax(x, y) => match y.at(params) {
                0 => 0,
                y => x.at(params).max(y),
            },
        }
    }

    fn settled(&self) -> bool {
        match self {
            Self::Zero | Self::Param(_) => true,
            Self::Succ(x) => x.settled(),
            Self::Max(..) | Self::IMax(..) => false,
        }
    }

    fn values(&self) -> Vec<u32> {
        let side = 0..7_u32;
        let pairs = side.clone().flat_map(|u| side.clone().map(move |v| (u, v)));
        pairs
            .flat_map(|(u, v)| side.clone().map(move |w| [u, v, w]))
            .map(|params| self.at(params))
            .collect()
    }

    fn height(&self) -> u32 {
        match self {
            Self::Zero | Self::Param(_) => 0,
            Self::Succ(x) => x.height().saturating_add(1),
            Self::Max(x, y) | Self::IMax(x, y) => x.height().max(y.height()).saturating_add(1),
        }
    }
}

fn read(arena: &LevelArena, id: LevelId) -> Option<Term> {
    let node = |id| read(arena, id);
    Some(match arena.get(id)? {
        Level::Zero => Zero,
        Level::Param(p) => Param(p.0),
        Level::Succ(x) => succ(&node(x)?),
        Level::Max(x, y) => max(&node(x)?, &node(y)?),
        Level::IMax(x, y) => imax(&node(x)?, &node(y)?),
    })
}

fn tallest_while_normalizing(term: &Term) -> Option<(Term, u32)> {
    let mut arena = LevelArena::new();
    let id = term.build(&mut arena)?;
    let normal = arena.normalize(id)?;
    let nodes = (0..u32::try_from(arena.len()).ok()?).map(|n| read(&arena, LevelId(n)));
    let heights = nodes.map(|term| term.map(|term| term.height()));
    let tallest = heights.collect::<Option<Vec<_>>>()?.into_iter().max()?;
    Some((read(&arena, normal)?, tallest))
}

struct Draw(u32);

impl Draw {
    const fn below(&mut self, bound: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 17;
        self.0 ^= self.0 << 5;
        match self.0.checked_rem(bound) {
            Some(value) => value,
            None => 0,
        }
    }

    fn term(&mut self, depth: u32) -> Term {
        let next = depth.saturating_sub(1);
        match self.below(if depth == 0 { 4 } else { 10 }) {
            0 => Zero,
            p @ 1..=3 => Param(p.saturating_sub(1)),
            4 | 5 => succ(&self.term(next)),
            6 | 7 => max(&self.term(next), &self.term(next)),
            _ => imax(&self.term(next), &self.term(next)),
        }
    }
}

fn known() -> Vec<(Term, Term, bool, bool)> {
    let (u, v, w) = (Param(0), Param(1), Param(2));
    let (one, su, sv) = (succ(&Zero), succ(&u), succ(&v));
    let (inner, right) = (imax(&su, &v), imax(&su, &w));
    let nested = imax(&su, &inner);
    let (sort, reduced) = (max(&one, &nested), max(&one, &inner));
    let distributed = imax(&su, &max(&v, &w));
    let split = max(&inner, &right);
    let guarded = imax(&inner, &w);
    let lifted = imax(&sv, &v);
    let joined = max(&one, &lifted);
    [
        (&Zero, &u, true, false),
        (&one, &su, true, false),
        (&u, &u, true, true),
        (&u, &su, true, false),
        (&u, &v, false, false),
        (&u, &max(&u, &v), true, false),
        (&v, &max(&u, &v), true, false),
        (&max(&u, &v), &max(&v, &u), true, true),
        (&imax(&u, &v), &max(&u, &v), true, false),
        (&imax(&u, &sv), &max(&u, &sv), true, true),
        (&max(&u, &one), &imax(&u, &one), true, true),
        (&imax(&one, &u), &u, true, true),
        (&sort, &reduced, true, true),
        (&su, &sort, false, false),
        (&sort, &nested, false, true),
        (&v, &nested, true, false),
        (&distributed, &split, true, true),
        (&distributed, &inner, false, true),
        (&guarded, &split, true, false),
        (&right, &guarded, false, false),
        (&sv, &joined, true, true),
        (&sv, &lifted, false, true),
    ]
    .map(|(x, y, below, above)| (x.clone(), y.clone(), below, above))
    .into()
}

#[test]
fn levels_agree_with_their_values() -> Result<(), &'static str> {
    let mut draw = Draw(0x6c76_6c31);
    let mut arena = LevelArena::new();
    let known = known();
    let mut terms: Vec<Term> = known
        .iter()
        .flat_map(|(x, y, ..)| [x.clone(), y.clone()])
        .collect();
    for (x, y, below, above) in known {
        let (left, right) = (x.build(&mut arena), y.build(&mut arena));
        let (left, right) = (left.ok_or("left")?, right.ok_or("right")?);
        assert_eq!(arena.leq(left, right), below, "{x:?} <= {y:?}");
        assert_eq!(arena.leq(right, left), above, "{y:?} <= {x:?}");
    }
    terms.extend((0..128).map(|_| draw.term(3)));
    let one = arena.succ(arena.zero()).ok_or("one")?;
    let mut pairs = 0_u32;
    for x in &terms {
        let id = x.build(&mut arena).ok_or("build")?;
        let values = x.values();
        let normal = arena.normalize(id).ok_or("normalize")?;
        assert_eq!(arena.normalize(normal), Some(normal), "{x:?}");
        assert!(normal == id || !x.settled(), "{x:?}");
        let zero = arena.zero();
        assert_eq!(arena.is_nonzero(id), !values.contains(&0), "{x:?}");
        assert_eq!(arena.is_always_zero(id), values.iter().all(|&n| n == 0));
        let next = arena.succ(id).ok_or("succ")?;
        let raised = arena.normalize(next);
        assert_eq!(arena.mk_imax(id, zero), Some(zero), "{x:?}");
        for (lhs, rhs) in [(zero, id), (one, id), (id, id)] {
            assert_eq!(arena.mk_imax(lhs, rhs), Some(normal), "{x:?}");
        }
        for (lhs, rhs) in [(id, zero), (zero, id), (id, id)] {
            assert_eq!(arena.mk_max(lhs, rhs), Some(normal), "{x:?}");
        }
        assert_eq!(arena.mk_max(id, next), raised, "{x:?}");
        for y in &terms {
            let other = y.build(&mut arena).ok_or("build")?;
            assert_eq!(id == other, x == y, "{x:?} {y:?}");
            assert_eq!(arena.struct_eq(id, other), x == y, "{x:?} {y:?}");
            let others = y.values();
            let below = values.iter().zip(&others).all(|(a, b)| a <= b);
            assert_eq!(arena.leq(id, other), below, "{x:?} <= {y:?}");
            assert_eq!(arena.is_equiv(id, other), values == others);
            let raw = arena.max(id, other).ok_or("raw max")?;
            assert_eq!(arena.normalize(raw), arena.mk_max(id, other));
            let raw = arena.imax(id, other).ok_or("raw imax")?;
            assert_eq!(arena.normalize(raw), arena.mk_imax(id, other));
            let above = arena.succ(other).ok_or("succ")?;
            for (lhs, rhs) in [
                (arena.mk_max(id, other), arena.mk_max(other, id)),
                (arena.mk_max(id, above), arena.mk_imax(id, above)),
            ] {
                let (lhs, rhs) = (lhs.ok_or("lhs")?, rhs.ok_or("rhs")?);
                assert!(arena.is_equiv(lhs, rhs), "{x:?} {y:?}");
                if matches!((x, y), (Param(_), Param(_))) {
                    assert_eq!(lhs, rhs, "{x:?} {y:?}");
                    assert!(arena.struct_eq(lhs, rhs), "{x:?} {y:?}");
                }
            }
            pairs = pairs.saturating_add(1);
        }
    }
    assert_eq!(pairs, 172 * 172);
    Ok(())
}

#[test]
fn limits_and_rollback_fail_closed() -> Result<(), &'static str> {
    let mut draw = Draw(0x6c69_6d74);
    let (mut unbuilt, mut refused, mut kept) = (0_u32, 0_u32, 0_u32);
    let lifted = imax(&succ(&Param(0)), &max(&Param(1), &Param(2)));
    let lifted = succ(&succ(&succ(&lifted)));
    for round in 0..256 {
        let (max_depth, max_nodes) = match round {
            0 => (8, 64),
            1 => (5, 64),
            _ => (draw.below(9), 1024),
        };
        let mut arena = LevelArena::with_limits(Limits {
            max_steps: if round == 0 { 64 } else { 1 << 20 },
            max_depth,
            max_nodes,
        });
        let u = Param(1).build(&mut arena).ok_or("u")?;
        let early = imax(&Param(1), &succ(&Param(2))).build(&mut arena);
        assert_eq!(early.is_some(), max_depth >= 2);
        let mark = arena.len();
        for _ in 0..2 {
            let tower = (0..max_depth).fold(Zero, |x, _| succ(&x));
            let top = tower.build(&mut arena).ok_or("tower")?;
            assert_eq!(arena.succ(top), None);
            assert_eq!(arena.imax(top, u), None);
            let term = match round {
                0 => imax(&Param(1), &Param(1)),
                1 => lifted.clone(),
                _ => draw.term(5),
            };
            let built = term.build(&mut arena);
            assert_eq!(built.is_some(), term.height() <= max_depth, "{term:?}");
            if let Some(id) = built {
                let (roomy, tallest) = tallest_while_normalizing(&term).ok_or("roomy")?;
                let normal = arena.normalize(id);
                assert_eq!(normal.is_some(), tallest <= max_depth, "{term:?}");
                if round == 0 {
                    assert_eq!(normal, Some(u));
                }
                if let Some(normal) = normal {
                    assert!(arena.is_equiv(id, normal), "{term:?}");
                    let normal = read(&arena, normal).ok_or("normal")?;
                    assert_eq!(normal.values(), term.values(), "{term:?}");
                    assert_eq!(normal.height(), roomy.height(), "{term:?}");
                    assert!(round != 0 || normal == Param(1), "{normal:?}");
                    kept = kept.saturating_add(1);
                } else {
                    refused = refused.saturating_add(1);
                }
                assert!(round != 1 || normal.is_none());
            } else {
                unbuilt = unbuilt.saturating_add(1);
            }
            if let Some(id) = early {
                let normal = arena.normalize(id).ok_or("early")?;
                assert!(usize::try_from(normal.0).is_ok_and(|id| id >= mark));
            }
            arena.rollback(mark).ok_or("rollback")?;
            assert_eq!(arena.len(), mark);
            assert_eq!(arena.normalize(u), Some(u));
            if let Some(id) = early {
                let normal = arena.normalize(id).ok_or("early")?;
                assert!(arena.get(normal).is_some(), "stale normal form");
                arena.rollback(mark).ok_or("rollback")?;
            }
        }
        assert!(!arena.exhausted());
        arena.refuel(0);
        let other = if max_depth == 0 {
            Param(2)
        } else {
            succ(&Zero)
        };
        let other = other.build(&mut arena).ok_or("other")?;
        assert!(!arena.is_equiv(other, u));
        assert!(arena.exhausted());
        let full = usize::try_from(max_nodes).map_err(|_| "nodes")?;
        while arena.len() < full {
            let id = u32::try_from(arena.len()).map_err(|_| "id")?;
            arena.param(NameId(id.saturating_add(9))).ok_or("room")?;
        }
        assert_eq!(arena.param(NameId(0)), None);
        assert_eq!(arena.param(NameId(1)), Some(u));
    }
    assert!(unbuilt > 0 && refused > 0 && kept > 0);
    Ok(())
}

#[test]
fn level_order_matches_concrete_valuations() -> Result<(), &'static str> {
    let mut arena = LevelArena::new();
    let u = arena.param(NameId(1)).ok_or("u")?;
    let v = arena.param(NameId(2)).ok_or("v")?;
    let mut terms = alloc::vec![arena.zero(), u, v];
    for _ in 0..2 {
        let old = terms.clone();
        for &x in &old {
            terms.push(arena.succ(x).ok_or("succ")?);
            for &y in &old {
                terms.push(arena.max(x, y).ok_or("max")?);
                terms.push(arena.imax(x, y).ok_or("imax")?);
            }
        }
        terms.sort_unstable();
        terms.dedup();
    }
    let mut values = alloc::vec![alloc::vec![]; terms.len()];
    for x in 0_u32..=4 {
        for y in 0_u32..=4 {
            let mut valuation = alloc::collections::BTreeMap::<_, u32>::new();
            for (&term, row) in terms.iter().zip(&mut values) {
                let get = |id| valuation.get(&id).copied().ok_or("missing level");
                let value = match arena.get(term).ok_or("node")? {
                    super::Level::Zero => 0,
                    super::Level::Param(p) => {
                        if p == NameId(1) {
                            x
                        } else {
                            y
                        }
                    }
                    super::Level::Succ(b) => get(b)?.saturating_add(1),
                    super::Level::Max(b, c) => get(b)?.max(get(c)?),
                    super::Level::IMax(b, c) => {
                        if get(c)? == 0 {
                            0
                        } else {
                            get(b)?.max(get(c)?)
                        }
                    }
                };
                valuation.insert(term, value);
                row.push(value);
            }
        }
    }
    let normalized = terms
        .iter()
        .map(|&t| arena.normalize(t).ok_or("normalize"))
        .collect::<Result<alloc::vec::Vec<_>, _>>()?;
    for (&lhs, xs) in normalized.iter().zip(&values) {
        for (&rhs, ys) in normalized.iter().zip(&values) {
            assert_eq!(
                arena.leq_normalized(lhs, rhs),
                xs.iter().zip(ys).all(|(x, y)| x <= y),
                "{lhs:?} <= {rhs:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn name_table_arena_matches_reference_model_and_enforces_byte_limits() {
    let pieces = [
        "",
        "a",
        "Nat.add",
        "0",
        "18446744073709551615",
        "αβγ",
        "π😀中文",
        "x\\.y\\\\z",
        "Foo.Bar.Baz.0",
    ];
    for cap in [0_usize, 1, 7, 32, 128, 4_096] {
        let mut table = super::NameTable::with_max_bytes(cap);
        let mut names = alloc::vec![alloc::string::String::new()];
        let mut index = alloc::collections::BTreeMap::new();
        index.insert(alloc::string::String::new(), NameId(0));
        let mut used = 0_usize;
        let mut state = 0x517c_c1b7_2722_0a95_u64.wrapping_add(u64::try_from(cap).unwrap_or(0));
        for step in 0..300_usize {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let a = pieces
                .get(usize::try_from(state).unwrap_or(0) % pieces.len())
                .copied()
                .unwrap_or("");
            let b = pieces
                .get(usize::try_from(state.wrapping_shr(8)).unwrap_or(0) % pieces.len())
                .copied()
                .unwrap_or("");
            let candidate = if step % 3 == 0 {
                alloc::string::String::from(a)
            } else {
                alloc::format!("{a}.{b}.{step}")
            };
            let got = table.intern(&candidate);
            if let Some(&existing) = index.get(&candidate) {
                assert_eq!(got, Some(existing), "cap={cap} step={step}");
            } else if used.checked_add(candidate.len()).is_some_and(|n| n <= cap) {
                let expected = NameId(u32::try_from(names.len()).unwrap_or(u32::MAX));
                assert_eq!(got, Some(expected), "cap={cap} step={step}");
                used = used.saturating_add(candidate.len());
                index.insert(candidate.clone(), expected);
                names.push(candidate);
            } else {
                assert_eq!(got, None, "cap={cap} step={step}");
            }
            assert_eq!(table.len(), names.len());
            assert!(!table.is_empty());
        }
        for (at, expected) in names.iter().enumerate() {
            let id = NameId(u32::try_from(at).unwrap_or(u32::MAX));
            assert_eq!(table.get(id), Some(expected.as_str()));
            assert_eq!(table.lookup(expected), Some(id));
        }
        let end = u32::try_from(names.len()).unwrap_or(u32::MAX);
        assert_eq!(table.get(NameId(end)), None);
        assert_eq!(table.get(NameId(end.saturating_add(1))), None);
        assert_eq!(table.get(NameId(u32::MAX)), None);
    }
}

fn ref_leq_offset(
    arena: &mut LevelArena,
    lhs: LevelId,
    offset: u32,
    rhs: LevelId,
    positive: &mut Vec<NameId>,
) -> bool {
    if !arena.burn() {
        return false;
    }
    if lhs == rhs && offset == 0 {
        return true;
    }
    match arena.get(lhs) {
        Some(Level::Zero) => arena.covers(rhs, None, offset, positive),
        Some(Level::Param(p)) => {
            arena.covers(rhs, None, offset, positive)
                && arena.covers(rhs, Some(p), offset, positive)
        }
        Some(Level::Succ(inner)) => offset
            .checked_add(1)
            .is_some_and(|next| ref_leq_offset(arena, inner, next, rhs, positive)),
        Some(Level::Max(a, b)) => {
            ref_leq_offset(arena, a, offset, rhs, positive)
                && ref_leq_offset(arena, b, offset, rhs, positive)
        }
        Some(Level::IMax(a, b)) => {
            let Some(Level::Param(p)) = arena.get(b) else {
                return false;
            };
            if !ref_leq_offset(arena, b, offset, rhs, positive) {
                return false;
            }
            positive.push(p);
            let ok = ref_leq_offset(arena, a, offset, rhs, positive);
            positive.pop();
            ok
        }
        None => false,
    }
}

#[test]
fn memoized_leq_matches_reference_procedure_and_fuel_boundaries() -> Result<(), &'static str> {
    let mut draw = Draw(0x4d45_4d4f);
    let mut arena = LevelArena::new();
    let mut raw_nodes = Vec::new();
    let mut norm_nodes = Vec::new();
    let zero = arena.zero();
    let lvl_u = arena.param(NameId(0)).ok_or("u")?;
    let lvl_v = arena.param(NameId(1)).ok_or("v")?;
    let lvl_w = arena.param(NameId(2)).ok_or("w")?;
    let bad_imax_z = arena.imax(lvl_u, zero).ok_or("bad_imax_z")?;
    let one = arena.succ(zero).ok_or("one")?;
    let bad_imax_1 = arena.imax(lvl_u, one).ok_or("bad_imax_1")?;
    let uv_join = arena.max(lvl_u, lvl_v).ok_or("m")?;
    let bad_imax_m = arena.imax(lvl_u, uv_join).ok_or("bad_imax_m")?;
    let guarded_uv = arena.imax(lvl_u, lvl_v).ok_or("uv")?;
    let dup_imax = arena.imax(guarded_uv, lvl_v).ok_or("dup_imax")?;
    let sd = arena.succ(dup_imax).ok_or("sd")?;
    let im_v = arena.imax(sd, lvl_v).ok_or("im")?;
    let im_u = arena.imax(sd, lvl_u).ok_or("im2")?;
    let succ_dup = arena.max(im_v, im_u).ok_or("succ_dup")?;
    raw_nodes.extend([
        zero, lvl_u, lvl_v, lvl_w, one, bad_imax_z, bad_imax_1, bad_imax_m, dup_imax, succ_dup,
    ]);
    for _ in 0..96 {
        let term = draw.term(4);
        let id = term.build(&mut arena).ok_or("build")?;
        raw_nodes.push(id);
        let norm = arena.normalize(id).ok_or("normalize")?;
        norm_nodes.push(norm);
    }
    let mut dag_a = lvl_u;
    let mut dag_b = lvl_v;
    for step in 0..8_u32 {
        let first_p = arena.param(NameId(step % 3)).ok_or("p")?;
        let second_p = arena
            .param(NameId((step.saturating_add(1)) % 3))
            .ok_or("q")?;
        let lifted = arena.succ(dag_a).ok_or("s")?;
        let branch_a = arena.imax(lifted, first_p).ok_or("x")?;
        let branch_b = arena.imax(dag_a, second_p).ok_or("y")?;
        dag_a = arena.max(branch_a, branch_b).ok_or("dag_a")?;
        let step_b = arena.imax(dag_b, first_p).ok_or("z")?;
        dag_b = arena.max(dag_b, step_b).ok_or("dag_b")?;
        raw_nodes.push(dag_a);
        raw_nodes.push(dag_b);
    }
    let mut checked = 0_u32;
    for &lhs in &raw_nodes {
        for &rhs in &raw_nodes {
            arena.refuel(1 << 20);
            let expected = ref_leq_offset(&mut arena, lhs, 0, rhs, &mut Vec::new());
            assert!(!arena.exhausted(), "reference exhausted");
            arena.refuel(1 << 20);
            let actual = arena.leq_normalized(lhs, rhs);
            assert!(!arena.exhausted(), "memoized exhausted");
            assert_eq!(actual, expected, "{lhs:?} <= {rhs:?}");
            checked = checked.saturating_add(1);
        }
    }
    for &lhs in &norm_nodes {
        for &rhs in &norm_nodes {
            arena.refuel(1 << 20);
            let expected = ref_leq_offset(&mut arena, lhs, 0, rhs, &mut Vec::new());
            assert!(!arena.exhausted());
            arena.refuel(1 << 20);
            let actual = arena.leq_normalized(lhs, rhs);
            assert!(!arena.exhausted());
            assert_eq!(actual, expected, "norm {lhs:?} <= {rhs:?}");
        }
    }
    assert!(checked > 10_000);
    let lhs_bad = arena.imax(lvl_u, bad_imax_z).ok_or("lhs_bad")?;
    let rhs_bad = arena.succ(lhs_bad).ok_or("rhs_bad")?;
    arena.refuel(1 << 20);
    assert!(!ref_leq_offset(
        &mut arena,
        lhs_bad,
        0,
        rhs_bad,
        &mut Vec::new()
    ));
    arena.refuel(1 << 20);
    assert!(!arena.leq_normalized(lhs_bad, rhs_bad));
    let su = arena.succ(lvl_u).ok_or("su")?;
    arena.refuel(1 << 20);
    let mut memo = arena.build_leq_memo(lvl_u, su, 0).ok_or("memo")?;
    arena.refuel(1 << 20);
    assert!(!arena.leq_offset(lvl_u, u32::MAX, 0, &mut memo));
    let succ_u = arena.succ(lvl_u).ok_or("su2")?;
    arena.refuel(1 << 20);
    let mut memo_ovf = arena.build_leq_memo(succ_u, succ_u, 0).ok_or("memo_ovf")?;
    arena.refuel(1 << 20);
    assert!(!arena.leq_offset(succ_u, u32::MAX, 0, &mut memo_ovf));
    Ok(())
}

#[test]
fn shared_80_level_dags_decide_accurately_with_bounded_fuel() -> Result<(), &'static str> {
    let depth = 80_u32;
    let tight_limits = Limits {
        max_steps: 2_000_000,
        max_depth: 512,
        max_nodes: 1 << 16,
    };
    let mut first_arena = LevelArena::with_limits(tight_limits);
    let first_u = first_arena.param(NameId(1)).ok_or("u")?;
    let first_v = first_arena.param(NameId(2)).ok_or("v")?;
    let first_z = first_arena.param(NameId(3)).ok_or("z")?;
    let mut dag_one = first_u;
    for _ in 0..depth {
        let lifted = first_arena.succ(dag_one).ok_or("s")?;
        let guarded = first_arena.imax(lifted, first_v).ok_or("im")?;
        dag_one = first_arena.max(dag_one, guarded).ok_or("d1")?;
    }
    let sd1 = first_arena.succ(dag_one).ok_or("sd1")?;
    let wd1 = first_arena.max(first_z, dag_one).ok_or("wd1")?;
    assert!(first_arena.leq(dag_one, dag_one) && !first_arena.exhausted());
    assert!(first_arena.leq(dag_one, sd1) && !first_arena.exhausted());
    assert!(first_arena.leq(dag_one, wd1) && !first_arena.exhausted());
    assert!(!first_arena.leq(sd1, dag_one) && !first_arena.exhausted());
    assert!(!first_arena.leq(first_z, dag_one) && !first_arena.exhausted());
    assert!(first_arena.normalize(dag_one).is_some() && !first_arena.exhausted());

    let mut second_arena = LevelArena::with_limits(tight_limits);
    let bu = second_arena.param(NameId(1)).ok_or("bu")?;
    let bv = second_arena.param(NameId(2)).ok_or("bv")?;
    let bz = second_arena.param(NameId(3)).ok_or("bz")?;
    let mut bd = bu;
    let mut bd_succ = second_arena.succ(bu).ok_or("bsu")?;
    for _ in 0..depth {
        let left = second_arena.imax(bd, bu).ok_or("bx")?;
        let right = second_arena.imax(bd, bv).ok_or("by")?;
        bd = second_arena.max(left, right).ok_or("bd")?;
        let left_succ = second_arena.imax(bd_succ, bu).ok_or("bx2")?;
        let right_succ = second_arena.imax(bd_succ, bv).ok_or("by2")?;
        bd_succ = second_arena.max(left_succ, right_succ).ok_or("bd_succ")?;
    }
    assert!(second_arena.leq(bd, bd_succ) && !second_arena.exhausted());
    assert!(!second_arena.leq(bd_succ, bd) && !second_arena.exhausted());
    assert!(!second_arena.leq(bz, bd) && !second_arena.exhausted());

    let mut third_arena = LevelArena::with_limits(tight_limits);
    let cu = third_arena.param(NameId(1)).ok_or("cu")?;
    let cw = third_arena.param(NameId(2)).ok_or("cw")?;
    let mut cd = cu;
    let mut all_params = cu;
    let mut missing_params = cu;
    for step in 0..depth {
        let first_p = third_arena
            .param(NameId(10_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("p")?;
        let second_p = third_arena
            .param(NameId(11_u32.saturating_add(step.saturating_mul(2))))
            .ok_or("q")?;
        let left = third_arena.imax(cd, first_p).ok_or("cx")?;
        let right = third_arena.imax(cd, second_p).ok_or("cy")?;
        cd = third_arena.max(left, right).ok_or("cd")?;
        let joined = third_arena.max(all_params, first_p).ok_or("r1")?;
        all_params = third_arena.max(joined, second_p).ok_or("all")?;
        if step > 0 {
            let partial = third_arena.max(missing_params, first_p).ok_or("m1")?;
            missing_params = third_arena.max(partial, second_p).ok_or("missing")?;
        }
    }
    let scd = third_arena.succ(cd).ok_or("scd")?;
    let wcd = third_arena.max(cw, cd).ok_or("wcd")?;
    assert!(third_arena.leq(cd, scd) && !third_arena.exhausted());
    assert!(third_arena.leq(cd, wcd) && !third_arena.exhausted());
    assert!(third_arena.leq(cd, all_params) && !third_arena.exhausted());
    assert!(!third_arena.leq(cd, missing_params) && !third_arena.exhausted());
    assert!(!third_arena.leq(scd, cd) && !third_arena.exhausted());
    assert!(!third_arena.leq(cw, cd) && !third_arena.exhausted());
    Ok(())
}

#[path = "extra_test.rs"]
mod extra_test;
