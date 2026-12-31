use alloc::collections::BTreeSet;
use alloc::vec::Vec;

use super::super::constant::Kind;
use super::super::import::{Checker, Entry};
use super::super::source::{Binding, Records, Source};
use super::super::state::Switches;
use super::super::tables::Tables;
use super::super::term::{FORGOTTEN, Node, TermId};
use super::record::{Origin, Sheet, length, read, write};
use crate::env::Declaration;
use crate::env::DeclarationHeader;
use crate::expr::{ConstArgsId, ExportId, ExportNode, LitId};
use crate::level::{LevelArena, LevelId, NameId};
use crate::limits::Limits;
use crate::nat::Nat;
use crate::policy::AxiomPolicy;

const ROOM: u32 = 1 << 20;

struct Random(u64);

impl Random {
    fn below(&mut self, bound: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        let drawn = (self.0 >> 16).checked_rem(u64::from(bound));
        u32::try_from(drawn.unwrap_or(0)).unwrap_or(0)
    }

    fn child(&mut self, len: u32) -> u32 {
        let reach = match self.below(4) {
            0 => len,
            1 => 70,
            _ => 4,
        };
        let back = self.below(reach.min(len)).saturating_add(1);
        len.saturating_sub(back)
    }
}

struct Run {
    pairs: Vec<(u32, u32, u32)>,
    at: usize,
}

impl Records for Run {
    fn application(&mut self, _: usize) -> Option<(u32, u32)> {
        let &(kind, a, b) = self.pairs.get(self.at)?;
        (kind == 0).then(|| {
            self.at = self.at.saturating_add(1);
            (a, b)
        })
    }

    fn binding(&mut self, _: usize) -> Option<Binding> {
        let &(kind, ty, body) = self.pairs.get(self.at)?;
        self.at = self.at.saturating_add(1);
        let is_forall = kind == 1;
        Some(Binding {
            is_forall,
            ty,
            body,
        })
    }
}

fn levels() -> Option<(LevelArena, Vec<LevelId>)> {
    let mut arena = LevelArena::new();
    let mut made = Vec::from([arena.zero()]);
    for name in 1..5 {
        made.push(arena.param(NameId(name))?);
    }
    Some((arena, made))
}

fn leaf(random: &mut Random, levels: &[LevelId], lists: &[ConstArgsId]) -> Option<ExportNode> {
    let at = |random: &mut Random, len: usize| {
        usize::try_from(random.below(u32::try_from(len).unwrap_or(1))).unwrap_or(0)
    };
    Some(match random.below(6) {
        0 | 1 => ExportNode::BVar(random.below(6)),
        2 => ExportNode::BVar(random.below(90)),
        3 => ExportNode::Sort(*levels.get(at(random, levels.len()))?),
        4 => ExportNode::Lit(crate::expr::Literal::Nat(LitId(0))),
        _ => ExportNode::Const(
            NameId(random.below(9)),
            *lists.get(at(random, lists.len()))?,
        ),
    })
}

fn same(plain: &Source, own: &mut Source, id: u32, seen: &mut BTreeSet<(TermId, TermId)>) -> bool {
    let (Some(left), Some(right)) = (plain.exported(id), own.thaw(id)) else {
        return false;
    };
    let mut waiting = Vec::from([(left, right)]);
    while let Some((left, right)) = waiting.pop() {
        if !seen.insert((left, right)) {
            continue;
        }
        let (Some(a), Some(b)) = (plain.base().get(left.0), own.base().get(right.0)) else {
            return false;
        };
        let ranges = plain.base().range(left.0, a) == own.base().range(right.0, b);
        if !ranges || (a.mask, a.params(), a.size()) != (b.mask, b.params(), b.size()) {
            return false;
        }
        let blank = |node: Node| node.map(|_| TermId(0));
        if blank(a.node) != blank(b.node) {
            return false;
        }
        let (mut lefts, mut rights) = (Vec::new(), Vec::new());
        let _ = a.node.map(|child| {
            lefts.push(child);
            child
        });
        let _ = b.node.map(|child| {
            rights.push(child);
            child
        });
        waiting.extend(lefts.into_iter().zip(rights));
    }
    true
}

fn reclaim(own: &mut Source, roots: &mut [(u32, TermId)]) -> Option<bool> {
    let Some(mut marks) = own.marks() else {
        return Some(false);
    };
    for &(_, root) in roots.iter() {
        marks.keep(root);
    }
    let moves = own.reclaim(marks)?;
    for (_, root) in roots.iter_mut() {
        *root = moves.of(*root)?;
    }
    Some(true)
}

fn explore(seed: u64, aliases: bool) -> Option<(usize, usize)> {
    let mut random = Random(seed);
    let (arena, levels) = levels()?;
    let mut plain = Source::new(ROOM);
    let mut own = Source::new(ROOM);
    let mut lists = Vec::new();
    for count in 0..4 {
        let list: Vec<LevelId> = levels.iter().copied().skip(1).take(count).collect();
        lists.push(plain.intern_levels(&list)?);
        assert_eq!(own.intern_levels(&list), lists.last().copied());
    }
    for source in [&mut plain, &mut own] {
        source.intern_nat(Nat::from_u64(7))?;
    }
    let mut roots = Vec::new();
    let (mut reclaimed, mut smallest) = (0_usize, usize::MAX);
    for round in 0..60 {
        let fresh = if round == 0 { 6_000 } else { random.below(60) };
        for _ in 0..fresh {
            let len = u32::try_from(plain.export_len()).ok()?;
            let node = if len == 0 || random.below(3) == 0 {
                leaf(&mut random, &levels, &lists)?
            } else {
                let mut child = || ExportId(random.child(len));
                let (a, b, c) = (child(), child(), child());
                match random.below(if aliases && round > 30 { 13 } else { 12 }) {
                    0..6 => ExportNode::App(a, b),
                    6 | 7 => ExportNode::Lam(a, b),
                    8 | 9 => ExportNode::Forall(a, b),
                    10 => ExportNode::Let(a, b, c),
                    11 => ExportNode::Proj(NameId(3), random.below(4), a),
                    _ => ExportNode::Alias(a),
                }
            };
            let made = plain.push_export(&arena, node);
            assert_eq!(own.push_export(&arena, node), made);
            if own.crowded() && reclaim(&mut own, &mut roots)? {
                reclaimed = 1_usize.saturating_add(reclaimed);
            }
        }
        let len = u32::try_from(plain.export_len()).ok()?;
        if len > 2 {
            let pairs: Vec<_> = (0..random.below(12))
                .map(|_| (random.below(3), random.child(len), random.child(len)))
                .collect();
            let run = |source: &mut Source| {
                let pairs = pairs.clone();
                source.append_run(pairs.len(), &mut Run { pairs, at: 0 })
            };
            assert_eq!(run(&mut plain), Some(pairs.len()));
            assert_eq!(run(&mut own), Some(pairs.len()));
        }
        let len = u32::try_from(plain.export_len()).ok()?;
        assert_eq!(own.export_len(), plain.export_len());
        assert_eq!(own.room(), plain.room());
        assert_eq!(own.exported(len), None);
        assert_eq!(own.thaw(len), None);
        for _ in 0..random.below(4) {
            let id = random.child(len);
            roots.push((id, own.thaw(id)?));
        }
        if (own.crowded() || random.below(3) != 0) && reclaim(&mut own, &mut roots)? {
            reclaimed = 1_usize.saturating_add(reclaimed);
            let all = plain.base_len().max(1);
            let share = own.base_len().saturating_mul(100).checked_div(all);
            smallest = smallest.min(share.unwrap_or(100));
        }
        for &(id, root) in &roots {
            assert_eq!(own.thaw(id), Some(root), "a root keeps one identity");
        }
        let mut pairs = BTreeSet::new();
        for _ in 0..8 {
            let id = random.child(len);
            assert!(same(&plain, &mut own, id, &mut pairs), "{seed} {id}");
            assert_eq!(own.exported(id), own.thaw(id));
            let closed = plain.export_is_closed(ExportId(id));
            assert_eq!(own.export_is_closed(ExportId(id)), closed);
        }
    }
    let mut pairs = BTreeSet::new();
    for id in 0..u32::try_from(plain.export_len()).ok()? {
        assert!(same(&plain, &mut own, id, &mut pairs), "{seed} {id}");
    }
    Some((reclaimed, smallest))
}

#[test]
fn a_reclaimed_arena_reads_like_one_that_never_forgets() {
    let (mut windows, mut smallest) = (0, usize::MAX);
    for seed in 1..=60 {
        let found = explore(seed * 0x9e37_79b9, false);
        assert!(found.is_some(), "{seed}");
        let (reclaimed, least) = found.unwrap_or_default();
        windows += reclaimed;
        smallest = smallest.min(least);
    }
    assert!(windows > 1_000 && smallest < 60, "{windows} {smallest}");
}

#[test]
fn an_alias_stops_reclaiming_but_never_changes_a_term() {
    let mut windows = 0;
    for seed in 1..=40 {
        let found = explore(seed * 0x517c_c1b7, true);
        assert!(found.is_some(), "{seed}");
        windows += found.unwrap_or_default().0;
    }
    assert!(windows > 0);
}

#[test]
fn a_chain_deeper_than_any_stack_is_revived_whole() -> Result<(), &'static str> {
    let mut own = Source::new(ROOM);
    let (arena, _) = levels().ok_or("levels")?;
    own.push_export(&arena, ExportNode::BVar(40))
        .ok_or("leaf")?;
    let depth = 200_000;
    let chain = (0..depth).map(|at| (0, at, at));
    let pairs = chain.chain([(1, 0, 0); 64]).collect();
    let mut run = Run { pairs, at: 0 };
    own.append_run(ROOM.try_into().unwrap_or(0), &mut run)
        .ok_or("run")?;
    assert_eq!(reclaim(&mut own, &mut []), Some(true));
    assert!(own.base_len() < 50_000);
    let top = own.thaw(depth - 100).ok_or("thaw")?;
    let info = *own.base().get(top.0).ok_or("top")?;
    assert_eq!(own.base().range(top.0, &info), 41);
    Ok(())
}

#[test]
fn every_record_reads_back_at_its_length() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    let (Some((arena, levels)), mut source) = (levels(), Source::new(ROOM)) else {
        return;
    };
    let _ = source.intern_nat(Nat::from_u64(7));
    let list = source.intern_levels(levels.get(1..3).unwrap_or_default());
    let lists = Vec::from_iter(list);
    for _ in 0..30_000 {
        let (near, wide) = (random.below(30), random.below(31));
        let first = random.below(1 << wide);
        let own = first + random.below(1 << near);
        let mut child = || TermId(random.below(own.max(1)));
        let (a, b, c) = (child(), child(), child());
        let name = NameId(random.below(u32::MAX));
        let node = match random.below(8) {
            0..3 => Node::App(a, b),
            3 => Node::Lam(a, b),
            4 => Node::Pi(a, b),
            5 => Node::Let(a, b, c),
            6 => Node::Proj {
                name,
                idx: random.below(u32::MAX),
                value: a,
            },
            _ => {
                let made = leaf(&mut random, &levels, &lists);
                let at = made.and_then(|node| source.push_export(&arena, node));
                let term = at.and_then(|at| source.exported(at.0));
                let found = term.and_then(|term| source.base().get(term.0));
                assert!(found.is_some());
                found.map_or(Node::BVar(0), |term| term.node)
            }
        };
        if own == 0 {
            continue;
        }
        let params = source.base().all().last().filter(|last| last.node == node);
        let term = params
            .copied()
            .unwrap_or_else(|| super::super::term::Term::for_test(node, 0));
        let from = Origin { own, first };
        let mut sheet = Sheet::new();
        write(&mut sheet, &term, from);
        let mut bytes = Vec::from([0xff; 3]);
        bytes.extend_from_slice(sheet.written().unwrap_or_default());
        let params = match node {
            Node::Sort(_) | Node::Const { .. } => term.params(),
            _ => 0,
        };
        let size = bytes.get(3).map(|&header| length(header));
        assert_eq!(size, Some(sheet.len()));
        assert_eq!(read(&bytes, 3, from), Some((node, params)));
        bytes.extend([0xff; 9]);
        assert_eq!(read(&bytes, 3, from), Some((node, params)));
    }
}

fn theorem_after_reclaim(v320: bool) -> Option<(TermId, bool)> {
    let limits = Limits::DEFAULT;
    let mut tables = Tables::new(limits, ROOM);
    let policy = AxiomPolicy::custom(["P", "base"].map(alloc::string::String::from));
    let mut checker = Checker::new(&mut tables, policy, limits, Switches::ALL, v320).ok()?;
    let [p, base, name] = ["P", "base", "t"].map(|name| tables.intern_name(name));
    let (p, base, name) = (p?, base?, name?);
    let levels = tables.intern_levels(&[])?;
    let zero = tables.push_level(crate::level::Level::Zero)?;
    let prop = tables.push_export(ExportNode::Sort(zero))?;
    let ty = tables.push_export(ExportNode::Const(p, levels))?;
    for (name, ty) in [("P", prop), ("base", ty)] {
        let header = DeclarationHeader {
            name: name.into(),
            level_params: Vec::new(),
            ty: tables.resolve_export(ty)?,
        };
        let is_unsafe = false;
        let axiom = Declaration::Axiom { header, is_unsafe };
        checker.admit(&mut tables, &[axiom]).ok()?;
    }
    let mut value = tables.push_export(ExportNode::Const(base, levels))?;
    let own = tables.push_export(ExportNode::BVar(0))?;
    let same = tables.push_export(ExportNode::Lam(ty, own))?;
    for _ in 0..200 {
        value = tables.push_app(same, value)?;
    }
    let entry = Entry {
        name,
        params: &[],
        ty,
        value,
        hints: None,
    };
    checker.admit_entry(&mut tables, &entry).ok()?;
    for _ in 0..64 {
        tables.push_export(ExportNode::BVar(1))?;
    }
    checker.reclaim(&mut tables).ok()?;
    let Kind::Theorem { value } = checker.constant(name)?.kind else {
        return None;
    };
    let kept = tables.terms.base().get(value.0);
    let whole = kept.is_some_and(|term| matches!(term.node, Node::App(..)));
    Some((value, whole))
}

#[test]
fn a_proof_is_forgotten_only_where_theorems_never_unfold() {
    assert_eq!(theorem_after_reclaim(true), Some((FORGOTTEN, false)));
    assert!(theorem_after_reclaim(false).is_some_and(|(_, whole)| whole));
}
