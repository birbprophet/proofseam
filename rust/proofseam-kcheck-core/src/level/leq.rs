use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;

use crate::level::{
    FAST_IMAX_HEIGHT, FAST_POSITIVE_CAP, LeqBound, LeqMemo, Level, LevelArena, LevelId, NameId,
    PosDep, pick_better_cover,
};

impl LevelArena {
    pub(in crate::level) fn leq_normalized(&mut self, mut lhs: LevelId, mut rhs: LevelId) -> bool {
        let mut offset = 0_u32;
        loop {
            if !self.burn() {
                return false;
            }
            if lhs == rhs && offset == 0 {
                return true;
            }
            match (self.get(lhs), self.get(rhs)) {
                (Some(Level::Zero), _) if offset == 0 => return self.burn(),
                (_, Some(Level::Zero)) if offset > 0 => return false,
                (Some(Level::Param(left_p)), Some(Level::Param(right_p))) => {
                    return left_p == right_p && offset == 0;
                }
                (Some(Level::Succ(inner)), _) => {
                    let Some(next) = offset.checked_add(1) else {
                        return false;
                    };
                    lhs = inner;
                    offset = next;
                }
                (_, Some(Level::Succ(inner))) if offset > 0 && offset < u32::MAX => {
                    rhs = inner;
                    offset = offset.saturating_sub(1);
                }
                (Some(Level::Param(_)), Some(Level::Succ(inner))) if offset == 0 => {
                    rhs = inner;
                }
                (Some(Level::Param(_)), Some(Level::Zero)) | (None, _) | (_, None) => return false,
                _ => break,
            }
        }
        if let (Some(lhs_meta), Some(rhs_meta)) = (self.get_meta(lhs), self.get_meta(rhs)) {
            if lhs_meta.imax_flag == 0 && rhs_meta.imax_flag == 0 {
                return self.leq_max_only(lhs, offset, rhs);
            }
            if lhs_meta.height <= FAST_IMAX_HEIGHT && rhs_meta.height <= FAST_IMAX_HEIGHT {
                let mut positive = [NameId(0); FAST_POSITIVE_CAP];
                let mut pos_len = 0_usize;
                return self.leq_offset_fast(lhs, offset, rhs, &mut positive, &mut pos_len);
            }
        }
        let Some(mut memo) = self.build_leq_memo(lhs, rhs, offset) else {
            return false;
        };
        self.leq_offset(lhs, offset, 0, &mut memo)
    }

    pub(in crate::level) fn leq_offset_fast(
        &mut self,
        lhs: LevelId,
        offset: u32,
        rhs: LevelId,
        positive: &mut [NameId; FAST_POSITIVE_CAP],
        pos_len: &mut usize,
    ) -> bool {
        if !self.burn() {
            return false;
        }
        if lhs == rhs && offset == 0 {
            return true;
        }
        match self.get(lhs) {
            Some(Level::Zero) => {
                if offset == 0 {
                    return self.burn();
                }
                let Some(active) = positive.get(..*pos_len) else {
                    return false;
                };
                self.covers_fast(rhs, None, offset, active)
            }
            Some(Level::Param(param)) => {
                let Some(active) = positive.get(..*pos_len) else {
                    return false;
                };
                if offset > 0 {
                    if !self.covers_fast(rhs, None, offset, active) {
                        return false;
                    }
                } else if !self.burn() {
                    return false;
                }
                let Some(active) = positive.get(..*pos_len) else {
                    return false;
                };
                self.covers_fast(rhs, Some(param), offset, active)
            }
            Some(Level::Succ(inner)) => offset
                .checked_add(1)
                .is_some_and(|next| self.leq_offset_fast(inner, next, rhs, positive, pos_len)),
            Some(Level::Max(left, right)) => {
                self.leq_offset_fast(left, offset, rhs, positive, pos_len)
                    && self.leq_offset_fast(right, offset, rhs, positive, pos_len)
            }
            Some(Level::IMax(body, guard)) => {
                let Some(Level::Param(param)) = self.get(guard) else {
                    return false;
                };
                if !self.leq_offset_fast(guard, offset, rhs, positive, pos_len) {
                    return false;
                }
                let Some(active) = positive.get(..*pos_len) else {
                    return false;
                };
                let already = active.contains(&param);
                let pushed = if already {
                    false
                } else {
                    let Some(slot) = positive.get_mut(*pos_len) else {
                        return false;
                    };
                    let Some(next) = pos_len.checked_add(1) else {
                        return false;
                    };
                    *slot = param;
                    *pos_len = next;
                    true
                };
                let ok = self.leq_offset_fast(body, offset, rhs, positive, pos_len);
                if pushed {
                    *pos_len = pos_len.saturating_sub(1);
                }
                ok
            }
            None => false,
        }
    }

    fn covers_fast(
        &mut self,
        rhs: LevelId,
        unbounded: Option<NameId>,
        offset: u32,
        positive: &[NameId],
    ) -> bool {
        if !self.burn() {
            return false;
        }
        if unbounded.is_none() && offset == 0 {
            return true;
        }
        match self.get(rhs) {
            Some(Level::Param(param)) => unbounded.map_or_else(
                || offset == 1 && positive.contains(&param),
                |target| param == target && offset == 0,
            ),
            Some(Level::Succ(inner)) => {
                self.covers_fast(inner, unbounded, offset.saturating_sub(1), positive)
            }
            Some(Level::Max(left, right)) => {
                self.covers_fast(left, unbounded, offset, positive)
                    || self.covers_fast(right, unbounded, offset, positive)
            }
            Some(Level::IMax(body, guard)) => {
                let Some(Level::Param(param)) = self.get(guard) else {
                    return false;
                };
                if unbounded != Some(param) && !positive.contains(&param) {
                    return false;
                }
                self.covers_fast(body, unbounded, offset, positive)
                    || self.covers_fast(guard, unbounded, offset, positive)
            }
            Some(Level::Zero) | None => false,
        }
    }

    pub(in crate::level) fn build_leq_memo(
        &mut self,
        lhs: LevelId,
        rhs: LevelId,
        initial_offset: u32,
    ) -> Option<LeqMemo> {
        let mut rhs_shared = false;
        let mut imax_params = BTreeSet::new();
        let mut leaf_params = BTreeSet::new();
        let mut visited = BTreeSet::new();
        let mut stack = vec![rhs];
        while let Some(cur) = stack.pop() {
            if !self.burn() {
                return None;
            }
            if !visited.insert(cur) {
                if matches!(
                    self.get(cur),
                    Some(Level::Succ(_) | Level::Max(..) | Level::IMax(..))
                ) {
                    rhs_shared = true;
                }
                continue;
            }
            match self.get(cur) {
                Some(Level::Param(param)) => {
                    leaf_params.insert(param);
                }
                Some(Level::Succ(inner)) => {
                    stack.push(inner);
                }
                Some(Level::Max(left, right)) => {
                    stack.push(left);
                    stack.push(right);
                }
                Some(Level::IMax(body, guard)) => {
                    if let Some(Level::Param(param)) = self.get(guard) {
                        imax_params.insert(param);
                        stack.push(body);
                        stack.push(guard);
                    }
                }
                Some(Level::Zero) | None => {}
            }
        }
        let mut rhs_direct = BTreeMap::new();
        let mut unguarded_depth = BTreeMap::new();
        let mut pending = BTreeMap::new();
        pending.insert(rhs, 0_u32);
        while let Some((cur, off)) = pending.pop_last() {
            if !self.burn() {
                return None;
            }
            rhs_direct.insert(cur, off);
            match self.get(cur) {
                Some(Level::Param(param)) => {
                    let slot = unguarded_depth.entry(param).or_insert(off);
                    *slot = (*slot).max(off);
                }
                Some(Level::Succ(inner)) => {
                    if let Some(next) = off.checked_add(1) {
                        let slot = pending.entry(inner).or_insert(next);
                        *slot = (*slot).max(next);
                    }
                }
                Some(Level::Max(left, right)) => {
                    for child in [left, right] {
                        let slot = pending.entry(child).or_insert(off);
                        *slot = (*slot).max(off);
                    }
                }
                _ => {}
            }
        }
        let mut pos_ids = BTreeMap::new();
        pos_ids.insert(Vec::new(), 0_u32);
        let mut memo = LeqMemo {
            rhs,
            rhs_shared,
            track_leaf_params: initial_offset > 0,
            imax_params,
            guarded_leaf_params: BTreeSet::new(),
            leaf_boosts: BTreeMap::new(),
            rhs_direct,
            lhs_succ: BTreeMap::new(),
            lhs_valid: BTreeMap::new(),
            positive: Vec::new(),
            positive_depth: BTreeMap::new(),
            pos_ids,
            leq: BTreeMap::new(),
            leq_lt: BTreeMap::new(),
            leq_uncond: BTreeMap::new(),
            leq_witness: BTreeMap::new(),
            covers_max: BTreeMap::new(),
        };
        if !memo.track_leaf_params {
            memo.track_leaf_params = self.lhs_has_succ(lhs, &mut memo)?;
        }
        if memo.track_leaf_params {
            self.classify_leaf_params(rhs, leaf_params, &unguarded_depth, &mut memo)?;
        }
        Some(memo)
    }

    fn classify_leaf_params(
        &mut self,
        rhs: LevelId,
        leaf_params: BTreeSet<NameId>,
        unguarded_depth: &BTreeMap<NameId, u32>,
        memo: &mut LeqMemo,
    ) -> Option<()> {
        if !leaf_params.iter().any(|p| !memo.imax_params.contains(p)) {
            return Some(());
        }
        let any_depth = self.collect_leaf_max_depths(rhs)?;
        for param in leaf_params {
            if memo.imax_params.contains(&param) {
                continue;
            }
            match (unguarded_depth.get(&param), any_depth.get(&param)) {
                (Some(&direct_d), Some(&max_d)) if direct_d == max_d => {
                    memo.leaf_boosts.insert(param, direct_d.saturating_add(1));
                }
                (None, None) => {}
                _ => {
                    memo.guarded_leaf_params.insert(param);
                }
            }
        }
        Some(())
    }

    fn collect_leaf_max_depths(&mut self, rhs: LevelId) -> Option<BTreeMap<NameId, u32>> {
        let mut depths = BTreeMap::new();
        let mut pending = BTreeMap::new();
        pending.insert(rhs, 0_u32);
        while let Some((cur, off)) = pending.pop_last() {
            if !self.burn() {
                return None;
            }
            match self.get(cur) {
                Some(Level::Param(param)) => {
                    let slot = depths.entry(param).or_insert(off);
                    if off > *slot {
                        *slot = off;
                    }
                }
                Some(Level::Succ(inner)) => {
                    let next = off.saturating_add(1);
                    let slot = pending.entry(inner).or_insert(next);
                    if next > *slot {
                        *slot = next;
                    }
                }
                Some(Level::Max(left, right)) => {
                    for child in [left, right] {
                        let slot = pending.entry(child).or_insert(off);
                        if off > *slot {
                            *slot = off;
                        }
                    }
                }
                Some(Level::IMax(body, guard)) => {
                    if matches!(self.get(guard), Some(Level::Param(_))) {
                        for child in [body, guard] {
                            let slot = pending.entry(child).or_insert(off);
                            if off > *slot {
                                *slot = off;
                            }
                        }
                    }
                }
                Some(Level::Zero) | None => {}
            }
        }
        Some(depths)
    }

    fn lhs_has_succ(&mut self, id: LevelId, memo: &mut LeqMemo) -> Option<bool> {
        if let Some(&has) = memo.lhs_succ.get(&id) {
            return Some(has);
        }
        let mut stack = vec![(id, false)];
        while let Some((cur, expanded)) = stack.pop() {
            if !self.burn() {
                return None;
            }
            if memo.lhs_succ.contains_key(&cur) {
                continue;
            }
            let Some(node) = self.get(cur) else {
                memo.lhs_succ.insert(cur, false);
                continue;
            };
            match node {
                Level::Zero | Level::Param(_) => {
                    memo.lhs_succ.insert(cur, false);
                }
                Level::Succ(_) => {
                    memo.lhs_succ.insert(cur, true);
                }
                Level::Max(left, right) | Level::IMax(left, right) => {
                    if expanded {
                        let has = memo.lhs_succ.get(&left).copied().unwrap_or(false)
                            || memo.lhs_succ.get(&right).copied().unwrap_or(false);
                        memo.lhs_succ.insert(cur, has);
                    } else {
                        stack.push((cur, true));
                        stack.push((left, false));
                        stack.push((right, false));
                    }
                }
            }
        }
        Some(memo.lhs_succ.get(&id).copied().unwrap_or(false))
    }

    pub(in crate::level) fn lhs_is_well_formed(
        &mut self,
        id: LevelId,
        memo: &mut LeqMemo,
    ) -> Option<bool> {
        if let Some(&ok) = memo.lhs_valid.get(&id) {
            return Some(ok);
        }
        let mut stack = vec![(id, false)];
        while let Some((cur, expanded)) = stack.pop() {
            if !self.burn() {
                return None;
            }
            if memo.lhs_valid.contains_key(&cur) {
                continue;
            }
            let Some(node) = self.get(cur) else {
                memo.lhs_valid.insert(cur, false);
                continue;
            };
            match node {
                Level::Zero | Level::Param(_) => {
                    memo.lhs_valid.insert(cur, true);
                }
                Level::Succ(inner) => {
                    if expanded {
                        let ok = memo.lhs_valid.get(&inner).copied().unwrap_or(false);
                        memo.lhs_valid.insert(cur, ok);
                    } else {
                        stack.push((cur, true));
                        stack.push((inner, false));
                    }
                }
                Level::Max(left, right) => {
                    if expanded {
                        let ok = memo.lhs_valid.get(&left).copied().unwrap_or(false)
                            && memo.lhs_valid.get(&right).copied().unwrap_or(false);
                        memo.lhs_valid.insert(cur, ok);
                    } else {
                        stack.push((cur, true));
                        stack.push((left, false));
                        stack.push((right, false));
                    }
                }
                Level::IMax(body, guard) => {
                    if !matches!(self.get(guard), Some(Level::Param(_))) {
                        memo.lhs_valid.insert(cur, false);
                        continue;
                    }
                    if expanded {
                        let ok = memo.lhs_valid.get(&body).copied().unwrap_or(false);
                        memo.lhs_valid.insert(cur, ok);
                    } else {
                        stack.push((cur, true));
                        stack.push((body, false));
                    }
                }
            }
        }
        Some(memo.lhs_valid.get(&id).copied().unwrap_or(false))
    }

    pub(in crate::level) fn leq_offset(
        &mut self,
        lhs: LevelId,
        offset: u32,
        pos_id: u32,
        memo: &mut LeqMemo,
    ) -> bool {
        if !self.burn() {
            return false;
        }
        if lhs == memo.rhs && offset == 0 {
            return true;
        }
        if offset > 0 && !memo.track_leaf_params {
            let Some(mut full_memo) = self.build_leq_memo(lhs, memo.rhs, offset) else {
                return false;
            };
            full_memo.positive.clone_from(&memo.positive);
            full_memo.positive_depth.clone_from(&memo.positive_depth);
            full_memo.pos_ids.clear();
            full_memo.pos_ids.insert(full_memo.positive.clone(), 0_u32);
            return self.leq_offset(lhs, offset, 0, &mut full_memo);
        }
        if memo
            .rhs_direct
            .get(&lhs)
            .is_some_and(|&r_off| offset <= r_off)
            && self
                .get_meta(lhs)
                .and_then(|meta| offset.checked_add(meta.height))
                .is_some()
        {
            let Some(well_formed) = self.lhs_is_well_formed(lhs, memo) else {
                return false;
            };
            if well_formed {
                return true;
            }
        }
        matches!(
            self.leq_max_offset(lhs, pos_id, 0, offset, memo),
            Some((LeqBound::Exact(max_off) | LeqBound::AtLeast(max_off), _)) if offset <= max_off
        )
    }

    fn leq_max_offset(
        &mut self,
        lhs: LevelId,
        pos_id: u32,
        leaf_boost: u32,
        min_needed: u32,
        memo: &mut LeqMemo,
    ) -> Option<(LeqBound, PosDep)> {
        if !self.burn() {
            return None;
        }
        if lhs == memo.rhs {
            return Some((LeqBound::Exact(0), PosDep::None));
        }
        let key = (lhs, pos_id, leaf_boost);
        if let Some((cached_bound, cached_dep)) = memo.leq.get(&key) {
            return Some((*cached_bound, cached_dep.clone()));
        }
        if let Some(&floor) = memo.leq_uncond.get(&(lhs, leaf_boost))
            && min_needed <= floor
        {
            return Some((LeqBound::AtLeast(floor), PosDep::None));
        }
        if let Some((wit_dep, floor)) = memo.leq_witness.get(&(lhs, leaf_boost))
            && min_needed <= *floor
            && wit_dep.is_subset_of(&memo.positive)
        {
            return Some((LeqBound::AtLeast(*floor), wit_dep.clone()));
        }
        if let Some(&lt) = memo.leq_lt.get(&key)
            && min_needed >= lt
        {
            return Some((LeqBound::Below(lt), PosDep::None));
        }
        if let Some(&r_off) = memo.rhs_direct.get(&lhs)
            && min_needed <= r_off
            && self
                .get_meta(lhs)
                .and_then(|meta| r_off.checked_add(meta.height))
                .is_some()
        {
            let well_formed = self.lhs_is_well_formed(lhs, memo)?;
            if well_formed {
                memo.record_uncond(lhs, leaf_boost, r_off);
                return Some((LeqBound::AtLeast(r_off), PosDep::None));
            }
        }
        let (bound, dep) = self.eval_leq_max_offset(lhs, pos_id, leaf_boost, min_needed, memo)?;
        if !self.exhausted {
            memo.record_leq(lhs, pos_id, leaf_boost, bound, &dep);
        }
        Some((bound, dep))
    }

    fn eval_leq_max_offset(
        &mut self,
        lhs: LevelId,
        pos_id: u32,
        leaf_boost: u32,
        min_needed: u32,
        memo: &mut LeqMemo,
    ) -> Option<(LeqBound, PosDep)> {
        match self.get(lhs) {
            Some(Level::Zero) => {
                if memo.track_leaf_params {
                    let (base_opt, base_dep) =
                        self.covers_max_offset_dep(memo.rhs, None, pos_id, memo)?;
                    let base = base_opt?;
                    Some(if leaf_boost >= base {
                        (LeqBound::Exact(leaf_boost), PosDep::None)
                    } else {
                        (LeqBound::Exact(base), base_dep)
                    })
                } else {
                    Some((LeqBound::Exact(0), PosDep::None))
                }
            }
            Some(Level::Param(param)) => self.covers_param_bound(param, pos_id, leaf_boost, memo),
            Some(Level::Succ(inner)) => {
                let Some(inner_min) = min_needed.checked_add(1) else {
                    return Some((LeqBound::Below(u32::MAX), PosDep::None));
                };
                let (inner_bound, inner_dep) =
                    self.leq_max_offset(inner, pos_id, leaf_boost, inner_min, memo)?;
                let shifted = match inner_bound {
                    LeqBound::Exact(m) => m
                        .checked_sub(1)
                        .map_or(LeqBound::Impossible, LeqBound::Exact),
                    LeqBound::AtLeast(m) => m
                        .checked_sub(1)
                        .map_or(LeqBound::Impossible, LeqBound::AtLeast),
                    LeqBound::Impossible => LeqBound::Impossible,
                    LeqBound::Below(k) => k
                        .checked_sub(1)
                        .map_or(LeqBound::Impossible, LeqBound::Below),
                };
                Some((shifted, inner_dep))
            }
            Some(Level::Max(left, right)) => {
                let (first, first_dep) =
                    self.leq_max_offset(left, pos_id, leaf_boost, min_needed, memo)?;
                if let Some(early) = first.fail_below(min_needed) {
                    return Some((early, PosDep::None));
                }
                let (second, second_dep) =
                    self.leq_max_offset(right, pos_id, leaf_boost, min_needed, memo)?;
                let combined = first.combine(second);
                let dep = if matches!(combined, LeqBound::Exact(_) | LeqBound::AtLeast(_)) {
                    first_dep.union(&second_dep)
                } else {
                    PosDep::None
                };
                Some((combined, dep))
            }
            Some(Level::IMax(body, guard)) => {
                let Some(Level::Param(param)) = self.get(guard) else {
                    return Some((LeqBound::Impossible, PosDep::None));
                };
                let (first, first_dep) =
                    self.leq_max_offset(guard, pos_id, leaf_boost, min_needed, memo)?;
                if let Some(early) = first.fail_below(min_needed) {
                    return Some((early, PosDep::None));
                }
                let Some((next_pos_id, next_boost, inserted)) =
                    memo.push_positive(param, pos_id, leaf_boost)
                else {
                    self.exhausted = true;
                    return None;
                };
                let second = self.leq_max_offset(body, next_pos_id, next_boost, min_needed, memo);
                if let Some(idx) = inserted {
                    memo.positive.remove(idx);
                    memo.positive_depth.remove(&param);
                }
                let (second_bound, second_dep) = second?;
                let combined = first.combine(second_bound);
                let dep = if matches!(combined, LeqBound::Exact(_) | LeqBound::AtLeast(_)) {
                    let body_dep = if inserted.is_some() {
                        second_dep.without(param)
                    } else {
                        second_dep
                    };
                    first_dep.union(&body_dep)
                } else {
                    PosDep::None
                };
                Some((combined, dep))
            }
            None => Some((LeqBound::Impossible, PosDep::None)),
        }
    }

    fn covers_param_bound(
        &mut self,
        param: NameId,
        pos_id: u32,
        leaf_boost: u32,
        memo: &mut LeqMemo,
    ) -> Option<(LeqBound, PosDep)> {
        if !memo.track_leaf_params {
            return if memo.rhs_shared || !memo.positive.is_empty() {
                let (target, target_dep) =
                    self.covers_max_offset_dep(memo.rhs, Some(param), pos_id, memo)?;
                Some(if target.is_some() {
                    (LeqBound::Exact(0), target_dep)
                } else {
                    (LeqBound::Impossible, PosDep::None)
                })
            } else {
                let ok = self.covers(memo.rhs, Some(param), 0, &memo.positive);
                if self.exhausted {
                    return None;
                }
                Some(if ok {
                    (LeqBound::Exact(0), PosDep::None)
                } else {
                    (LeqBound::Impossible, PosDep::None)
                })
            };
        }
        let (base_opt, base_dep) = self.covers_max_offset_dep(memo.rhs, None, pos_id, memo)?;
        let base = base_opt?;
        let (target_opt, target_dep) =
            self.covers_max_offset_dep(memo.rhs, Some(param), pos_id, memo)?;
        Some(
            target_opt.map_or((LeqBound::Impossible, PosDep::None), |target_off| {
                if leaf_boost >= base {
                    (LeqBound::Exact(leaf_boost.min(target_off)), target_dep)
                } else {
                    (
                        LeqBound::Exact(base.min(target_off)),
                        base_dep.union(&target_dep),
                    )
                }
            }),
        )
    }

    pub(in crate::level) fn covers_max_offset_dep(
        &mut self,
        rhs: LevelId,
        unbounded: Option<NameId>,
        pos_id: u32,
        memo: &mut LeqMemo,
    ) -> Option<(Option<u32>, PosDep)> {
        if !self.burn() {
            return None;
        }
        let key = (rhs, unbounded, pos_id);
        if let Some(cached) = memo.covers_max.get(&key) {
            return Some(cached.clone());
        }
        let out = match self.get(rhs) {
            Some(Level::Param(p)) => unbounded.map_or_else(
                || {
                    if memo.positive.binary_search(&p).is_ok() {
                        (Some(1), PosDep::One(p))
                    } else {
                        (Some(0), PosDep::None)
                    }
                },
                |target| {
                    if p == target {
                        (Some(0), PosDep::None)
                    } else {
                        (None, PosDep::None)
                    }
                },
            ),
            Some(Level::Succ(inner)) => {
                let (d_opt, dep) = self.covers_max_offset_dep(inner, unbounded, pos_id, memo)?;
                (d_opt.map(|d| d.saturating_add(1)), dep)
            }
            Some(Level::Max(left, right)) => {
                let first = self.covers_max_offset_dep(left, unbounded, pos_id, memo)?;
                let second = self.covers_max_offset_dep(right, unbounded, pos_id, memo)?;
                pick_better_cover(first, second, &memo.positive_depth)
            }
            Some(Level::IMax(body, guard)) => {
                let Some(Level::Param(param)) = self.get(guard) else {
                    return Some((unbounded.is_none().then_some(0), PosDep::None));
                };
                let is_target = unbounded == Some(param);
                if !is_target && memo.positive.binary_search(&param).is_err() {
                    (unbounded.is_none().then_some(0), PosDep::None)
                } else {
                    let (body_off, body_dep) =
                        self.covers_max_offset_dep(body, unbounded, pos_id, memo)?;
                    let first = match body_off {
                        Some(d) if is_target => (Some(d), body_dep),
                        Some(d) => (Some(d), body_dep.union(&PosDep::One(param))),
                        None => (None, PosDep::None),
                    };
                    let second = unbounded.map_or_else(
                        || {
                            if memo.positive.binary_search(&param).is_ok() {
                                (Some(1), PosDep::One(param))
                            } else {
                                (Some(0), PosDep::None)
                            }
                        },
                        |target| {
                            if param == target {
                                (Some(0), PosDep::None)
                            } else {
                                (None, PosDep::None)
                            }
                        },
                    );
                    pick_better_cover(first, second, &memo.positive_depth)
                }
            }
            Some(Level::Zero) | None => (unbounded.is_none().then_some(0), PosDep::None),
        };
        if !self.exhausted {
            memo.covers_max.insert(key, out.clone());
        }
        Some(out)
    }
}
