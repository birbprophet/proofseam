use alloc::collections::BTreeMap;

use crate::level::{
    FAST_MAX_PARAMS, FAST_MAX_STACK, Level, LevelArena, LevelId, MaxOnlyRhs, NameId,
    pop_max_pending, push_max_pending, upsert_param_sup,
};

const WALK_STACK: usize = 32;
const WALK_STEPS: u32 = 512;

impl LevelArena {
    pub(in crate::level) fn leq_max_only(
        &mut self,
        lhs: LevelId,
        initial_offset: u32,
        rhs: LevelId,
    ) -> bool {
        match self.walk_max_only(lhs, initial_offset, rhs) {
            Some((below, cost)) => self.spend(cost) && below,
            None => self.leq_max_only_shared(lhs, initial_offset, rhs),
        }
    }

    fn spend(&mut self, cost: u32) -> bool {
        let cost = u64::from(cost);
        if self.exhausted || self.fuel < cost {
            self.fuel = 0;
            self.exhausted = true;
            return false;
        }
        self.fuel = self.fuel.saturating_sub(cost);
        true
    }

    pub(in crate::level) fn walk_max_only(
        &self,
        lhs: LevelId,
        initial_offset: u32,
        rhs: LevelId,
    ) -> Option<(bool, u32)> {
        let rhs_height = self.get_meta(rhs)?.height;
        let mut stack = [(LevelId(0), 0_u32); WALK_STACK];
        let mut depth = 0_usize;
        let mut steps = WALK_STEPS;
        let (mut joins, mut deepest) = (0_u32, 0_u32);
        let (mut cur, mut off) = (lhs, initial_offset);
        loop {
            steps = steps.checked_sub(1)?;
            let target = match self.get(cur)? {
                Level::Succ(inner) => {
                    joins = joins.saturating_add(1);
                    let Some(next) = off.checked_add(1) else {
                        return Some((false, deepest.min(rhs_height).saturating_add(2)));
                    };
                    (cur, off) = (inner, next);
                    continue;
                }
                Level::Max(left, right) => {
                    joins = joins.saturating_add(1);
                    *stack.get_mut(depth)? = (right, off);
                    depth = depth.checked_add(1)?;
                    cur = left;
                    continue;
                }
                Level::Zero => None,
                Level::Param(param) => Some(param),
                Level::IMax(..) => return None,
            };
            let (covered, seen) = self.walk_max_cover(rhs, target, off, &mut steps)?;
            deepest = deepest.max(seen);
            let cost = deepest.min(rhs_height).saturating_add(2);
            if !covered {
                return Some((false, cost));
            }
            let Some(top) = depth.checked_sub(1) else {
                let lhs_height = self.get_meta(lhs)?.height;
                return Some((true, cost.saturating_add(joins.min(lhs_height))));
            };
            (cur, off) = *stack.get(top)?;
            depth = top;
        }
    }

    fn walk_max_cover(
        &self,
        rhs: LevelId,
        target: Option<NameId>,
        need: u32,
        steps: &mut u32,
    ) -> Option<(bool, u32)> {
        let mut stack = [(LevelId(0), 0_u32); WALK_STACK];
        let mut depth = 0_usize;
        let mut joins = 0_u32;
        let (mut cur, mut off) = (rhs, 0_u32);
        loop {
            *steps = steps.checked_sub(1)?;
            let covered = match self.get(cur)? {
                Level::Succ(inner) => {
                    joins = joins.saturating_add(1);
                    (cur, off) = (inner, off.checked_add(1)?);
                    continue;
                }
                Level::Max(left, right) => {
                    joins = joins.saturating_add(1);
                    *stack.get_mut(depth)? = (right, off);
                    depth = depth.checked_add(1)?;
                    cur = left;
                    continue;
                }
                Level::Zero => target.is_none(),
                Level::Param(param) => target.is_none_or(|wanted| wanted == param),
                Level::IMax(..) => return None,
            };
            if covered && off >= need {
                return Some((true, joins));
            }
            let Some(top) = depth.checked_sub(1) else {
                return Some((false, joins));
            };
            (cur, off) = *stack.get(top)?;
            depth = top;
        }
    }

    pub(in crate::level) fn leq_max_only_shared(
        &mut self,
        lhs: LevelId,
        initial_offset: u32,
        rhs: LevelId,
    ) -> bool {
        let mut param_sups = [(NameId(0), 0_u32); FAST_MAX_PARAMS];
        let mut stack = [(LevelId(0), 0_u32); FAST_MAX_STACK];
        let Some((const_sup, sup_len, spilled_sups)) =
            self.collect_max_only_rhs(rhs, &mut param_sups, &mut stack)
        else {
            return false;
        };
        if let Some(map_sups) = spilled_sups {
            self.check_max_only_lhs_map(lhs, initial_offset, const_sup, &map_sups)
        } else {
            let Some(sups) = param_sups.get(..sup_len) else {
                return false;
            };
            self.check_max_only_lhs(lhs, initial_offset, const_sup, sups, &mut stack)
        }
    }

    fn collect_max_only_rhs(
        &mut self,
        rhs: LevelId,
        param_sups: &mut [(NameId, u32); FAST_MAX_PARAMS],
        stack: &mut [(LevelId, u32); FAST_MAX_STACK],
    ) -> Option<MaxOnlyRhs> {
        let mut const_sup = 0_u32;
        let mut sup_len = 0_usize;
        let mut plen = 1_usize;
        *stack.get_mut(0)? = (rhs, 0_u32);
        while let Some((cur, off)) = pop_max_pending(stack, &mut plen) {
            if !self.burn() {
                return None;
            }
            match self.get(cur) {
                Some(Level::Zero) => {
                    if off > const_sup {
                        const_sup = off;
                    }
                }
                Some(Level::Param(param)) => {
                    if off > const_sup {
                        const_sup = off;
                    }
                    if !upsert_param_sup(param_sups, &mut sup_len, param, off) {
                        let mut spilled_pending = BTreeMap::new();
                        for &(id, p_off) in stack.get(..plen)? {
                            let slot = spilled_pending.entry(id).or_insert(p_off);
                            if p_off > *slot {
                                *slot = p_off;
                            }
                        }
                        let mut spilled_sups = BTreeMap::new();
                        for &(known, p_off) in param_sups.get(..sup_len)? {
                            spilled_sups.insert(known, p_off);
                        }
                        let slot = spilled_sups.entry(param).or_insert(off);
                        if off > *slot {
                            *slot = off;
                        }
                        let total_const = self.finish_max_only_rhs_map(
                            const_sup,
                            &mut spilled_pending,
                            &mut spilled_sups,
                        )?;
                        return Some((total_const, 0, Some(spilled_sups)));
                    }
                }
                Some(Level::Succ(inner)) => {
                    if let Some(next) = off.checked_add(1)
                        && !push_max_pending(stack, &mut plen, inner, next)
                    {
                        return self.spill_max_only_rhs(
                            const_sup,
                            param_sups.get(..sup_len)?,
                            stack.get(..plen)?,
                            Some((inner, next)),
                            None,
                        );
                    }
                }
                Some(Level::Max(left, right)) => {
                    let pushed_left = push_max_pending(stack, &mut plen, left, off);
                    let pushed_right =
                        pushed_left && push_max_pending(stack, &mut plen, right, off);
                    if !pushed_right {
                        return self.spill_max_only_rhs(
                            const_sup,
                            param_sups.get(..sup_len)?,
                            stack.get(..plen)?,
                            if pushed_left {
                                Some((right, off))
                            } else {
                                Some((left, off))
                            },
                            if pushed_left {
                                None
                            } else {
                                Some((right, off))
                            },
                        );
                    }
                }
                Some(Level::IMax(..)) | None => return None,
            }
        }
        Some((const_sup, sup_len, None))
    }

    fn spill_max_only_rhs(
        &mut self,
        const_sup: u32,
        param_sups: &[(NameId, u32)],
        pending: &[(LevelId, u32)],
        extra_first: Option<(LevelId, u32)>,
        extra_second: Option<(LevelId, u32)>,
    ) -> Option<MaxOnlyRhs> {
        let mut spilled_pending = BTreeMap::new();
        for &(id, p_off) in pending {
            let slot = spilled_pending.entry(id).or_insert(p_off);
            if p_off > *slot {
                *slot = p_off;
            }
        }
        for (id, p_off) in [extra_first, extra_second].into_iter().flatten() {
            let slot = spilled_pending.entry(id).or_insert(p_off);
            if p_off > *slot {
                *slot = p_off;
            }
        }
        let mut spilled_sups = BTreeMap::new();
        for &(known, p_off) in param_sups {
            spilled_sups.insert(known, p_off);
        }
        let total_const =
            self.finish_max_only_rhs_map(const_sup, &mut spilled_pending, &mut spilled_sups)?;
        Some((total_const, 0, Some(spilled_sups)))
    }

    fn finish_max_only_rhs_map(
        &mut self,
        mut const_sup: u32,
        pending: &mut BTreeMap<LevelId, u32>,
        param_sups: &mut BTreeMap<NameId, u32>,
    ) -> Option<u32> {
        while let Some((cur, off)) = pending.pop_last() {
            if !self.burn() {
                return None;
            }
            match self.get(cur) {
                Some(Level::Zero) => {
                    if off > const_sup {
                        const_sup = off;
                    }
                }
                Some(Level::Param(param)) => {
                    if off > const_sup {
                        const_sup = off;
                    }
                    let slot = param_sups.entry(param).or_insert(off);
                    if off > *slot {
                        *slot = off;
                    }
                }
                Some(Level::Succ(inner)) => {
                    if let Some(next) = off.checked_add(1) {
                        let slot = pending.entry(inner).or_insert(next);
                        if next > *slot {
                            *slot = next;
                        }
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
                Some(Level::IMax(..)) | None => return None,
            }
        }
        Some(const_sup)
    }

    fn check_max_only_lhs(
        &mut self,
        lhs: LevelId,
        initial_offset: u32,
        const_sup: u32,
        param_sups: &[(NameId, u32)],
        stack: &mut [(LevelId, u32); FAST_MAX_STACK],
    ) -> bool {
        let mut plen = 1_usize;
        let Some(first) = stack.get_mut(0) else {
            return false;
        };
        *first = (lhs, initial_offset);
        while let Some((cur, off)) = pop_max_pending(stack, &mut plen) {
            if !self.burn() {
                return false;
            }
            match self.get(cur) {
                Some(Level::Zero) => {
                    if off > const_sup {
                        return false;
                    }
                }
                Some(Level::Param(param)) => {
                    if off > const_sup {
                        return false;
                    }
                    let mut rhs_off = None;
                    for &(known, sup_off) in param_sups {
                        if known == param {
                            rhs_off = Some(sup_off);
                            break;
                        }
                    }
                    if rhs_off.is_none_or(|max_off| off > max_off) {
                        return false;
                    }
                }
                Some(Level::Succ(inner)) => {
                    let Some(next) = off.checked_add(1) else {
                        return false;
                    };
                    if !push_max_pending(stack, &mut plen, inner, next) {
                        let Some(rest) = stack.get(..plen) else {
                            return false;
                        };
                        return self.spill_max_only_lhs(
                            const_sup,
                            param_sups,
                            None,
                            rest,
                            (inner, next),
                            None,
                        );
                    }
                }
                Some(Level::Max(left, right)) => {
                    let pushed_left = push_max_pending(stack, &mut plen, left, off);
                    let pushed_right =
                        pushed_left && push_max_pending(stack, &mut plen, right, off);
                    if !pushed_right {
                        let Some(rest) = stack.get(..plen) else {
                            return false;
                        };
                        return self.spill_max_only_lhs(
                            const_sup,
                            param_sups,
                            None,
                            rest,
                            if pushed_left {
                                (right, off)
                            } else {
                                (left, off)
                            },
                            if pushed_left {
                                None
                            } else {
                                Some((right, off))
                            },
                        );
                    }
                }
                Some(Level::IMax(..)) | None => return false,
            }
        }
        true
    }

    fn check_max_only_lhs_map(
        &mut self,
        lhs: LevelId,
        initial_offset: u32,
        const_sup: u32,
        param_sups: &BTreeMap<NameId, u32>,
    ) -> bool {
        self.spill_max_only_lhs(
            const_sup,
            &[],
            Some(param_sups),
            &[],
            (lhs, initial_offset),
            None,
        )
    }

    fn spill_max_only_lhs(
        &mut self,
        const_sup: u32,
        slice_sups: &[(NameId, u32)],
        map_sups: Option<&BTreeMap<NameId, u32>>,
        rest: &[(LevelId, u32)],
        extra_first: (LevelId, u32),
        extra_second: Option<(LevelId, u32)>,
    ) -> bool {
        let mut pending = BTreeMap::new();
        for &(id, p_off) in rest {
            let slot = pending.entry(id).or_insert(p_off);
            if p_off > *slot {
                *slot = p_off;
            }
        }
        for (id, p_off) in [Some(extra_first), extra_second].into_iter().flatten() {
            let slot = pending.entry(id).or_insert(p_off);
            if p_off > *slot {
                *slot = p_off;
            }
        }
        while let Some((cur, off)) = pending.pop_last() {
            if !self.burn() {
                return false;
            }
            match self.get(cur) {
                Some(Level::Zero) => {
                    if off > const_sup {
                        return false;
                    }
                }
                Some(Level::Param(param)) => {
                    if off > const_sup {
                        return false;
                    }
                    let rhs_off = map_sups.map_or_else(
                        || {
                            slice_sups
                                .iter()
                                .find_map(|&(known, sup_off)| (known == param).then_some(sup_off))
                        },
                        |map| map.get(&param).copied(),
                    );
                    if rhs_off.is_none_or(|max_off| off > max_off) {
                        return false;
                    }
                }
                Some(Level::Succ(inner)) => {
                    let Some(next) = off.checked_add(1) else {
                        return false;
                    };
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
                Some(Level::IMax(..)) | None => return false,
            }
        }
        true
    }
}
