use super::super::fail::{Fail, Res};
use super::super::value::Val;
use crate::nat::Nat;

pub(super) trait Host {
    fn zero(&self, at: Val) -> bool;
    fn nat_literal(&self, at: Val) -> Option<&Nat>;
    fn succ_arg(&self, at: Val) -> Option<Val>;
    fn tick(&mut self) -> Res<()>;
    fn nat_value(&mut self, value: Nat) -> Res<Val>;
    fn conv(&mut self, a: Val, b: Val) -> Res<bool>;
}

fn offset_lit(host: &mut impl Host, mut cur: Val, lit: Val, swapped: bool) -> Res<Option<bool>> {
    let Some(limit) = host.nat_literal(lit).map(Nat::to_u64) else {
        return Ok(
            (host.succ_arg(cur).is_some() || host.nat_literal(cur).is_some()).then_some(false),
        );
    };
    let mut count = 0_u64;
    while let Some(next) = host.succ_arg(cur) {
        if limit == Some(count) {
            return Ok(Some(false));
        }
        host.tick()?;
        count = count.checked_add(1).ok_or(Fail::NatSize)?;
        cur = next;
    }
    if count == 0 {
        return Ok((limit == Some(0) && host.nat_literal(cur).is_some()).then_some(false));
    }
    if limit == Some(count) {
        if host.zero(cur) {
            return Ok(Some(true));
        }
        if host.nat_literal(cur).is_some() {
            return Ok(Some(false));
        }
        let zero = host.nat_value(Nat::ZERO)?;
        return if swapped {
            host.conv(zero, cur)
        } else {
            host.conv(cur, zero)
        }
        .map(Some);
    }
    if host.zero(cur) {
        return Ok(Some(false));
    }
    let rem = host
        .nat_literal(lit)
        .ok_or(Fail::Invalid)?
        .sub(&Nat::from_u64(count));
    if let Some(other) = host.nat_literal(cur) {
        return Ok(Some(rem == *other));
    }
    let target = host.nat_value(rem)?;
    if swapped {
        host.conv(target, cur)
    } else {
        host.conv(cur, target)
    }
    .map(Some)
}

pub(super) fn run(host: &mut impl Host, mut a: Val, mut b: Val) -> Res<Option<bool>> {
    if host.zero(a) && host.zero(b) {
        return Ok(Some(true));
    }
    let mut stripped = false;
    while let (Some(first), Some(second)) = (host.succ_arg(a), host.succ_arg(b)) {
        host.tick()?;
        (a, b, stripped) = (first, second, true);
        if a == b {
            return Ok(Some(true));
        }
    }
    if host.zero(a) && host.zero(b) {
        return Ok(Some(true));
    }
    if let (Some(x), Some(y)) = (host.nat_literal(a), host.nat_literal(b)) {
        return Ok(stripped.then_some(x == y));
    }
    let (cur, lit, swapped) = if host.nat_literal(b).is_some() || host.zero(b) {
        (a, b, false)
    } else {
        (b, a, true)
    };
    if (host.nat_literal(lit).is_some() || host.zero(lit))
        && let Some(res) = offset_lit(host, cur, lit, swapped)?
    {
        return Ok(Some(res));
    }
    stripped.then(|| host.conv(a, b)).transpose()
}
