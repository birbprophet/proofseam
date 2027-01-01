use std::fmt::Write as _;

use proofseam_kcheck_core::nat::Nat;

use super::super::vectors;
use super::{ALL, KEPT_ARENAS, Random, Result, Verdict, as_u64, decimal, masked, sweep};

struct Lines {
    text: String,
    next: usize,
}

impl Lines {
    fn push(&mut self, node: &str) -> usize {
        let id = self.next;
        let _ = writeln!(self.text, "{{\"ie\":{id},{node}}}");
        self.next = id.saturating_add(1);
        id
    }

    fn constant(&mut self, name: usize, levels: &str) -> usize {
        self.push(&format!("\"const\":{{\"name\":{name},\"us\":[{levels}]}}"))
    }

    fn number(&mut self, value: &Nat) -> usize {
        let digits = if value.is_zero() {
            String::from("0")
        } else {
            decimal(value)
        };
        self.push(&format!("\"natVal\":\"{digits}\""))
    }

    fn apply(&mut self, head: usize, args: &[usize]) -> usize {
        args.iter().fold(head, |head, arg| {
            self.push(&format!("\"app\":{{\"fn\":{head},\"arg\":{arg}}}"))
        })
    }

    fn bind(&mut self, kind: &str, ty: usize, body: usize) -> usize {
        self.push(&format!(
            "\"{kind}\":{{\"name\":0,\"type\":{ty},\"body\":{body},\"binderInfo\":\"default\"}}"
        ))
    }
}

struct Prelude {
    text: &'static str,
    exprs: usize,
    names: usize,
    nat: usize,
    eq: usize,
    one: &'static str,
}

const BITWISE: Prelude = Prelude {
    text: vectors::BITWISE,
    exprs: 11_468,
    names: 2208,
    nat: 7,
    eq: 170,
    one: "4",
};
const DIVISION: Prelude = Prelude {
    text: vectors::DIVISION,
    exprs: 11_726,
    names: 2258,
    nat: 18,
    eq: 58,
    one: "2",
};

fn equation(sides: impl FnOnce(&mut Lines) -> (usize, usize), local: bool) -> String {
    equation_after(&BITWISE, sides, local)
}

fn equation_after(
    prelude: &Prelude,
    sides: impl FnOnce(&mut Lines) -> (usize, usize),
    local: bool,
) -> String {
    let mut lines = Lines {
        text: String::from(prelude.text),
        next: prelude.exprs,
    };
    let nat = lines.constant(prelude.nat, "");
    let (left, right) = sides(&mut lines);
    let eq = lines.constant(prelude.eq, prelude.one);
    let refl = lines.constant(prelude.eq.saturating_add(1), prelude.one);
    let mut ty = lines.apply(eq, &[nat, left, right]);
    let mut value = lines.apply(refl, &[nat, right]);
    if local {
        ty = lines.bind("forallE", nat, ty);
        value = lines.bind("lam", nat, value);
    }
    let name = prelude.names;
    let _ = writeln!(
        lines.text,
        "{{\"in\":{name},\"str\":{{\"pre\":0,\"str\":\"probe\"}}}}\n{{\"thm\":{{\"name\":{name},\"levelParams\":[],\"type\":{ty},\"value\":{value},\"all\":[{name}]}}}}"
    );
    lines.text
}

fn combined(a: &Nat, b: &Nat, op: impl Fn(u64, u64) -> u64) -> Nat {
    let (a, b) = (a.as_limbs(), b.as_limbs());
    let limb = |limbs: &[u64], at| limbs.get(at).copied().unwrap_or(0);
    let limbs = (0..a.len().max(b.len())).map(|at| op(limb(a, at), limb(b, at)));
    Nat::from_limbs(limbs.collect())
}

fn sides_agree(label: &str, right: &str, wrong: &str) -> Result<Option<bool>> {
    for mask in [ALL, ALL & !KEPT_ARENAS] {
        let found = (masked(right, mask), masked(wrong, mask));
        if !matches!(found, (Verdict::Accept(_), Verdict::Reject(_))) {
            return Err(format!("{label}: caches {mask:#x} give {found:?}"));
        }
    }
    Ok(Some(true))
}

#[test]
fn bitwise_operations_on_long_numbers_are_computed_whole() -> Result<()> {
    sweep(24, |seed| {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let mut long = || {
            let limbs = (0..random.below(40).saturating_add(20))
                .map(|_| {
                    let _ = random.below(2);
                    random.0
                })
                .collect();
            Nat::from_limbs(limbs)
        };
        let (a, b) = (long(), long());
        let (name, value) = match seed.checked_rem(3) {
            Some(0) => (2206, combined(&a, &b, |x, y| x & y)),
            Some(1) => (2190, combined(&a, &b, |x, y| x | y)),
            _ => (2207, combined(&a, &b, |x, y| x ^ y)),
        };
        let stream = |value: &Nat| {
            equation(
                |lines| {
                    let head = lines.constant(name, "");
                    let args = [&a, &b].map(|side| lines.number(side));
                    (lines.apply(head, &args), lines.number(value))
                },
                false,
            )
        };
        sides_agree(
            &format!("bitwise {seed}"),
            &stream(&value),
            &stream(&value.succ()),
        )
    })?;
    Ok(())
}

#[test]
fn division_is_computed_whole_for_the_older_decidable_order() -> Result<()> {
    sweep(48, |seed| {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let mut word = |bits: usize| {
            let _ = random.below(2);
            random
                .0
                .checked_shr(64_u32.saturating_sub(u32::try_from(bits).unwrap_or(64)))
                .unwrap_or(0)
        };
        let (a, b) = match seed.checked_rem(4) {
            Some(0) => (word(63), word(9)),
            Some(1) => (word(62), word(40)),
            Some(2) => (word(20), word(60)),
            _ => (word(50), 0),
        };
        let remainder = seed.is_multiple_of(8) || seed.checked_rem(8).is_some_and(|rest| rest < 4);
        let (name, value) = if remainder {
            (1581, a.checked_rem(b).unwrap_or(a))
        } else {
            (1357, a.checked_div(b).unwrap_or(0))
        };
        let stream = |value: u64| {
            equation_after(
                &DIVISION,
                |lines| {
                    let head = lines.constant(name, "");
                    let args = [a, b].map(|side| lines.number(&Nat::from_u64(side)));
                    (
                        lines.apply(head, &args),
                        lines.number(&Nat::from_u64(value)),
                    )
                },
                false,
            )
        };
        sides_agree(
            &format!("division {seed}"),
            &stream(value),
            &stream(value.saturating_add(1)),
        )
    })?;
    Ok(())
}

#[test]
fn sums_with_equal_constant_parts_agree() -> Result<()> {
    sweep(24, |seed| {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let mut part = || Nat::from_u64(as_u64(random.below(5)));
        let (a, b, c) = (part(), part(), part());
        let (first, second) = (a.add(&b), c.add(&Nat::from_u64(3)));
        let (total, other) = (first.add(&second), second.add(&a));
        let stream = |rest: &Nat| {
            equation(
                |lines| {
                    let add = lines.constant(128, "");
                    let x = lines.push("\"bvar\":0");
                    let (first, second) = (lines.number(&first), lines.number(&second));
                    let (other, rest) = (lines.number(&other), lines.number(rest));
                    let left = lines.apply(add, &[x, first]);
                    let right = lines.apply(add, &[x, other]);
                    (
                        lines.apply(add, &[left, second]),
                        lines.apply(add, &[right, rest]),
                    )
                },
                true,
            )
        };
        let rest = total.sub(&other);
        sides_agree(
            &format!("sum {seed}"),
            &stream(&rest),
            &stream(&rest.succ()),
        )
    })?;
    Ok(())
}
