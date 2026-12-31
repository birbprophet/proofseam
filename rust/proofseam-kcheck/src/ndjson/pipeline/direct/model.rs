use proofseam_kcheck_core::nbe::Records;

use super::{Decimal, Direct, packed};
use crate::json::model::Generator;
use crate::ndjson::Lines;

fn take(records: &mut impl Records, at: usize) -> Option<(u8, u32, u32)> {
    if let Some((function, arg)) = records.application(at) {
        return Some((0, function, arg));
    }
    let binding = records.binding(at)?;
    Some((
        if binding.is_forall { 1 } else { 2 },
        binding.ty,
        binding.body,
    ))
}

fn compare<const WIDTH: usize>(bytes: &[u8], id: usize, valid: bool) {
    let mut reference = Lines {
        rest: bytes,
        names: 123,
        next: Decimal::new(id),
    };
    let mut direct = Direct::<WIDTH>::new(bytes, 123, id);
    let before = direct.previous;
    let found = take(&mut direct, id);
    if valid {
        assert!(found.is_some(), "{id} {bytes:?}");
    }
    assert_eq!(found, take(&mut reference, id), "{id} {bytes:?}");
    assert_eq!(direct.rest, reference.rest);
    assert_eq!(
        direct.previous,
        if found.is_some() {
            packed::<WIDTH>(id)
        } else {
            before
        }
    );
}

fn exercise<const WIDTH: usize>(ids: &[usize]) {
    let mut generator = Generator(484);
    for &id in ids {
        let prev = id.wrapping_sub(1);
        let other = generator.below(prev);
        let info = generator.pick("default|implicit|instImplicit|strictImplicit");
        for record in [
            format!(r#"{{"app":{{"arg":{other},"fn":{prev}}},"ie":{id}}}"#),
            format!(r#"{{"app":{{"arg":{prev},"fn":0}},"ie":{id}}}"#),
            format!(
                r#"{{"ie":{id},"lam":{{"binderInfo":"{info}","body":{prev},"name":122,"type":{other}}}}}"#
            ),
            format!(
                r#"{{"forallE":{{"binderInfo":"{info}","body":{other},"name":0,"type":{prev}}},"ie":{id}}}"#
            ),
        ] {
            let mut bytes = format!("{record}\n{:160}", "").into_bytes();
            compare::<WIDTH>(&bytes, id, true);
            for pos in 0..=record.len() {
                let Some(&old) = bytes.get(pos) else { continue };
                for value in [0xff, b'0', b'9', b' ', b'\n'] {
                    if let Some(slot) = bytes.get_mut(pos) {
                        *slot = value;
                    }
                    compare::<WIDTH>(&bytes, id, false);
                }
                if let Some(slot) = bytes.get_mut(pos) {
                    *slot = old;
                }
            }
        }
    }
}

fn exercise_recent<const WIDTH: usize>(start: usize) {
    let repeated = start.wrapping_sub(3);
    let mut lines = String::new();
    for step in 0..8_usize {
        let id = start.wrapping_add(step);
        let prev = id.wrapping_sub(1);
        let record = if step.is_multiple_of(3) {
            format!(
                r#"{{"forallE":{{"binderInfo":"default","body":{repeated},"name":1,"type":{prev}}},"ie":{id}}}"#
            )
        } else {
            format!(r#"{{"app":{{"arg":{repeated},"fn":{prev}}},"ie":{id}}}"#)
        };
        lines.push_str(&record);
        lines.push('\n');
    }
    let tail = format!("{:160}", "");
    lines.push_str(&tail);
    let bytes = lines.into_bytes();
    let mut reference = Lines {
        rest: &bytes,
        names: 123,
        next: Decimal::new(start),
    };
    let mut direct = Direct::<WIDTH>::new(&bytes, 123, start);
    for step in 0..8_usize {
        let id = start.wrapping_add(step);
        let found = take(&mut direct, id);
        assert!(found.is_some(), "recent {id}");
        assert_eq!(found, take(&mut reference, id), "recent {id}");
        assert_eq!(direct.rest, reference.rest, "recent {id}");
    }
}

fn exercise_adversarial_operands<const WIDTH: usize>(id: usize) {
    let prev = id.wrapping_sub(1);
    let tail_arg = format!(",\"fn\":{prev}}},\"ie\":{id}}}\n{:160}", "");
    let head_fn = format!("{{\"app\":{{\"arg\":{prev},\"fn\":");
    let tail_fn = format!("}},\"ie\":{id}}}\n{:160}", "");
    let head_lam = format!("{{\"ie\":{id},\"lam\":{{\"binderInfo\":\"default\",\"body\":");
    let tail_body = format!(",\"name\":0,\"type\":{prev}}}}}\n{:160}", "");
    let head_forall = format!(
        "{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{prev},\"name\":0,\"type\":"
    );
    let tail_forall = format!("}},\"ie\":{id}}}\n{:160}", "");
    for fill in [0x00_u8, 0xff_u8] {
        let pad = [fill; WIDTH];
        for (head, tail) in [
            (b"{\"app\":{\"arg\":".as_slice(), tail_arg.as_bytes()),
            (head_fn.as_bytes(), tail_fn.as_bytes()),
            (head_lam.as_bytes(), tail_body.as_bytes()),
            (head_forall.as_bytes(), tail_forall.as_bytes()),
        ] {
            let mut bytes = Vec::new();
            bytes.extend_from_slice(head);
            bytes.extend_from_slice(&pad);
            bytes.extend_from_slice(tail);
            let mut direct = Direct::<WIDTH>::new(&bytes, 123, id);
            assert!(take(&mut direct, id).is_none(), "{id} {fill:#x}");
            compare::<WIDTH>(&bytes, id, false);
        }
    }
}

#[test]
fn packed_ids_and_mutations_agree_with_the_general_run_reader() {
    exercise::<2>(&[11, 19, 20, 89, 99]);
    exercise::<3>(&[101, 109, 200, 990, 999]);
    exercise::<4>(&[1_001, 1_010, 2_000, 9_990, 9_999]);
    exercise::<5>(&[10_001, 10_010, 20_000, 99_990, 99_999]);
    exercise::<6>(&[100_001, 100_010, 120_000, 900_000, 999_999]);
    exercise::<7>(&[1_000_001, 1_000_100, 9_000_000, 9_999_999]);
    exercise::<8>(&[10_000_001, 12_345_670, 20_000_000, 99_999_999]);
    exercise::<9>(&[
        100_000_001,
        100_000_010,
        113_000_000,
        199_999_999,
        900_000_001,
        999_999_999,
    ]);
    exercise_recent::<2>(15);
    exercise_recent::<3>(150);
    exercise_recent::<4>(1_500);
    exercise_recent::<5>(15_000);
    exercise_recent::<6>(150_000);
    exercise_recent::<7>(1_500_000);
    exercise_recent::<8>(15_000_000);
    exercise_recent::<9>(150_000_000);
    exercise_adversarial_operands::<2>(15);
    exercise_adversarial_operands::<3>(150);
    exercise_adversarial_operands::<4>(1_500);
    exercise_adversarial_operands::<5>(15_000);
    exercise_adversarial_operands::<6>(150_000);
    exercise_adversarial_operands::<7>(1_500_000);
    exercise_adversarial_operands::<8>(15_000_000);
    exercise_adversarial_operands::<9>(150_000_000);
}
