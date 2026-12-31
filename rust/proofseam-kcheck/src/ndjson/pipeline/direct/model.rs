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

#[test]
fn packed_ids_and_mutations_agree_with_the_general_run_reader() {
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
}
