use proofseam_kcheck_core::nbe::Records;

use super::{Decimal, Direct, packed};
use crate::json::model::Generator;
use crate::json::{JsonBuffers, JsonObject, JsonValue, parse_json};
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

fn number(obj: &JsonObject<'_>, key: &str) -> Option<u32> {
    obj.get(key)?.as_u64()?.try_into().ok()
}

fn parsed(line: &[u8], id: usize) -> Option<(u8, u32, u32)> {
    let line = std::str::from_utf8(line.strip_suffix(b"\n")?).ok()?;
    let value = parse_json(line, &mut JsonBuffers::default()).ok()?;
    let outer = value.as_object()?;
    if outer.len() != 2 || usize::try_from(number(outer, "ie")?).ok()? != id {
        return None;
    }
    let inner = |key| outer.get(key).and_then(JsonValue::as_object);
    if let Some(app) = inner("app") {
        let pair = (number(app, "fn")?, number(app, "arg")?);
        return (app.len() == 2).then_some((0, pair.0, pair.1));
    }
    let (kind, binder) = match inner("forallE") {
        Some(binder) => (1, binder),
        None => (2, inner("lam")?),
    };
    let info = binder.get("binderInfo")?.as_str()?;
    let known = ["default", "implicit", "instImplicit", "strictImplicit"].contains(&info);
    let named = number(binder, "name")? < 123;
    (known && named && binder.len() == 4).then_some((
        kind,
        number(binder, "type")?,
        number(binder, "body")?,
    ))
}

fn truncations<const WIDTH: usize>(bytes: &[u8], id: usize) {
    let whole = take(&mut Direct::<WIDTH>::new(bytes, 123, id), id);
    for end in 0..bytes.len() {
        let cut = bytes.get(..end).unwrap_or_default();
        let mut direct = Direct::<WIDTH>::new(cut, 123, id);
        let found = take(&mut direct, id);
        assert!(found.is_none() || found == whole, "{id} {cut:?}");
        if found.is_none() {
            assert_eq!(direct.rest, cut);
        }
    }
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
    if let Some((_, first, second)) = found {
        let read = bytes.len().saturating_sub(direct.rest.len());
        let line = bytes.get(..read).unwrap_or_default();
        assert_eq!(found, parsed(line, id), "{id} {bytes:?}");
        assert!(usize::try_from(first.max(second)).is_ok_and(|most| most < id));
    }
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
        let short = generator.below(prev.min(1_000));
        let info = generator.pick("default|implicit|instImplicit|strictImplicit");
        for record in [
            format!(r#"{{"app":{{"arg":{other},"fn":{prev}}},"ie":{id}}}"#),
            format!(r#"{{"app":{{"arg":{prev},"fn":0}},"ie":{id}}}"#),
            format!(r#"{{"app":{{"arg":{short},"fn":{other}}},"ie":{id}}}"#),
            format!(
                r#"{{"ie":{id},"lam":{{"binderInfo":"{info}","body":{prev},"name":122,"type":{other}}}}}"#
            ),
            format!(
                r#"{{"forallE":{{"binderInfo":"{info}","body":{other},"name":0,"type":{prev}}},"ie":{id}}}"#
            ),
        ] {
            let mut bytes = format!("{record}\n{:160}", "").into_bytes();
            compare::<WIDTH>(&bytes, id, true);
            truncations::<WIDTH>(&bytes, id);
            for pos in 0..=record.len() {
                let Some(&old) = bytes.get(pos) else { continue };
                for value in [
                    0xff, 0, 0x80, b'0', b'1', b'9', b'/', b':', b',', b'}', b'"', b' ', b'\n',
                ] {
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
    let head_forall =
        format!("{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{prev},\"name\":0,\"type\":");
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

#[test]
fn rejected_operands_never_pass_the_packed_reader() {
    fn refuse<const WIDTH: usize>(id: usize) {
        let prev = id.wrapping_sub(1);
        let twice = format!("{prev}{prev}");
        for bad in [
            id.to_string(),
            id.wrapping_add(1).to_string(),
            format!("0{prev}"),
            format!("{prev}0"),
            "00".into(),
            "01".into(),
            "-1".into(),
            "1.5".into(),
            "1e1".into(),
            "4294967296".into(),
            "18446744073709551616".into(),
            twice,
            String::new(),
        ] {
            for line in [
                format!(r#"{{"app":{{"arg":{bad},"fn":1}},"ie":{id}}}"#),
                format!(r#"{{"app":{{"arg":1,"fn":{bad}}},"ie":{id}}}"#),
                format!(r#"{{"app":{{"arg":1,"fn":1}},"ie":{bad}0}}"#),
                format!(
                    r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{bad},"name":1,"type":1}}}}"#
                ),
                format!(
                    r#"{{"forallE":{{"binderInfo":"default","body":1,"name":1,"type":{bad}}},"ie":{id}}}"#
                ),
                format!(
                    r#"{{"forallE":{{"binderInfo":"default","body":1,"name":123,"type":1}},"ie":{id}}}"#
                ),
            ] {
                let bytes = format!("{line}\n{:160}", "").into_bytes();
                let found = take(&mut Direct::<WIDTH>::new(&bytes, 123, id), id);
                assert!(found.is_none(), "{line}");
                compare::<WIDTH>(&bytes, id, false);
            }
        }
    }
    refuse::<2>(15);
    refuse::<3>(150);
    refuse::<4>(1_500);
    refuse::<5>(15_000);
    refuse::<6>(150_000);
    refuse::<7>(1_500_000);
    refuse::<8>(15_000_000);
    refuse::<9>(150_000_000);
}

#[test]
fn increments_match_fresh_ids_across_every_carry() {
    fn step<const WIDTH: usize>(first: usize, last: usize) {
        let mut text = packed::<WIDTH>(first);
        for id in first..last {
            text = super::increment(text);
            assert_eq!(text, packed::<WIDTH>(id.saturating_add(1)), "{id}");
        }
    }
    step::<2>(10, 99);
    step::<3>(100, 999);
    step::<4>(1_000, 9_999);
    step::<5>(10_000, 99_999);
    step::<6>(199_000, 201_000);
    step::<7>(1_999_000, 2_001_000);
    step::<8>(19_999_000, 20_001_000);
    step::<9>(119_999_000, 120_001_000);
}

#[test]
fn monomorphic_constants_consume_only_exact_records() {
    fn check<const WIDTH: usize>(id: usize) {
        for line in [
            format!("{{\"const\":{{\"name\":12,\"us\":[]}},\"ie\":{id}}}\n"),
            format!("{{\"ie\":{id},\"const\":{{\"name\":12,\"us\":[]}}}}\n"),
        ] {
            let bytes = format!("{line}{:80}", "").into_bytes();
            for offset in 0..line.len() {
                for byte in [0xff, b'0', b'9', b' ', b'\n', b',', b']', b':'] {
                    let mut changed = bytes.clone();
                    if let Some(slot) = changed.get_mut(offset) {
                        *slot = byte;
                    }
                    let mut reader = Direct::<WIDTH>::new(&changed, 20, id);
                    let before = reader.previous;
                    if let Some(name) = reader.monomorphic() {
                        assert!((1..20).contains(&name));
                        let expected = line.replace("\"name\":12", &format!("\"name\":{name}"));
                        assert_eq!(changed.strip_prefix(expected.as_bytes()), Some(reader.rest));
                        assert_eq!(reader.previous, packed::<WIDTH>(id));
                    } else {
                        assert_eq!(reader.rest, changed);
                        assert_eq!(reader.previous, before);
                    }
                }
            }
            let mut reader = Direct::<WIDTH>::new(&bytes, 20, id);
            assert_eq!(reader.monomorphic(), Some(12));
            assert_eq!(bytes.strip_prefix(line.as_bytes()), Some(reader.rest));
        }
    }
    check::<2>(99);
    check::<3>(110);
    check::<4>(1_100);
    check::<5>(10_100);
    check::<6>(110_000);
    check::<7>(1_100_000);
    check::<8>(11_000_000);
    check::<9>(110_000_000);
}
