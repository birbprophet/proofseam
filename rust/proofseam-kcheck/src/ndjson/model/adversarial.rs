use std::fmt::Write as _;

use proofseam_kcheck_core::limits::Limits;

use super::super::handle_bytes;
use super::super::tests::META;
use super::{
    NAME, direct_reads, read_generic, read_raw_bytes, read_stream, reading, shared, shared_reading,
    tree,
};
use crate::json::JsonBuffers;
use crate::json::model::Generator;

#[test]
fn numeric_and_escaped_names_agree_across_direct_and_json_lanes() {
    let mut stream = format!("{META}\n");
    let mut expected = vec![String::new()];
    let mut next_id = 1_usize;
    for (pre, part, want) in [
        (0_usize, "Foo", "Foo"),
        (1, "0", "Foo.\\0"),
        (0, "42", "\\42"),
        (1, "a.b\\c", "Foo.a\\.b\\\\c"),
        (0, "αβ😀", "αβ😀"),
    ] {
        let escaped = part.replace('\\', "\\\\");
        let _ = writeln!(
            stream,
            r#"{{"in":{next_id},"str":{{"pre":{pre},"str":"{escaped}"}}}}"#
        );
        expected.push(String::from(want));
        next_id = next_id.saturating_add(1);
    }
    let nums = [
        0_u64,
        1,
        9,
        10,
        99,
        100,
        12_345_678,
        999_999_999,
        1_000_000_000,
        123_456_789_012_345,
        1_234_567_890_123_456,
        12_345_678_901_234_567,
        u64::from(u32::MAX),
        u64::MAX.saturating_sub(1),
        u64::MAX,
    ];
    for &num in &nums {
        for pre in [0_usize, 1, 5] {
            for pre_first in [false, true] {
                if pre_first {
                    let _ = writeln!(
                        stream,
                        r#"{{"in":{next_id},"num":{{"pre":{pre},"i":{num}}}}}"#
                    );
                } else {
                    let _ = writeln!(
                        stream,
                        r#"{{"in":{next_id},"num":{{"i":{num},"pre":{pre}}}}}"#
                    );
                }
                let want = match expected.get(pre).map_or("", String::as_str) {
                    "" => num.to_string(),
                    prefix => format!("{prefix}.{num}"),
                };
                expected.push(want);
                next_id = next_id.saturating_add(1);
            }
        }
    }
    let spaced = stream.replace('\n', "\n ");
    let fast = reading(&stream, Limits::DEFAULT);
    let slow = reading(&spaced, Limits::DEFAULT);
    assert_eq!(fast.0, Ok(()));
    assert_eq!(fast, slow);
    assert_eq!(fast.3, expected);
    let shared_fast = shared_reading(&stream, Limits::DEFAULT, 1 << 16);
    let shared_slow = shared_reading(&spaced, Limits::DEFAULT, 1 << 16);
    assert_eq!(shared_fast, shared_slow);
    assert_eq!(shared_fast.0, Ok(()));
    assert_eq!(shared_fast.1, fast.1);
    let padded = format!("{stream}{:16}", "");
    let direct = direct_reads(tree(Limits::DEFAULT), padded.as_bytes());
    assert_eq!(direct, next_id.saturating_sub(2));
}

#[test]
fn every_name_and_constant_byte_mutation_agrees_with_the_json_reader() {
    let compare = |line: &[u8]| {
        let level = br#"{"il":1,"param":1}"#.as_slice();
        let next = br#"{"in":3,"num":{"i":7,"pre":2}}"#.as_slice();
        let pad = [b' '; 200];
        let lines = [META.as_bytes(), NAME.as_bytes(), level, line, next, &pad];
        let bytes = lines.join(&b'\n');
        let mut fast = shared(Limits::DEFAULT);
        let read = read_stream(&mut bytes.as_slice(), &mut fast);
        let mut slow = shared(Limits::DEFAULT);
        let wanted = read_generic(&bytes, &mut slow);
        let text = String::from_utf8_lossy(line);
        assert_eq!(read, wanted, "{text}");
        assert_eq!(fast.counts(), slow.counts(), "{text}");
        assert_eq!(fast.free_ids, slow.free_ids, "{text}");
        assert_eq!(fast.store.contents(), slow.store.contents(), "{text}");
        read.is_ok()
    };
    let (mut accepted, mut refused) = (0_usize, 0_usize);
    for line in [
        r#"{"in":2,"num":{"i":0,"pre":1}}"#,
        r#"{"in":2,"num":{"i":01,"pre":1}}"#,
        r#"{"in":2,"num":{"i":12345678,"pre":1}}"#,
        r#"{"in":2,"num":{"i":1595704765,"pre":0}}"#,
        r#"{"in":2,"num":{"i":123456789012345,"pre":1}}"#,
        r#"{"in":2,"num":{"i":1234567890123456,"pre":1}}"#,
        r#"{"in":2,"num":{"i":18446744073709551615,"pre":1}}"#,
        r#"{"in":2,"num":{"i":18446744073709551616,"pre":1}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"plain"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"αβ😀.x"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"\ud83d\ude00\n"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"\ud83d"}}"#,
        r#"{"in":2,"str":{"pre":0,"pre":0,"str":"x"}}"#,
        r#"{"const":{"name":1,"us":[]},"ie":0}"#,
        r#"{"const":{"name":1,"us":[0,1]},"ie":0}"#,
    ] {
        let mut bytes = line.as_bytes().to_vec();
        let mut count = |ok: bool| {
            let slot = if ok { &mut accepted } else { &mut refused };
            *slot = slot.saturating_add(1);
        };
        count(compare(&bytes));
        for pos in 0..bytes.len() {
            count(compare(bytes.get(..pos).unwrap_or_default()));
            let Some(&old) = bytes.get(pos) else { continue };
            for value in [
                0xff, 0xc0, 0x80, 0, b'0', b'1', b'9', b',', b'"', b'\\', b' ', b'\n',
            ] {
                if let Some(slot) = bytes.get_mut(pos) {
                    *slot = value;
                }
                count(compare(&bytes));
            }
            if let Some(slot) = bytes.get_mut(pos) {
                *slot = old;
            }
        }
    }
    assert!(accepted > 300 && refused > 3_000, "{accepted} {refused}");
}

fn shuffled_object(generator: &mut Generator, mut fields: Vec<String>) -> String {
    let len = fields.len();
    for i in (1..len).rev() {
        let j = generator.below(i.saturating_add(1));
        fields.swap(i, j);
    }
    format!("{{{}}}", fields.join(","))
}

fn permuted_expr_pair(
    generator: &mut Generator,
    [id, name_id, nonzero_name]: [usize; 3],
    [a, b, c, name, level]: [usize; 5],
) -> (String, String) {
    let info =
        generator.pick("default|default|implicit|strictImplicit|instImplicit|default2|inst|");
    let flag = generator.pick("true|false");
    let kind = generator.below(9);
    let ie = format!(r#""ie":{id}"#);
    match kind {
        0 | 1 => {
            let inner = shuffled_object(
                generator,
                vec![
                    format!(r#""name":{name}"#),
                    format!(r#""type":{a}"#),
                    format!(r#""body":{b}"#),
                    format!(r#""binderInfo":"{info}""#),
                ],
            );
            let tag = if kind == 0 { "forallE" } else { "lam" };
            (ie, format!(r#""{tag}":{inner}"#))
        }
        2 => {
            let bvar = if generator.below(16) == 0 {
                String::from("4294967296")
            } else {
                a.to_string()
            };
            (ie, format!(r#""bvar":{bvar}"#))
        }
        3 => (ie, format!(r#""sort":{level}"#)),
        4 => {
            let inner = shuffled_object(
                generator,
                vec![format!(r#""fn":{a}"#), format!(r#""arg":{b}"#)],
            );
            (ie, format!(r#""app":{inner}"#))
        }
        5 => {
            let us = if generator.below(2) == 0 {
                String::new()
            } else {
                level.to_string()
            };
            let inner = shuffled_object(
                generator,
                vec![
                    format!(r#""name":{nonzero_name}"#),
                    format!(r#""us":[{us}]"#),
                ],
            );
            (ie, format!(r#""const":{inner}"#))
        }
        6 => {
            let inner = shuffled_object(
                generator,
                vec![
                    format!(r#""name":{name}"#),
                    format!(r#""type":{a}"#),
                    format!(r#""value":{b}"#),
                    format!(r#""body":{c}"#),
                    format!(r#""nondep":{flag}"#),
                ],
            );
            (ie, format!(r#""letE":{inner}"#))
        }
        7 => {
            let idx = if generator.below(16) == 0 {
                String::from("4294967296")
            } else {
                c.to_string()
            };
            let inner = shuffled_object(
                generator,
                vec![
                    format!(r#""typeName":{nonzero_name}"#),
                    format!(r#""idx":{idx}"#),
                    format!(r#""struct":{a}"#),
                ],
            );
            (ie, format!(r#""proj":{inner}"#))
        }
        _ => {
            let num = match generator.below(6) {
                0 => u64::MAX.to_string(),
                1 => String::from("18446744073709551616"),
                2 => String::from("0"),
                _ => a.to_string(),
            };
            let inner = shuffled_object(
                generator,
                vec![format!(r#""pre":{name}"#), format!(r#""i":{num}"#)],
            );
            (format!(r#""in":{name_id}"#), format!(r#""num":{inner}"#))
        }
    }
}

fn permuted_record(generator: &mut Generator, [names, levels, exprs]: [usize; 3]) -> String {
    let mut pick_id = |count: usize| {
        if generator.below(30) == 0 {
            count.saturating_add(generator.below(3))
        } else {
            generator.below(count.max(1))
        }
    };
    let [a, b, c] = [pick_id(exprs), pick_id(exprs), pick_id(exprs)];
    let [name, level] = [pick_id(names), pick_id(levels)];
    let id = if generator.below(40) == 0 { a } else { exprs };
    let name_id = if generator.below(40) == 0 {
        name
    } else {
        names
    };
    let nonzero_name = if generator.below(8) == 0 {
        0
    } else {
        name.max(1).min(names.saturating_sub(1))
    };
    let (first, second) = permuted_expr_pair(
        generator,
        [id, name_id, nonzero_name],
        [a, b, c, name, level],
    );
    let line = if generator.below(2) == 0 {
        format!("{{{second},{first}}}")
    } else {
        format!("{{{first},{second}}}")
    };
    adversarial_mutate(generator, line)
}

fn adversarial_mutate(generator: &mut Generator, line: String) -> String {
    match generator.below(64) {
        0 => line.replacen('}', r#","extra":0}"#, 1),
        1 => format!("{line} "),
        2 => format!("{line}x"),
        3 => line.replacen('}', r#","ie":0}"#, 1),
        4 => line.replacen(r#""pre":"#, r#""pre":0,"pre":"#, 1),
        5 => line.replacen(r#""name":"#, r#""name":0,"name":"#, 1),
        6 => line.replacen(r#""bvar":"#, r#""bvar":4294967296,"bvar":"#, 1),
        7 => line.replacen(r#""bvar":"#, r#""bvar":01,"x":"#, 1),
        8 => line.replacen(r#""ie":"#, r#""\u0069e":"#, 1),
        9 => line.replacen(r#""pre":"#, r#""\u0070re":"#, 1),
        10 => line.replacen(r#""default""#, r#""default\u0020""#, 1),
        11 => line.replacen(r#""default""#, r#""default\\""#, 1),
        12 => line.replacen(":0", ":00", 1),
        13 => line.replacen(":0", ":-1", 1),
        14 => line.replacen(":0", ":1.5", 1),
        15 => format!("{line}\r"),
        16 => line.replacen(r#""binderInfo":"#, r#""binderInfo":0,"x":"#, 1),
        17 => line.replacen(r#""type":"#, r#""type":0,"type":"#, 1),
        18 => generator.mutate(line),
        19 => format!("{line}{}", generator.pick("\x0b|\x0c|\u{00a0}|\u{feff}")),
        20 => format!("{}{line}", generator.pick("\x0b|\x0c|\u{00a0}|\u{feff}")),
        21 => format!(" {line}{} ", generator.pick("\x0b|\x0c|\u{00a0}|\u{feff}")),
        22 => String::from(generator.pick("\x0b|\x0c|\u{00a0}|\u{feff}")),
        _ => line,
    }
}

#[test]
fn permuted_orders_and_adversarial_records_agree_with_json_reader() {
    let mut generator = Generator(107);
    let (mut accepted, mut refused, mut invalid_utf8) = (0_usize, 0_usize, 0_usize);
    for round in 0..12_000_u32 {
        let mut stream =
            format!("{META}\n{NAME}\n{{\"il\":1,\"succ\":0}}\n{{\"ie\":0,\"sort\":0}}\n");
        let mut probe = tree(Limits::DEFAULT);
        assert_eq!(read_stream(&mut stream.as_bytes(), &mut probe), Ok(()));
        for _ in 0..generator.below(18).saturating_add(1) {
            let counts = probe.counts();
            let line = permuted_record(&mut generator, counts);
            stream.extend([&line, "\n"]);
            if handle_bytes(&mut probe, 0, line.as_bytes(), &mut JsonBuffers::default()).is_err() {
                break;
            }
        }
        let mut limits = Limits::DEFAULT;
        if generator.below(5) == 0 {
            limits.max_nodes = u32::try_from(generator.below(20)).unwrap_or(0).max(1);
        }
        let size = generator.below(256).saturating_add(1);
        if generator.below(25) == 0 {
            let mut raw = stream.into_bytes();
            let at = generator.below(raw.len().saturating_sub(META.len()).max(1));
            let pos = META
                .len()
                .saturating_add(1)
                .saturating_add(at)
                .min(raw.len());
            raw.insert(pos, 0xff);
            let mut spaced_raw = Vec::with_capacity(raw.len().saturating_add(32));
            for &b in &raw {
                spaced_raw.push(b);
                if b == b'\n' {
                    spaced_raw.push(b' ');
                }
            }
            let fast = read_raw_bytes(&raw, limits, size);
            let slow = read_raw_bytes(&spaced_raw, limits, 1 << 16);
            assert_eq!(fast, slow, "raw round {round}");
            invalid_utf8 = invalid_utf8.saturating_add(1);
            continue;
        }
        if generator.below(6) == 0 {
            stream.pop();
        }
        let spaced = stream.replace('\n', "\n ");
        let (fast, slow) = (reading(&stream, limits), reading(&spaced, limits));
        assert_eq!(fast, slow, "round {round}:\n{stream}");
        let shared_fast = shared_reading(&stream, limits, size);
        let shared_slow = shared_reading(&spaced, limits, 1 << 16);
        assert_eq!(shared_fast, shared_slow, "shared round {round}:\n{stream}");
        if fast.0.is_ok() {
            accepted = accepted.saturating_add(1);
        } else {
            refused = refused.saturating_add(1);
        }
    }
    assert!(
        accepted > 1_000 && refused > 5_000 && invalid_utf8 > 200,
        "{accepted} {refused} {invalid_utf8}"
    );
}

#[test]
fn deep_non_canonical_stream_agrees_with_json_reader() {
    let mut stream = format!(
        "{META}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"deep\"}}}}\n{{\"ie\":0,\"sort\":0}}\n{{\"ie\":1,\"bvar\":256}}\n{{\"ie\":2,\"bvar\":0}}\n"
    );
    let mut next = 3_usize;
    let mut ty = 1_usize;
    let mut value = 2_usize;
    for idx in (0..256_usize).rev() {
        let dom = next;
        next = next.saturating_add(1);
        let _ = writeln!(stream, r#"{{"ie":{dom},"bvar":{idx}}}"#);
        let next_ty = next;
        next = next.saturating_add(1);
        let _ = writeln!(
            stream,
            r#"{{"ie":{next_ty},"forallE":{{"name":0,"type":{dom},"body":{ty},"binderInfo":"default"}}}}"#
        );
        ty = next_ty;
        let next_val = next;
        next = next.saturating_add(1);
        let _ = writeln!(
            stream,
            r#"{{"ie":{next_val},"lam":{{"name":0,"type":{dom},"body":{value},"binderInfo":"default"}}}}"#
        );
        value = next_val;
    }
    let next_ty = next;
    next = next.saturating_add(1);
    let _ = writeln!(
        stream,
        r#"{{"ie":{next_ty},"forallE":{{"name":0,"type":0,"body":{ty},"binderInfo":"default"}}}}"#
    );
    let next_val = next;
    let _ = writeln!(
        stream,
        r#"{{"ie":{next_val},"lam":{{"name":0,"type":0,"body":{value},"binderInfo":"default"}}}}"#
    );
    let _ = writeln!(
        stream,
        r#"{{"thm":{{"name":1,"levelParams":[],"type":{next_ty},"value":{next_val},"all":[1]}}}}"#
    );
    let spaced = stream.replace('\n', "\n ");
    let fast = shared_reading(&stream, Limits::DEFAULT, 1 << 16);
    let slow = shared_reading(&spaced, Limits::DEFAULT, 1 << 16);
    assert_eq!(fast.0, Ok(()));
    assert_eq!(fast, slow);
    let chunked = shared_reading(&stream, Limits::DEFAULT, 64);
    assert_eq!(chunked, slow);
}
