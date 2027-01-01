use proofseam_kcheck_core::limits::Limits;

use super::super::tests::META;
use super::super::{CheckErrorKind, handle_bytes};
use super::lanes::{extended_line, mixed_line};
use super::{read_raw_bytes, read_stream, shared};
use crate::json::JsonBuffers;
use crate::json::model::Generator;

const NON_JSON_WS: [char; 9] = [
    '\x0b', '\x0c', '\u{0085}', '\u{00a0}', '\u{2000}', '\u{2028}', '\u{2029}', '\u{3000}',
    '\u{feff}',
];

fn assert_non_json_ws_rejected(prefix: &str, bad_line: &str, with_newline: bool) {
    let line_no = prefix
        .bytes()
        .filter(|&b| b == b'\n')
        .count()
        .saturating_add(1);
    let mut probe = shared(Limits::DEFAULT);
    assert_eq!(read_stream(&mut prefix.as_bytes(), &mut probe), Ok(()));
    let framed = format!("{bad_line}\n        ");
    let framed_bytes = framed.as_bytes();
    assert_eq!(probe.read_run(framed_bytes, line_no), Ok((framed_bytes, 0)));
    assert_eq!(probe.read_record(framed_bytes), None);
    assert_eq!(probe.read_entry(framed_bytes, line_no), None);
    let fallback = handle_bytes(
        &mut probe,
        line_no,
        bad_line.as_bytes(),
        &mut JsonBuffers::default(),
    );
    assert!(
        fallback.is_err(),
        "fallback accepted non-JSON whitespace: {bad_line:?}"
    );
    if let Err(fallback_err) = fallback {
        assert_eq!(fallback_err.kind, CheckErrorKind::Parse, "{bad_line:?}");
        assert_eq!(fallback_err.line, line_no, "{bad_line:?}");
        let ending = if with_newline { "\n" } else { "" };
        let direct_stream = format!("{prefix}{bad_line}{ending}");
        let spaced_stream = format!("{prefix} {bad_line}{ending}");
        for size in [1_usize, 7, 64, 4096] {
            let fast = read_raw_bytes(direct_stream.as_bytes(), Limits::DEFAULT, size);
            let slow = read_raw_bytes(spaced_stream.as_bytes(), Limits::DEFAULT, size);
            assert_eq!(fast.0, Err(fallback_err.clone()), "{bad_line:?}");
            assert_eq!(slow.0, Err(fallback_err.clone()), "{bad_line:?}");
            assert_eq!(fast, slow, "{bad_line:?}");
        }
    }
}

fn assert_rfc_ws_accepted(prefix: &str, record: &str) {
    for wrapped in [
        format!("{prefix}{record}\n"),
        format!("{prefix} \t{record}\t \r\n"),
        format!("{prefix} \t\r\n{record} \r\n \t\r\n"),
    ] {
        let mut state = shared(Limits::DEFAULT);
        assert_eq!(
            read_stream(&mut wrapped.as_bytes(), &mut state),
            Ok(()),
            "{wrapped:?}"
        );
    }
}

#[test]
fn non_json_whitespace_is_rejected_by_direct_and_fallback_paths() {
    let sort_prefix = format!("{META}\n");
    let sort_line = r#"{"ie":0,"sort":0}"#;
    assert_rfc_ws_accepted(&sort_prefix, sort_line);
    for ws in NON_JSON_WS {
        for bad_line in [
            format!("{sort_line}{ws}"),
            format!("{sort_line}{ws} \t\r"),
            format!("{ws}{sort_line}"),
            format!(" \t{ws}{sort_line}"),
            ws.to_string(),
            format!(" \t{ws}\r"),
        ] {
            assert_non_json_ws_rejected(&sort_prefix, &bad_line, true);
            assert_non_json_ws_rejected(&sort_prefix, &bad_line, false);
        }
    }

    let rich_prefix = format!(
        concat!(
            "{}\n",
            "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"a\"}}}}\n",
            "{{\"il\":1,\"succ\":0}}\n",
            "{{\"ie\":0,\"sort\":0}}\n",
            "{{\"ie\":1,\"sort\":1}}\n",
            "{{\"ie\":2,\"bvar\":0}}\n",
            "{{\"ie\":3,\"bvar\":1}}\n",
            "{{\"ie\":4,\"forallE\":{{\"name\":0,\"type\":2,\"body\":3,\"binderInfo\":\"default\"}}}}\n",
            "{{\"ie\":5,\"forallE\":{{\"name\":0,\"type\":0,\"body\":4,\"binderInfo\":\"default\"}}}}\n",
            "{{\"ie\":6,\"lam\":{{\"name\":0,\"type\":2,\"body\":2,\"binderInfo\":\"default\"}}}}\n",
            "{{\"ie\":7,\"lam\":{{\"name\":0,\"type\":0,\"body\":6,\"binderInfo\":\"default\"}}}}\n",
        ),
        META
    );
    let lanes = [
        r#"{"in":2,"str":{"pre":1,"str":"b"}}"#,
        r#"{"in":2,"num":{"pre":1,"i":7}}"#,
        r#"{"in":2,"num":{"i":7,"pre":1}}"#,
        r#"{"ie":8,"sort":0}"#,
        r#"{"ie":8,"bvar":0}"#,
        r#"{"app":{"arg":0,"fn":1},"ie":8}"#,
        r#"{"ie":8,"app":{"fn":1,"arg":0}}"#,
        r#"{"ie":8,"lam":{"binderInfo":"default","body":0,"name":0,"type":0}}"#,
        r#"{"forallE":{"name":0,"type":0,"body":0,"binderInfo":"default"},"ie":8}"#,
        r#"{"const":{"name":1,"us":[0]},"ie":8}"#,
        r#"{"ie":8,"letE":{"name":0,"type":0,"value":0,"body":0,"nondep":false}}"#,
        r#"{"ie":8,"proj":{"typeName":1,"idx":0,"struct":0}}"#,
        r#"{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}"#,
        r#"{"thm":{"all":[1],"levelParams":[],"name":1,"type":5,"value":7}}"#,
    ];
    for record in lanes {
        assert_rfc_ws_accepted(&rich_prefix, record);
        for ws in NON_JSON_WS {
            assert_non_json_ws_rejected(&rich_prefix, &format!("{record}{ws}"), true);
            assert_non_json_ws_rejected(&rich_prefix, &format!("{ws}{record}"), true);
        }
    }

    let mut generator = Generator(131);
    let mut checked = 0_usize;
    for _ in 0..200_u32 {
        let (_, record) = if generator.below(2) == 0 {
            extended_line(&mut generator, [2, 2, 8])
        } else {
            mixed_line(&mut generator, [2, 2, 8])
        };
        let clean = format!("{rich_prefix}{record}\n");
        let mut probe = shared(Limits::DEFAULT);
        if read_stream(&mut clean.as_bytes(), &mut probe).is_err() {
            continue;
        }
        let ws = NON_JSON_WS
            .get(generator.below(NON_JSON_WS.len()))
            .copied()
            .unwrap_or('\x0b');
        let bad_line = match generator.below(4) {
            0 => format!("{record}{ws}"),
            1 => format!("{ws}{record}"),
            2 => format!(" \t{record}{ws} \r"),
            _ => format!(" {ws} "),
        };
        assert_non_json_ws_rejected(&rich_prefix, &bad_line, generator.below(2) == 0);
        checked = checked.saturating_add(1);
    }
    assert!(checked > 100, "only {checked} generated records checked");
}
