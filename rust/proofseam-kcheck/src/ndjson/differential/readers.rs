use std::fmt::Write as _;

use proofseam_kcheck_core::nbe::Switches;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::super::block::Block;
use super::super::store::Shared;
use super::super::tests::META;
use super::super::{Pool, StreamState, handle_bytes, read_stream};
use super::LIMITS;
use crate::json::JsonBuffers;

fn rich_ndjson_stream() -> String {
    let mut stream = String::new();
    let _ = writeln!(stream, "{META}");
    let _ = writeln!(stream, r#"{{"in":1,"str":{{"pre":0,"str":"Nat"}}}}"#);
    let _ = writeln!(stream, r#"{{"in":2,"str":{{"pre":1,"str":"succ"}}}}"#);
    let _ = writeln!(stream, r#"{{"in":3,"num":{{"i":7,"pre":2}}}}"#);
    let _ = writeln!(stream, r#"{{"il":1,"succ":0}}"#);
    let _ = writeln!(stream, r#"{{"il":2,"param":1}}"#);
    let _ = writeln!(stream, r#"{{"il":3,"max":[1,2]}}"#);
    let _ = writeln!(stream, r#"{{"il":4,"imax":[2,1]}}"#);
    let _ = writeln!(stream, r#"{{"ie":0,"sort":0}}"#);
    let _ = writeln!(stream, r#"{{"sort":1,"ie":1}}"#);
    let _ = writeln!(stream, r#"{{"bvar":0,"ie":2}}"#);
    let _ = writeln!(stream, r#"{{"ie":3,"bvar":1}}"#);
    let _ = writeln!(stream, r#"{{"const":{{"name":1,"us":[]}},"ie":4}}"#);
    let _ = writeln!(stream, r#"{{"ie":5,"const":{{"name":2,"us":[1,2]}}}}"#);
    let _ = writeln!(
        stream,
        r#"{{"ie":6,"proj":{{"idx":0,"struct":4,"typeName":1}}}}"#
    );
    let _ = writeln!(
        stream,
        r#"{{"ie":7,"letE":{{"body":2,"name":0,"nondep":false,"type":4,"value":5}}}}"#
    );
    let _ = writeln!(
        stream,
        r#"{{"ie":8,"letE":{{"body":3,"name":1,"nondep":true,"type":4,"value":6}}}}"#
    );
    let _ = writeln!(stream, r#"{{"ie":9,"natVal":"42"}}"#);
    let _ = writeln!(stream, r#"{{"ie":10,"strVal":"ok"}}"#);
    for id in 11..1_050_usize {
        let prev = id.saturating_sub(1);
        let anchor = if id > 20 { 15 } else { 4 };
        let line = match id.checked_rem(19) {
            Some(0) => format!(
                r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{anchor},"name":1,"type":{prev}}}}}"#
            ),
            Some(1) => format!(
                r#"{{"forallE":{{"binderInfo":"implicit","body":{prev},"name":0,"type":{anchor}}},"ie":{id}}}"#
            ),
            Some(2) => format!(r#"{{"ie":{id},"sort":1}}"#),
            Some(3) => format!(r#"{{"sort":2,"ie":{id}}}"#),
            Some(4) => format!(r#"{{"bvar":0,"ie":{id}}}"#),
            Some(5) => format!(r#"{{"ie":{id},"bvar":2}}"#),
            Some(6) => format!(r#"{{"const":{{"name":2,"us":[0,1]}},"ie":{id}}}"#),
            Some(7) => format!(r#"{{"ie":{id},"const":{{"name":1,"us":[]}}}}"#),
            Some(8) => {
                format!(r#"{{"ie":{id},"proj":{{"idx":1,"struct":{anchor},"typeName":2}}}}"#)
            }
            Some(9) => format!(
                r#"{{"ie":{id},"letE":{{"body":{prev},"name":0,"nondep":false,"type":{anchor},"value":4}}}}"#
            ),
            _ => format!(r#"{{"app":{{"arg":{anchor},"fn":{prev}}},"ie":{id}}}"#),
        };
        let _ = writeln!(stream, "{line}");
    }
    stream
}

#[test]
fn fast_and_parallel_readers_produce_identical_graphs_to_general_parser() {
    let snapshot_generic = |bytes: &[u8]| {
        let store = Shared::new(LIMITS, LIMITS.max_nodes, Switches::ALL, Pool::ALONE);
        let mut state =
            StreamState::new(store, AxiomPolicy::strict(), LIMITS, LIMITS.max_nodes, true);
        let mut result = Ok(());
        let mut line_no = 1_usize;
        for line in bytes.split(|&b| b == b'\n') {
            if let Err(err) = handle_bytes(&mut state, line_no, line, &mut JsonBuffers::default()) {
                result = Err(err);
                break;
            }
            line_no = line_no.saturating_add(1);
        }
        (result, state.free_ids, state.store.contents())
    };

    let snapshot_reader = |bytes: &[u8], readers: usize, block: usize| {
        let pool = Pool {
            readers,
            block,
            ..Pool::ALONE
        };
        let store = Shared::new(LIMITS, LIMITS.max_nodes, Switches::ALL, pool);
        let mut state =
            StreamState::new(store, AxiomPolicy::strict(), LIMITS, LIMITS.max_nodes, true);
        let result = read_stream(bytes, &mut state, pool);
        (result, state.free_ids, state.store.contents())
    };

    let stream = rich_ndjson_stream();
    let escaped_meta = stream.replace(r#""version":"3.1.0""#, r#""version":"\u0033.2.0""#);
    let escaped_key = stream.replace(r#""arg":15"#, r#""\u0061rg":15"#);
    let duplicate_key = stream.replace(r#""ie":12}"#, r#""ie":12,"ie":12}"#);
    let out_of_order = stream.replace(r#""ie":150}"#, r#""ie":151}"#);
    let truncated = stream
        .get(..stream.len().saturating_sub(17))
        .unwrap_or_default()
        .to_string();
    let mut bad_utf8 = stream.as_bytes().to_vec();
    let mid = bad_utf8.len().checked_div(2).unwrap_or(0);
    if let Some(slot) = bad_utf8.get_mut(mid) {
        *slot = 0xff;
    }

    let nul_operand = stream
        .replace(
            r#"{"app":{"arg":4,"fn":14},"ie":15}"#,
            "{\"app\":{\"arg\":\0\0,\"fn\":14},\"ie\":15}",
        )
        .into_bytes();
    let mut ff_operand = stream.as_bytes().to_vec();
    let needle = b"{\"app\":{\"arg\":15,\"fn\":28},\"ie\":29}";
    if let Some(pos) = ff_operand
        .windows(needle.len())
        .position(|window| window == needle)
        && let Some(pair) = ff_operand.get_mut(pos.saturating_add(14)..pos.saturating_add(16))
    {
        pair.fill(0xff);
    }

    let cases: [(&str, &[u8], bool); 9] = [
        ("canonical", stream.as_bytes(), true),
        ("escaped_meta", escaped_meta.as_bytes(), true),
        ("escaped_key", escaped_key.as_bytes(), true),
        ("duplicate_key", duplicate_key.as_bytes(), false),
        ("out_of_order", out_of_order.as_bytes(), false),
        ("truncated", truncated.as_bytes(), false),
        ("invalid_utf8", &bad_utf8, false),
        ("nul_operand", &nul_operand, false),
        ("ff_operand", &ff_operand, false),
    ];

    for (label, bytes, expected_ok) in cases {
        let reference = snapshot_generic(bytes);
        assert_eq!(reference.0.is_ok(), expected_ok, "{label}");
        for (readers, block) in [(1, 0), (2, 97), (4, 211), (8, 4093)] {
            let got = snapshot_reader(bytes, readers, block);
            assert_eq!(got, reference, "{label} readers={readers} block={block}");
        }
    }
}

#[test]
fn width_five_streams_match_general_parser() {
    let mut stream = String::new();
    let _ = writeln!(stream, "{META}");
    let _ = writeln!(stream, r#"{{"ie":0,"sort":0}}"#);
    for id in 1..10_040_usize {
        let prev = id.saturating_sub(1);
        let arg = if id > 10_005 { 10_002 } else { 0 };
        let _ = writeln!(stream, r#"{{"app":{{"arg":{arg},"fn":{prev}}},"ie":{id}}}"#);
    }
    let nul_w5 = stream
        .replace(
            r#"{"app":{"arg":10002,"fn":10019},"ie":10020}"#,
            "{\"app\":{\"arg\":\0\0\0\0\0,\"fn\":10019},\"ie\":10020}",
        )
        .into_bytes();
    let mut ff_w5 = stream.as_bytes().to_vec();
    let needle = b"{\"app\":{\"arg\":10002,\"fn\":10019},\"ie\":10020}";
    if let Some(pos) = ff_w5
        .windows(needle.len())
        .position(|window| window == needle)
        && let Some(slice) = ff_w5.get_mut(pos.saturating_add(14)..pos.saturating_add(19))
    {
        slice.fill(0xff);
    }

    let snapshot_generic = |bytes: &[u8]| {
        let store = Shared::new(LIMITS, LIMITS.max_nodes, Switches::ALL, Pool::ALONE);
        let mut state =
            StreamState::new(store, AxiomPolicy::strict(), LIMITS, LIMITS.max_nodes, true);
        let mut result = Ok(());
        let mut line_no = 1_usize;
        for line in bytes.split(|&b| b == b'\n') {
            if let Err(err) = handle_bytes(&mut state, line_no, line, &mut JsonBuffers::default()) {
                result = Err(err);
                break;
            }
            line_no = line_no.saturating_add(1);
        }
        (result, state.free_ids, state.store.contents())
    };

    for (label, bytes, expected_ok) in [
        ("width5_valid", stream.as_bytes(), true),
        ("width5_nul", nul_w5.as_slice(), false),
        ("width5_ff", ff_w5.as_slice(), false),
    ] {
        let reference = snapshot_generic(bytes);
        assert_eq!(reference.0.is_ok(), expected_ok, "{label}");
        for (readers, block) in [(1, 0), (2, 1021), (4, 4093)] {
            let pool = Pool {
                readers,
                block,
                ..Pool::ALONE
            };
            let store = Shared::new(LIMITS, LIMITS.max_nodes, Switches::ALL, pool);
            let mut state =
                StreamState::new(store, AxiomPolicy::strict(), LIMITS, LIMITS.max_nodes, true);
            let result = read_stream(bytes, &mut state, pool);
            assert_eq!(
                (result, state.free_ids, state.store.contents()),
                reference,
                "{label} readers={readers} block={block}"
            );
        }
    }
}

#[test]
fn packed_block_decode_handles_valid_and_adversarial_widths() {
    for (width, id) in [
        (2_usize, 15_usize),
        (3, 150),
        (4, 1_500),
        (5, 15_000),
        (6, 150_000),
        (7, 1_500_000),
        (8, 15_000_000),
        (9, 150_000_000),
    ] {
        let prev = id.wrapping_sub(1);
        let arg = id.wrapping_sub(3);
        let next = id.wrapping_add(1);
        let first = format!(r#"{{"app":{{"arg":{arg},"fn":{prev}}},"ie":{id}}}"#);
        let second = format!(r#"{{"app":{{"arg":{arg},"fn":{id}}},"ie":{next}}}"#);
        let mut valid_block = Block {
            bytes: format!("{first}\n{second}\n{:160}", "").into_bytes(),
            ..Block::default()
        };
        valid_block.decode();
        assert_eq!(
            valid_block.nodes.len(),
            2,
            "width {width} id {id} valid block"
        );

        let tail = format!(",\"fn\":{prev}}},\"ie\":{id}}}\n{:160}", "");
        for fill in [0x00_u8, 0xff_u8] {
            let mut bad_bytes = Vec::new();
            bad_bytes.extend_from_slice(b"{\"app\":{\"arg\":");
            bad_bytes.resize(bad_bytes.len().saturating_add(width), fill);
            bad_bytes.extend_from_slice(tail.as_bytes());
            let mut bad_block = Block {
                bytes: bad_bytes,
                ..Block::default()
            };
            bad_block.decode();
            assert!(
                bad_block.nodes.is_empty(),
                "width {width} id {id} fill {fill:#x}"
            );
        }
    }
}
