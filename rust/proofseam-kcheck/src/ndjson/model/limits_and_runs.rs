use std::fmt::Write as _;
use std::io::{BufReader, Read as _};

use proofseam_kcheck_core::limits::Limits;

use super::super::pipeline::read_blocks;
use super::super::store::Store;
use super::super::tests::META;
use super::super::{CheckError, MAX_LINE_BYTES};
use super::{BVARS, NAME, SharedReading, read_generic, read_stream, shared, shared_reading, tree};

fn parameter_union_stream(padding: usize) -> String {
    let name = |id: usize| format!("{{\"in\":{id},\"str\":{{\"pre\":0,\"str\":\"x{id}\"}}}}\n");
    let param = |id: usize| format!("{{\"il\":{id},\"param\":{id}}}\n");
    let mut head = format!("{META}\n");
    for id in 1..=64 {
        head += &(name(id) + &param(id));
    }
    for id in 1..=64_usize {
        let _ = writeln!(head, "{{\"ie\":{},\"sort\":{id}}}", id.saturating_sub(1));
    }
    let start = 64_usize.saturating_add(padding);
    for id in 64..start {
        let _ = writeln!(head, r#"{{"app":{{"arg":0,"fn":0}},"ie":{id}}}"#);
    }
    for arg in 1..64_usize {
        let id = start.saturating_add(arg).saturating_sub(1);
        let function = if arg == 1 { 0 } else { id.saturating_sub(1) };
        let _ = writeln!(
            head,
            "{{\"app\":{{\"arg\":{arg},\"fn\":{function}}},\"ie\":{id}}}"
        );
    }
    let tail = "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n";
    head + tail
}

#[test]
fn a_refused_run_stops_the_stream_at_its_own_record() {
    let stream = parameter_union_stream(0);
    let mut refusals = 0_usize;
    for max_nodes in 200..1_600 {
        let mut limits = Limits::DEFAULT;
        limits.max_nodes = max_nodes;
        let spaced = stream.replace("\n{", "\n {");
        let fast = shared_reading(&stream, limits, 1 << 18);
        let slow = shared_reading(&spaced, limits, 1 << 18);
        assert_eq!(fast.0, slow.0, "{max_nodes}");
        let refusal = fast.0.err();
        if let Some(error) = refusal.filter(|error| (194..=256).contains(&error.line)) {
            assert_eq!(error.message, "expression limit exceeded");
            refusals = refusals.saturating_add(1);
        }
    }
    assert!(refusals > 100, "{refusals}");
}

#[test]
fn partial_run_refusals_charge_the_same_ids_as_json() {
    let stream = parameter_union_stream(512);
    let bytes = stream.as_bytes();
    for max_nodes in [800, 768, 832] {
        let limits = Limits {
            max_nodes,
            ..Limits::DEFAULT
        };
        let snapshot = |delivery| {
            let mut state = shared(limits);
            let result = match delivery {
                None => read_generic(bytes, &mut state),
                Some((readers, block)) => read_blocks(bytes, &mut state, readers, block),
            };
            (
                state.settle(result),
                state.store.export_len(),
                state.free_ids,
                state.next_expr.snapshot(),
            )
        };
        let expected = snapshot(None);
        assert!(matches!(&expected.0, Err(err) if err.message == "expression limit exceeded"));
        if max_nodes == 800 {
            assert_eq!(
                expected,
                (
                    Err(CheckError::parse(747, "expression limit exceeded")),
                    617,
                    54,
                    crate::json::Decimal::new(617).snapshot(),
                )
            );
        }
        for mode in [(1, 1 << 18), (3, 4093), (3, 1 << 18)] {
            assert_eq!(snapshot(Some(mode)), expected, "{max_nodes} {mode:?}");
        }
    }
}

#[test]
fn long_lists_are_refused_before_they_are_copied() {
    let mut head = format!("{META}\n{NAME}\n{{\"ie\":0,\"sort\":0}}\n");
    head += "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"y\"}}\n";
    let long = format!("[{}2]", "2,".repeat(5_000));
    let fields = |params: &str, all: &str, ctors: &str| {
        format!(
            r#""levelParams":{params},"name":1,"type":0,"isUnsafe":false,"numParams":0,"numIndices":0,"numNested":0,"all":{all},"ctors":{ctors},"isRec":false,"isReflexive":false"#
        )
    };
    let family = |ty: &str, recs: &str| {
        format!(r#"{{"inductive":{{"types":[{{{ty}}}],"ctors":[],"recs":[{recs}]}}}}"#)
    };
    let rules = format!("[{}0]", "0,".repeat(5_000));
    let recursor = format!(
        r#"{{"name":1,"levelParams":[],"type":0,"isUnsafe":false,"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"k":false,"rules":{rules}}}"#
    );
    let entry = |params: &str| {
        format!(r#"{{"thm":{{"all":[1],"levelParams":{params},"name":1,"type":0,"value":0}}}}"#)
    };
    let lines = [
        family(&fields(&long, "[1]", "[]"), ""),
        family(&fields("[]", &long, "[]"), ""),
        family(&fields("[]", "[1]", &long), ""),
        family(&fields("[]", "[1]", "[]"), &recursor),
        format!(r#"{{"inductive":{{"types":{rules},"ctors":[],"recs":[]}}}}"#),
        entry(&long),
        format!(" {}", entry(&long)),
    ];
    let outcome = |line: &str, limits: Limits| {
        let stream = format!("{head}{line}\n");
        let refused = read_stream(&mut stream.as_bytes(), &mut shared(limits)).err();
        refused.map(|error| (error.line, error.message))
    };
    for line in &lines {
        let mut limits = Limits::DEFAULT;
        limits.max_steps = 5_000;
        let steps = "kernel reduction step limit exceeded";
        assert_eq!(outcome(line, limits), Some((5, steps.into())), "{line:.90}");
    }
    for line in [&lines[0], &lines[1], &lines[2], &lines[3], &lines[6]] {
        let mut limits = Limits::DEFAULT;
        limits.max_nodes = 15_000;
        let size = "declaration limit exceeded";
        assert_eq!(outcome(line, limits), Some((5, size.into())), "{line:.90}");
    }
}

#[test]
fn line_limit_is_the_same_for_every_buffer_shape() {
    let mut head = format!("{META}\n{NAME}\n");
    for id in 1..=10 {
        head.extend([format!(r#"{{"il":{id},"succ":0}}"#), "\n".into()]);
    }
    let open = r#"{"const":{"name":1,"us":["#;
    let close = r#"]},"ie":0}"#;
    let fixed = open.len().saturating_add(close.len());
    let near = MAX_LINE_BYTES.saturating_sub(16);
    std::thread::scope(|s| {
        for length in [near, MAX_LINE_BYTES, MAX_LINE_BYTES + 1, MAX_LINE_BYTES + 2] {
            let head = &head;
            s.spawn(move || {
                let room = length.saturating_sub(fixed);
                let first = if room.is_multiple_of(2) { "10" } else { "0" };
                let rest = room.saturating_sub(first.len()).wrapping_shr(1);
                let line = format!("{open}{first}{}{close}", ",0".repeat(rest));
                assert_eq!(line.len(), length);
                let stream = format!("{head}{line}\n");
                let fresh = || tree(Limits::DEFAULT);
                let (mut whole, mut chunked, mut direct, mut parted) =
                    (fresh(), fresh(), fresh(), fresh());
                let contiguous = read_stream(&mut stream.as_bytes(), &mut whole);
                let mut buffered = BufReader::with_capacity(1 << 16, stream.as_bytes());
                assert_eq!(contiguous, read_stream(&mut buffered, &mut chunked));
                assert_eq!(
                    contiguous,
                    read_blocks(stream.as_bytes(), &mut parted, 2, 1 << 16)
                );
                assert_eq!(whole.store.export_len(), chunked.store.export_len());
                assert_eq!(whole.store.export_len(), parted.store.export_len());
                assert_eq!(read_stream(&mut head.as_bytes(), &mut direct), Ok(()));
                let framed = format!("{line}\n{:9}", "");
                let fits = length <= MAX_LINE_BYTES;
                assert_eq!(
                    direct.read_record(framed.as_bytes()).map(<[u8]>::len),
                    fits.then_some(9),
                    "{length}"
                );
                let expected = fits
                    .then_some(())
                    .ok_or_else(|| CheckError::parse(13, "line length limit exceeded"));
                assert_eq!(contiguous, expected, "{length}");
            });
        }
    });
}

fn run_snapshot(bytes: &[u8], split: Option<usize>, parse_only: bool) -> SharedReading {
    let mut state = shared(Limits::DEFAULT);
    state.parse_only = parse_only;
    let result = if let Some((first, second)) = split.and_then(|at| bytes.split_at_checked(at)) {
        read_blocks(first.chain(second), &mut state, 1, 0)
    } else {
        read_generic(bytes, &mut state)
    };
    (
        state.settle(result),
        state.counts(),
        state.free_ids,
        state.store.contents(),
    )
}

#[test]
fn every_run_split_matches_json_nodes_and_refusals() {
    let header = META.replace(
        r#""format":{"version":"3.1.0""#,
        r#""format":{"version":"\u0033.2.0""#,
    );
    let start = format!("{header}\n{NAME}\n{BVARS}");
    let run = [
        r#"{"app":{"arg":0,"fn":1},"ie":2}"#,
        r#"{"ie":3,"lam":{"binderInfo":"implicit","body":2,"name":1,"type":0}}"#,
        r#"{"forallE":{"binderInfo":"default","body":3,"name":0,"type":1},"ie":4}"#,
    ]
    .join("\n");
    let tail = format!("\n{:160}\n", "");
    let stream = format!("{start}{run}{tail}");
    let escaped = stream
        .replace("implicit", r"impl\u0069cit")
        .replace("arg", r"\u0061rg");
    let spaced = stream.replace(':', " :\t").replace('\n', "\r\n");
    for (input, valid) in [
        (stream.clone(), true),
        (escaped, true),
        (spaced, true),
        (stream.replace("\"ie\":3", "\"ie\":2"), false),
        (stream.replace("\"ie\":4", "\"ie\":5"), false),
        (stream.replace("\"arg\":0", "\"arg\":00"), false),
        (
            stream.replace("\"fn\":1", "\"fn\":18446744073709551616"),
            false,
        ),
        (stream.replace("\"body\":2", "\"body\":3"), false),
        (stream.replace("\"name\":1", "\"name\":2"), false),
        (stream.replace("implicit", "implicitX"), false),
        (stream.replace("forallE", "forallZ"), false),
        (stream.replace("\"ie\":2}", "\"ie\":2}x"), false),
        (stream.replace("\"fn\":1", r#""fn":1,"\u0066n":1"#), false),
    ] {
        for parse_only in [true, false] {
            let expected = run_snapshot(input.as_bytes(), None, parse_only);
            assert_eq!(expected.0.is_ok(), valid, "{input}");
            for at in 0..=input.len() {
                let got = run_snapshot(input.as_bytes(), Some(at), parse_only);
                assert_eq!(got, expected, "split {at} parse_only={parse_only} {input}");
            }
        }
    }
    for offset in 0..run.len() {
        let mut bytes = stream.as_bytes().to_vec();
        let at = start.len().saturating_add(offset);
        if let Some(byte) = bytes.get_mut(at) {
            *byte = 0xff;
        }
        let expected = run_snapshot(&bytes, None, true);
        assert!(expected.0.is_err());
        for split in [at, at.saturating_add(1), bytes.len()] {
            assert_eq!(
                run_snapshot(&bytes, Some(split), true),
                expected,
                "byte {at}"
            );
        }
    }
}

#[test]
fn long_runs_match_the_json_reader_across_id_carries_and_limits() {
    let mut stream = format!("{META}\n{BVARS}");
    for id in 2..1_030_usize {
        let prev = id.saturating_sub(1);
        let record = match id % 17 {
            0 => format!(
                r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{prev},"name":0,"type":1}}}}"#
            ),
            1 => format!(
                r#"{{"forallE":{{"binderInfo":"implicit","body":1,"name":0,"type":{prev}}},"ie":{id}}}"#
            ),
            _ => format!(r#"{{"app":{{"arg":0,"fn":{prev}}},"ie":{id}}}"#),
        };
        let _ = writeln!(stream, "{record}");
    }
    let spaced = stream.replace("\n{", "\n {");
    for max_nodes in [511, 512, 513, 999, 1_000, 1_029, 1_030] {
        let limits = Limits {
            max_nodes,
            ..Limits::DEFAULT
        };
        let reference = shared_reading(&spaced, limits, 1 << 18);
        assert_eq!(reference.0.is_ok(), max_nodes == 1_030, "{max_nodes}");
        for size in [4093, 1 << 18] {
            let fast = shared_reading(&stream, limits, size);
            assert_eq!(fast, reference, "max_nodes={max_nodes}, size={size}");
        }
    }
}

#[test]
fn mixed_runs_match_json_across_constants_and_far_binders() {
    let mut stream = format!("{META}\n{NAME}\n{{\"bvar\":32,\"ie\":0}}\n");
    for id in 1..138_usize {
        let prev = id.saturating_sub(1);
        let record = match id % 8 {
            0 => format!(r#"{{"const":{{"name":1,"us":[]}},"ie":{id}}}"#),
            1 => format!(r#"{{"ie":{id},"const":{{"name":1,"us":[]}}}}"#),
            2 => format!(r#"{{"app":{{"arg":0,"fn":{prev}}},"ie":{id}}}"#),
            3 => format!(
                r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{prev},"name":0,"type":1}}}}"#
            ),
            4 => format!(
                r#"{{"forallE":{{"binderInfo":"implicit","body":{prev},"name":1,"type":1}},"ie":{id}}}"#
            ),
            _ => format!(r#"{{"app":{{"arg":{prev},"fn":{prev}}},"ie":{id}}}"#),
        };
        let _ = writeln!(stream, "{record}");
    }
    for (input, valid) in [
        (stream.clone(), true),
        (stream.replace(r#""ie":24}"#, r#""ie":23}"#), false),
        (
            stream.replace(r#""ie":25,"const""#, r#""ie":025,"const""#),
            false,
        ),
        (
            stream.replace(r#""name":1,"us":[]"#, r#""name":2,"us":[]"#),
            false,
        ),
        (stream.replace(r#""us":[]"#, r#""us":[0]"#), true),
    ] {
        let bytes = input.as_bytes();
        let expected = run_snapshot(bytes, None, false);
        assert_eq!(expected.0.is_ok(), valid);
        for split in [0, 512, 1024, 4096, bytes.len()] {
            assert_eq!(run_snapshot(bytes, Some(split), false), expected, "{split}");
        }
    }
    for max_nodes in [24, 25, 26, 96, 97, 98, 99, 100, 101, 138, 139] {
        let limits = Limits {
            max_nodes,
            ..Limits::DEFAULT
        };
        let spaced = stream.replace("\n{", "\n {");
        assert_eq!(
            shared_reading(&stream, limits, 4096),
            shared_reading(&spaced, limits, 4096),
            "{max_nodes}"
        );
    }
}
