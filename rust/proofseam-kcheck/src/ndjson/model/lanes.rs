use proofseam_kcheck_core::limits::Limits;

use super::super::store::Store;
use super::super::tests::META;
use super::super::vectors::STREAMS;
use super::super::{CheckError, handle_bytes};
use super::{NAME, read_stream, reading, shared, shared_reading, tree};
use crate::json::JsonBuffers;
use crate::json::model::Generator;

const LANES: &str = "app|binder|const|forallE|letE|name|proj";
const EXTENDED_LANES: &str = "app_noncanon|lam_struct|const_id|forall_struct|forall_id_alpha|forall_id_struct|bvar_id|sort_id|let_struct|proj_struct|num_pre";

pub(super) fn mixed_line(
    generator: &mut Generator,
    [names, levels, exprs]: [usize; 3],
) -> (usize, String) {
    let mut near = |count: usize| {
        let stray = usize::from(generator.below(150) == 0);
        generator
            .below(count.max(1))
            .saturating_add(stray.saturating_mul(count))
    };
    let [a, b, c] = [near(exprs), near(exprs), near(exprs)];
    let [name, universe, second] = [near(names), near(levels), near(levels)];
    let id = near(1).saturating_add(exprs);
    let label = if near(60) == 0 { name } else { names };
    let info = generator.pick("default|implicit|strictImplicit|instImplicit");
    let part = generator.pick("a|0|17|x.y|αβ|a b|long component text|n\\u0061|");
    let flag = generator.pick("true|false");
    let universes = generator
        .pick("|U|U,V|U,V,U")
        .replace('U', &universe.to_string());
    let universes = universes.replace('V', &second.to_string());
    let binder = format!(r#"{{"binderInfo":"{info}","body":{a},"name":{name},"type":{b}}}"#);
    match generator.below(9) {
        0 => (0, format!(r#"{{"app":{{"arg":{a},"fn":{b}}},"ie":{id}}}"#)),
        1 => (1, format!(r#"{{"ie":{id},"lam":{binder}}}"#)),
        2 => (
            2,
            format!(r#"{{"const":{{"name":{name},"us":[{universes}]}},"ie":{id}}}"#),
        ),
        3 => (3, format!(r#"{{"forallE":{binder},"ie":{id}}}"#)),
        4 => {
            let head = format!(r#"{{"ie":{id},"letE":{{"body":{a},"name":{name},"nondep":{flag}"#);
            (4, format!(r#"{head},"type":{b},"value":{c}}}}}"#))
        }
        5 => (
            5,
            format!(r#"{{"in":{label},"str":{{"pre":{name},"str":"{part}"}}}}"#),
        ),
        6 => (
            5,
            format!(r#"{{"in":{label},"num":{{"i":{a},"pre":{name}}}}}"#),
        ),
        7 => (
            6,
            format!(r#"{{"ie":{id},"proj":{{"idx":{c},"struct":{a},"typeName":{name}}}}}"#),
        ),
        _ => (7, format!(r#"{{"il":{levels},"succ":{universe}}}"#)),
    }
}

#[test]
fn direct_lanes_agree_with_the_json_reader() {
    let mut generator = Generator(71);
    let lanes = LANES.split('|').count();
    let mut direct = vec![0_usize; lanes];
    let (mut accepted, mut refused) = (0_usize, 0_usize);
    for _ in 0..20_000_u32 {
        let version = generator.pick("3.1.0|3.2.0");
        let start = r#"{"ie":0,"sort":0}"#;
        let meta = META.replace("3.1.0", version);
        let mut stream = format!("{meta}\n{start}\n");
        let mut probe = tree(Limits::DEFAULT);
        for line in [&meta, start] {
            let opened = handle_bytes(&mut probe, 0, line.as_bytes(), &mut JsonBuffers::default());
            assert_eq!(opened, Ok(()));
        }
        for at in 3..generator.below(30).saturating_add(3) {
            let next = [
                probe.name_ids.len(),
                probe.level_ids.len(),
                probe.store.export_len(),
            ];
            let (kind, line) = mixed_line(&mut generator, next);
            let line = if generator.below(60) == 0 {
                generator.mutate(line)
            } else {
                line
            };
            stream.extend([&line, "\n"]);
            let framed = format!("{line}\n        ");
            if probe.read_record(framed.as_bytes()).is_some() {
                if let Some(count) = direct.get_mut(kind) {
                    *count = count.saturating_add(1);
                }
            } else if handle_bytes(&mut probe, at, line.as_bytes(), &mut JsonBuffers::default())
                .is_err()
            {
                break;
            }
        }
        let mut limits = Limits::DEFAULT;
        if generator.below(4) == 0 {
            limits.max_nodes = u32::try_from(generator.below(40)).unwrap_or(0).max(1);
        }
        let spaced = stream.replace('\n', "\n ");
        let (fast, slow) = (reading(&stream, limits), reading(&spaced, limits));
        assert_eq!(fast, slow, "{stream}");
        let size = generator.below(600).saturating_add(1);
        let plain = shared_reading(&spaced, limits, 1 << 18);
        for size in [size, 1 << 18] {
            assert_eq!(shared_reading(&stream, limits, size), plain, "{stream}");
        }
        assert_eq!((&plain.0, plain.1, plain.2), (&slow.0, slow.1, slow.2));
        let count = if fast.0.is_ok() {
            &mut accepted
        } else {
            &mut refused
        };
        *count = count.saturating_add(1);
    }
    assert!(
        direct.iter().all(|&count| count > 1_000),
        "{LANES}: {direct:?}"
    );
    assert!(accepted > 1_000 && refused > 1_000, "{accepted} {refused}");
}

fn verdict(stream: &str) -> (Result<(), CheckError>, usize, usize) {
    let mut state = shared(Limits::DEFAULT);
    let outcome = read_stream(&mut stream.as_bytes(), &mut state);
    let admitted = super::super::total(state.store.counts());
    (outcome, admitted, state.payload.get())
}

fn renumber(generator: &mut Generator, line: &str) -> String {
    let marks: Vec<_> = line.match_indices(|c: char| c.is_ascii_digit()).collect();
    let Some(&(at, digit)) = marks.get(generator.below(marks.len().max(1))) else {
        return line.into();
    };
    let mut line = String::from(line);
    line.replace_range(
        at..at.saturating_add(digit.len()),
        generator.pick("0|1|2|9|12"),
    );
    line
}

#[test]
fn direct_entries_agree_with_the_json_reader() {
    let mut generator = Generator(97);
    let (mut accepted, mut refused) = (0_usize, 0_usize);
    for round in 0..1_600_usize {
        let source = STREAMS.get(round % STREAMS.len()).copied().unwrap_or("");
        let mut lines: Vec<_> = source.lines().map(String::from).collect();
        let entries: Vec<_> = (0..lines.len())
            .filter(|&at| {
                let line = lines.get(at).map_or("", String::as_str);
                line.starts_with("{\"def\"") || line.starts_with("{\"thm\"")
            })
            .collect();
        if let Some(&first) = entries.first().filter(|_| round < STREAMS.len()) {
            let (before, after) = lines.split_at(first);
            let mut state = shared(Limits::DEFAULT);
            let head = before.join("\n") + "\n";
            assert_eq!(read_stream(&mut head.as_bytes(), &mut state), Ok(()));
            let rest = after.join("\n") + "\n        ";
            let read = state
                .read_entry(rest.as_bytes(), 0)
                .map(|read| read.map(<[u8]>::len));
            let line = after.first().map_or(0, String::len);
            assert_eq!(
                read,
                Some(Ok(rest.len().saturating_sub(line).saturating_sub(1)))
            );
        }
        let chosen = entries.get(generator.below(entries.len())).copied();
        if let Some(line) = chosen.and_then(|at| lines.get_mut(at)) {
            *line = match generator.below(5) {
                0 => line.clone(),
                1 => generator.mutate(line.clone()),
                _ => renumber(&mut generator, line),
            };
        }
        let stream = lines.join("\n") + "\n";
        let spaced = stream.replace("\n{\"def\"", "\n {\"def\"");
        let spaced = spaced.replace("\n{\"thm\"", "\n {\"thm\"");
        let (fast, slow) = (verdict(&stream), verdict(&spaced));
        assert_eq!((&fast.0, fast.1), (&slow.0, slow.1));
        if fast.0.is_ok() {
            assert_eq!(fast.2, slow.2);
            accepted = accepted.saturating_add(1);
        } else {
            refused = refused.saturating_add(1);
        }
    }
    assert!(accepted > 200 && refused > 200, "{accepted} {refused}");
}

pub(super) fn extended_line(
    generator: &mut Generator,
    [names, levels, exprs]: [usize; 3],
) -> (usize, String) {
    let mut near = |count: usize| {
        let stray = usize::from(generator.below(150) == 0);
        generator
            .below(count.max(1))
            .saturating_add(stray.saturating_mul(count))
    };
    let [a, b, c] = [near(exprs), near(exprs), near(exprs)];
    let [name, universe, second] = [near(names), near(levels), near(levels)];
    let id = near(1).saturating_add(exprs);
    let label = if near(60) == 0 { name } else { names };
    let info = generator.pick("default|implicit|strictImplicit|instImplicit");
    let flag = generator.pick("true|false");
    let universes = generator
        .pick("|U|U,V|U,V,U")
        .replace('U', &universe.to_string())
        .replace('V', &second.to_string());
    let alpha_binder = format!(r#"{{"binderInfo":"{info}","body":{a},"name":{name},"type":{b}}}"#);
    let struct_binder = format!(r#"{{"name":{name},"type":{b},"body":{a},"binderInfo":"{info}"}}"#);
    match generator.below(12) {
        0 => match generator.below(3) {
            0 => (0, format!(r#"{{"app":{{"fn":{b},"arg":{a}}},"ie":{id}}}"#)),
            1 => (0, format!(r#"{{"ie":{id},"app":{{"fn":{b},"arg":{a}}}}}"#)),
            _ => (0, format!(r#"{{"ie":{id},"app":{{"arg":{a},"fn":{b}}}}}"#)),
        },
        1 => (1, format!(r#"{{"ie":{id},"lam":{struct_binder}}}"#)),
        2 => (
            2,
            format!(r#"{{"ie":{id},"const":{{"name":{name},"us":[{universes}]}}}}"#),
        ),
        3 => (3, format!(r#"{{"forallE":{struct_binder},"ie":{id}}}"#)),
        4 => (4, format!(r#"{{"ie":{id},"forallE":{alpha_binder}}}"#)),
        5 => (5, format!(r#"{{"ie":{id},"forallE":{struct_binder}}}"#)),
        6 => (6, format!(r#"{{"ie":{id},"bvar":{a}}}"#)),
        7 => (7, format!(r#"{{"ie":{id},"sort":{universe}}}"#)),
        8 => (
            8,
            format!(
                r#"{{"ie":{id},"letE":{{"name":{name},"type":{b},"value":{c},"body":{a},"nondep":{flag}}}}}"#
            ),
        ),
        9 => (
            9,
            format!(r#"{{"ie":{id},"proj":{{"typeName":{name},"idx":{c},"struct":{a}}}}}"#),
        ),
        10 => (
            10,
            format!(r#"{{"in":{label},"num":{{"pre":{name},"i":{a}}}}}"#),
        ),
        _ => (11, format!(r#"{{"il":{levels},"succ":{universe}}}"#)),
    }
}

#[test]
fn extended_direct_lanes_agree_with_the_json_reader() {
    let mut generator = Generator(113);
    let lanes = EXTENDED_LANES.split('|').count();
    let mut direct = vec![0_usize; lanes];
    let (mut accepted, mut refused) = (0_usize, 0_usize);
    for _ in 0..20_000_u32 {
        let version = generator.pick("3.1.0|3.2.0");
        let start = r#"{"ie":0,"sort":0}"#;
        let meta = META.replace("3.1.0", version);
        let mut stream = format!("{meta}\n{NAME}\n{start}\n");
        let mut probe = tree(Limits::DEFAULT);
        for line in [&meta, NAME, start] {
            let opened = handle_bytes(&mut probe, 0, line.as_bytes(), &mut JsonBuffers::default());
            assert_eq!(opened, Ok(()));
        }
        for at in 4..generator.below(30).saturating_add(4) {
            let next = [
                probe.name_ids.len(),
                probe.level_ids.len(),
                probe.store.export_len(),
            ];
            let (kind, line) = extended_line(&mut generator, next);
            let line = if generator.below(60) == 0 {
                generator.mutate(line)
            } else {
                line
            };
            stream.extend([&line, "\n"]);
            let framed = format!("{line}\n        ");
            if probe.read_record(framed.as_bytes()).is_some() {
                if let Some(count) = direct.get_mut(kind) {
                    *count = count.saturating_add(1);
                }
            } else if handle_bytes(&mut probe, at, line.as_bytes(), &mut JsonBuffers::default())
                .is_err()
            {
                break;
            }
        }
        let mut limits = Limits::DEFAULT;
        if generator.below(4) == 0 {
            limits.max_nodes = u32::try_from(generator.below(40)).unwrap_or(0).max(1);
        }
        let spaced = stream.replace('\n', "\n ");
        let (fast, slow) = (reading(&stream, limits), reading(&spaced, limits));
        assert_eq!(fast, slow, "{stream}");
        let size = generator.below(600).saturating_add(1);
        let plain = shared_reading(&spaced, limits, 1 << 18);
        for size in [size, 1 << 18] {
            assert_eq!(shared_reading(&stream, limits, size), plain, "{stream}");
        }
        if fast.0.is_ok() {
            accepted = accepted.saturating_add(1);
        } else {
            refused = refused.saturating_add(1);
        }
    }
    assert!(
        direct.iter().all(|&count| count > 1_000),
        "{EXTENDED_LANES}: {direct:?}"
    );
    assert!(accepted > 1_000 && refused > 1_000, "{accepted} {refused}");
}
