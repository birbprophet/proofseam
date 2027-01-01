use std::collections::BTreeSet;
use std::fmt::Write as _;

use super::super::scan::{Application, Binder, application};
use super::super::{Cursor, Decimal, JsonBuffers, JsonError, binder, parse_json};
use super::{Generator, model, par, rand_id};

#[test]
fn reader_agrees_with_the_reference_model() {
    let mut generator = Generator(61);
    let lines: Vec<_> = (0..200_000).map(|_| generator.line()).collect();
    let (mut refused, mut accepted) = (BTreeSet::new(), 0_usize);
    for (a, r) in par(&lines, |chunk| {
        let (mut buffers, mut r, mut a) = (JsonBuffers::default(), BTreeSet::new(), 0_usize);
        for line in chunk {
            let actual = parse_json(line, &mut buffers);
            assert_eq!(actual, model(line).map_err(JsonError::new), "{line:?}");
            match actual {
                Ok(v) => {
                    a += 1;
                    buffers.recycle(v);
                }
                Err(e) => {
                    r.insert(e.message);
                }
            }
        }
        (a, r)
    }) {
        accepted += a;
        refused.extend(r);
    }
    assert_eq!(refused.len(), 22, "{refused:?}");
    assert!(accepted > 40_000, "only {accepted} accepted lines");
}

#[test]
fn expected_ids_match_their_exact_text() {
    let mut rng = Generator(73);
    let ok = |t: &str, d: &Decimal| {
        let s = format!("{{\"app\":{{\"arg\":1,\"fn\":2}},\"ie\":{t}}}\n{:72}", "");
        application(s.as_bytes(), d).is_some()
    };
    for power in 0..17_u32 {
        let start = 10_usize.saturating_pow(power).saturating_sub(40);
        let mut expected = Decimal::new(start);
        for v in start..start.saturating_add(80) {
            let near = v.saturating_add(rng.below(3)).saturating_sub(1);
            let exact = v.to_string();
            for t in [
                exact.clone(),
                near.to_string(),
                format!("0{v}"),
                format!("{v}0"),
                format!("-{v}"),
            ] {
                assert_eq!(ok(&t, &expected), v < 10_000_000_000 && t == exact, "{t}");
            }
            expected.advance(v.saturating_add(1));
        }
    }
    let fits = |v: usize| u64::try_from(v).is_ok_and(|n| n < 10_000_000_000);
    let hi = |n: u64| usize::try_from(n).unwrap_or(usize::MAX);
    for v in [
        0,
        1,
        9,
        10,
        99,
        100,
        999_999_999,
        1_000_000_000,
        hi(9_999_999_999),
        hi(10_000_000_000),
        hi(u64::MAX),
        usize::MAX,
    ] {
        let (mut expected, next) = (Decimal::new(v), v.saturating_add(1));
        assert_eq!(ok(&v.to_string(), &expected), fits(v), "{v}");
        expected.advance(next);
        assert_eq!(ok(&next.to_string(), &expected), fits(next), "{v}->{next}");
    }
}

#[test]
fn an_index_reads_the_same_however_little_follows_it() {
    let (mut generator, mut read, mut cut, mut refused) =
        (Generator(67), 0_usize, 0_usize, 0_usize);
    for _ in 0..120_000_u32 {
        let digits: String = (0..generator.below(12))
            .map(|_| generator.pick("0|1|2|3|4|5|6|7|8|9"))
            .collect();
        let tail = "}\n .\"0123".get(..generator.below(10)).unwrap_or("");
        let line = format!("{digits}{}{tail}", generator.pick("|}|,|]|:|a|-|/|:"));
        let ended = line.bytes().take_while(u8::is_ascii_digit).count();
        let written = line.get(..ended).unwrap_or("");
        let expected = written
            .parse::<usize>()
            .ok()
            .filter(|_| written == "0" || !written.is_empty() && !written.starts_with('0'));
        let mut at = Cursor(line.as_bytes());
        let found = at.index_after(b"");
        if ended == line.len() {
            assert!(found.is_none() || at.0.is_empty(), "{line}");
            assert!(at.skip(b"}").is_none(), "{line}");
            cut += 1;
            continue;
        }
        assert_eq!(found, expected, "{line}");
        let rest = if found.is_some() {
            read += 1;
            line.as_bytes().get(ended..).unwrap_or_default()
        } else {
            refused += 1;
            line.as_bytes()
        };
        assert_eq!(at.0, rest);
    }
    assert!(read.min(cut).min(refused) > 1_000, "{read} {cut} {refused}");
}

fn plain_application(line: &str, value: usize, buf: &mut String) -> Option<Application> {
    let (record, _) = line.split_once('\n')?;
    let parsed = parse_json(record, &mut JsonBuffers::default()).ok()?;
    let inner = parsed.as_object()?.get("app")?.as_object()?;
    let (arg, function) = (inner.get("arg")?.as_u64()?, inner.get("fn")?.as_u64()?);
    buf.clear();
    let _ = write!(
        buf,
        r#"{{"app":{{"arg":{arg},"fn":{function}}},"ie":{value}}}"#
    );
    (record == buf.as_str()).then_some(Application {
        arg: u32::try_from(arg).ok()?,
        function: u32::try_from(function).ok()?,
        len: record.len().saturating_add(1),
    })
}

#[test]
fn fused_applications_agree_with_the_json_reader() {
    let (mut g, mut read, mut refused) = (Generator(79), 0_usize, 0_usize);
    let (mut buf, mut framed) = (String::with_capacity(96), String::with_capacity(192));
    for _ in 0..200_000_u32 {
        let (a, f, v) = (rand_id(&mut g, 11), rand_id(&mut g, 11), rand_id(&mut g, 9));
        let line = format!(r#"{{"app":{{"arg":{a},"fn":{f}}},"ie":{v}}}"#);
        let line = match g.below(4) {
            0 => g.mutate(line),
            1 => line.replace(":0", ":00"),
            _ => line,
        };
        framed.clear();
        let _ = write!(framed, "{line}\n{:72}", "");
        let expected = Decimal::new(v);
        let found = application(framed.as_bytes(), &expected);
        let plain = plain_application(&framed, v, &mut buf);
        let wide = plain.is_some_and(|p| p.arg.max(p.function) >= 1_000_000_000);
        assert!(
            found == plain || wide && found.is_none(),
            "{line}: {found:?}"
        );
        assert_eq!(application(line.as_bytes(), &expected), None, "{line}");
        *(if found.is_some() {
            &mut read
        } else {
            &mut refused
        }) += 1;
    }
    assert!(read > 40_000 && refused > 40_000, "{read} {refused}");
}

fn plain_binder(line: &str, value: usize) -> Option<Binder> {
    let (record, _) = line.split_once('\n')?;
    let parsed = parse_json(record, &mut JsonBuffers::default()).ok()?;
    let outer = parsed.as_object().filter(|o| o.len() == 2)?;
    let is_forall = outer.contains_key("forallE");
    let k = if is_forall { "forallE" } else { "lam" };
    let inner = outer.get(k)?.as_object().filter(|o| o.len() == 4)?;
    let (body, name, ty) = (
        inner.get("body")?.as_u64()?,
        inner.get("name")?.as_u64()?,
        inner.get("type")?.as_u64()?,
    );
    let info = inner
        .get("binderInfo")?
        .as_str()
        .filter(|i| ["default", "implicit", "instImplicit", "strictImplicit"].contains(i))?;
    let alpha = format!(r#"{{"binderInfo":"{info}","body":{body},"name":{name},"type":{ty}}}"#);
    let ordered = format!(r#"{{"name":{name},"type":{ty},"body":{body},"binderInfo":"{info}"}}"#);
    let ok = [alpha, ordered].iter().any(|f| {
        record == format!(r#"{{"ie":{value},"{k}":{f}}}"#)
            || is_forall && record == format!(r#"{{"{k}":{f},"ie":{value}}}"#)
    });
    ok.then_some(Binder {
        is_forall,
        body: u32::try_from(body).ok()?,
        name: u32::try_from(name).ok()?,
        ty: u32::try_from(ty).ok()?,
        len: record.len().saturating_add(1),
    })
}

#[test]
fn fused_binders_agree_with_the_json_reader() {
    let mut rng = Generator(83);
    let cases: Vec<_> = (0..240_000_u32)
        .map(|_| {
            let [body, name, ty, val] = [10, 8, 10, 9].map(|m| rand_id(&mut rng, m));
            let info = rng.pick("default|default|implicit|instImplicit|strictImplicit|inst");
            let shape = rng.below(8);
            let fields = if shape.is_multiple_of(2) {
                format!(r#"{{"binderInfo":"{info}","body":{body},"name":{name},"type":{ty}}}"#)
            } else {
                format!(r#"{{"name":{name},"type":{ty},"body":{body},"binderInfo":"{info}"}}"#)
            };
            let line = match shape {
                0 | 1 => format!(r#"{{"forallE":{fields},"ie":{val}}}"#),
                2 | 3 => format!(r#"{{"ie":{val},"forallE":{fields}}}"#),
                4 | 5 => format!(r#"{{"ie":{val},"lam":{fields}}}"#),
                6 => format!(
                    r#"{{"ie":{val},"lam":{{"body":{body},"type":{ty},"name":{name},"binderInfo":"{info}"}}}}"#
                ),
                _ => format!(r#"{{"lam":{fields},"ie":{val}}}"#),
            };
            let line = match rng.below(4) {
                0 => rng.mutate(line),
                1 => line.replace(":0", ":00"),
                _ => line,
            };
            (line, val, shape)
        })
        .collect();
    let (mut read, mut refused, mut hits) = (0_usize, 0_usize, [0_usize; 6]);
    for (r, f, h) in par(&cases, |chunk| {
        let (mut r, mut f, mut h, mut framed) =
            (0_usize, 0_usize, [0_usize; 6], String::with_capacity(384));
        for &(ref line, value, shape) in chunk {
            framed.clear();
            let _ = write!(framed, "{line}\n{:160}", "");
            let found = binder(framed.as_bytes(), &Decimal::new(value), value);
            let plain = plain_binder(&framed, value);
            let wide = plain.is_some_and(|p| p.body.max(p.ty).max(p.name) >= 1_000_000_000);
            assert!(
                found == plain || wide && found.is_none(),
                "{line}: {found:?}"
            );
            if found.is_some() {
                r = r.saturating_add(1);
                if let Some(s) = h.get_mut(shape) {
                    *s = s.saturating_add(1);
                }
            } else {
                f = f.saturating_add(1);
            }
        }
        (r, f, h)
    }) {
        (read, refused) = (read.saturating_add(r), refused.saturating_add(f));
        for (dst, src) in hits.iter_mut().zip(h) {
            *dst = dst.saturating_add(src);
        }
    }
    assert!(hits.iter().all(|&count| count > 5_000), "{hits:?}");
    assert!(read > 40_000 && refused > 40_000, "{read} {refused}");
}

#[test]
fn pooled_nested_objects_and_arrays_never_leak_across_errors_or_reuse() {
    let mut rng = Generator(101);
    let lines: Vec<String> = (0..8_000_usize)
        .map(|round| match round % 6 {
            0 => rng.value(6),
            1 => {
                let v = rng.value(5);
                format!(
                    "{}\"bad",
                    v.get(..v.floor_char_boundary(v.len() >> 1)).unwrap_or("")
                )
            }
            2 => format!(
                r#"{{"a":1,"b":{v},"c":[{v},{{"k":1,"k":2}}],"d":2}}"#,
                v = rng.value(4)
            ),
            3 => format!(
                r#"{{"a":1,"b":2,"c":3,"d":4,"e":5,"f":6,"g":7,"h":8,"i":{},"a":9}}"#,
                rng.value(4)
            ),
            4 => format!("{} trailing", rng.value(5)),
            _ => {
                let d = 62_usize.saturating_add(rng.below(5));
                let (o, c) = if round % 12 == 5 {
                    ("{\"k\":", "}")
                } else {
                    ("[", "]")
                };
                format!("{}0{}", o.repeat(d), c.repeat(d))
            }
        })
        .collect();
    let (mut buffers, mut accepted, mut rejected) = (JsonBuffers::default(), 0_usize, 0_usize);
    for (round, line) in lines.iter().enumerate() {
        let actual = parse_json(line, &mut buffers);
        assert_eq!(
            actual,
            model(line).map_err(JsonError::new),
            "{round}: {line}"
        );
        if let Ok(value) = actual {
            accepted = accepted.saturating_add(1);
            buffers.recycle(value);
        } else {
            rejected = rejected.saturating_add(1);
        }
        assert!(buffers.objects.iter().all(|o| o.0.is_empty()));
        assert!(buffers.arrays.iter().all(Vec::is_empty));
        assert_eq!((buffers.outer.len(), buffers.inner.len()), (0, 0));
    }
    assert!(
        accepted > 1_000 && rejected > 4_000,
        "{accepted} {rejected}"
    );
}
