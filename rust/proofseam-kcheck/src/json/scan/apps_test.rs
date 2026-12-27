use super::{Decimal, decode_apps_with};

struct Rng(u64);

impl Rng {
    const fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, limit: usize) -> usize {
        let raw = u64::try_from(limit.max(1)).unwrap_or(1);
        usize::try_from(self.next().checked_rem(raw).unwrap_or(0)).unwrap_or(0)
    }

    fn mutate(&mut self, text: String) -> String {
        const ALPHABET: &[u8] = b"0123456789\":{}, \t\r\n\\u0061x-\x00\x1f";
        let mut bytes = text.into_bytes();
        let edits = 1_usize.saturating_add(self.below(3));
        for _ in 0..edits {
            match self.below(3) {
                0 if !bytes.is_empty() => {
                    let at = self.below(bytes.len());
                    bytes.remove(at);
                }
                1 if !bytes.is_empty() => {
                    let at = self.below(bytes.len());
                    let ch = ALPHABET
                        .get(self.below(ALPHABET.len()))
                        .copied()
                        .unwrap_or(b'x');
                    if let Some(slot) = bytes.get_mut(at) {
                        *slot = ch;
                    }
                }
                _ => {
                    let at = self.below(bytes.len().saturating_add(1));
                    let ch = ALPHABET
                        .get(self.below(ALPHABET.len()))
                        .copied()
                        .unwrap_or(b' ');
                    bytes.insert(at, ch);
                }
            }
        }
        String::from_utf8_lossy(&bytes).into_owned()
    }
}

fn parse_canonical_uint(input: &str) -> Option<(u32, &str)> {
    let bytes = input.as_bytes();
    let count = bytes.iter().take_while(|b| b.is_ascii_digit()).count();
    let (digits, rest) = input.split_at_checked(count)?;
    let (&first, _) = digits.as_bytes().split_first()?;
    if first == b'0' && count != 1 {
        return None;
    }
    let val = digits.parse::<u32>().ok()?;
    (count <= 9).then_some((val, rest))
}

fn reference_app(line: &str, id: usize) -> Option<[u32; 2]> {
    let rest = line.strip_prefix("{\"app\":{\"arg\":")?;
    let (arg, rest) = parse_canonical_uint(rest)?;
    let rest = rest.strip_prefix(",\"fn\":")?;
    let (func, rest) = parse_canonical_uint(rest)?;
    let rest = rest.strip_prefix("},\"ie\":")?;
    let (ie, rest) = parse_canonical_uint(rest)?;
    if rest != "}" || usize::try_from(ie).ok()? != id {
        return None;
    }
    let lim = u32::try_from(id).map_or(1_u32 << 31, |n| n.min(1_u32 << 31));
    (arg.max(func) < lim).then_some([func, arg])
}

#[test]
fn decimal_carry_fast_matches_decimal_new_across_boundaries() {
    let ranges: [(usize, usize); 6] = [
        (0, 2_500),
        (9_985, 10_020),
        (99_985, 100_020),
        (999_985, 1_001_020),
        (9_999_985, 10_001_020),
        (99_999_985, 100_001_020),
    ];
    let mut checked = 0_usize;
    for (start, end) in ranges {
        let mut stepped = Decimal::new(start);
        for value in start..=end {
            let fresh = Decimal::new(value);
            assert_eq!(stepped.snapshot(), fresh.snapshot(), "state at {value}");
            let probe = format!("}},\"ie\":{value}}}\n{:64}", "");
            let Some(window) = probe.as_bytes().first_chunk::<72>() else {
                continue;
            };
            assert_eq!(
                stepped.ends(window, 0),
                fresh.ends(window, 0),
                "ends {value}"
            );
            let ie_probe = format!("{{\"ie\":{value},");
            assert_eq!(
                stepped.matches_ie_prefix(ie_probe.as_bytes()),
                fresh.matches_ie_prefix(ie_probe.as_bytes()),
                "prefix {value}"
            );
            checked = checked.saturating_add(1);
            stepped.advance(value.saturating_add(1));
        }
    }
    assert!(checked > 5_000, "{checked}");
}

#[test]
fn decode_apps_with_agrees_with_reference_and_fails_closed() {
    let mut rng = Rng(2026);
    let bases: [usize; 6] = [1, 8, 98, 998, 9_999_998, 99_999_998];
    let (mut total_apps, mut total_stopped) = (0_usize, 0_usize);
    for &base in &bases {
        for round in 0..40_usize {
            let run_len = 4_usize.saturating_add(rng.below(18));
            let (mut stream, mut expected_pairs, mut id, mut stopped) =
                (String::new(), Vec::new(), base, false);
            for step in 0..run_len {
                let kind = if step == 0 && round % 3 == 0 {
                    0
                } else {
                    rng.below(12)
                };
                let max_ref = id.max(1);
                let arg = match kind {
                    0..=7 => rng.below(max_ref),
                    8 => id,
                    _ => rng.below(max_ref.saturating_mul(2).max(16)),
                };
                let func = match kind {
                    0..=7 => rng.below(max_ref),
                    9 => id.saturating_add(1),
                    _ => rng.below(max_ref.saturating_mul(2).max(16)),
                };
                let last = step == run_len.saturating_sub(1);
                let line = match (round % 5, last) {
                    (1, true) => format!(r#"{{"app":{{"arg":0{arg},"fn":{func}}},"ie":{id}}}"#),
                    (2, true) => format!(r#"{{"app":{{"arg":{arg},"fn":{func}}},"ie":{id}}} "#),
                    (3, true) => format!(
                        r#"{{"app":{{"arg":{arg},"fn":{func}}},"ie":{}}}"#,
                        id.saturating_add(1)
                    ),
                    (4, true) => format!(r#"{{"app":{{"arg":{arg},"fn":{func}}},"ie":{id}"#),
                    _ => format!(r#"{{"app":{{"arg":{arg},"fn":{func}}},"ie":{id}}}"#),
                };
                let ref_ok = reference_app(&line, id);
                stream.push_str(&line);
                if !(round % 5 == 4 && last) {
                    stream.push('\n');
                }
                if !stopped {
                    if let Some(pair) = ref_ok {
                        expected_pairs.push(pair);
                    } else {
                        stopped = true;
                        total_stopped = total_stopped.saturating_add(1);
                    }
                }
                id = id.saturating_add(1);
            }
            let padded = format!("{stream}{:72}", "");
            let mut dec = Decimal::new(base);
            let (mut cur_id, mut got) = (base, Vec::new());
            let mut limit = u32::try_from(base).map_or(1_u32 << 31, |n| n.min(1_u32 << 31));
            let cap = if round % 7 == 0 { 3 } else { usize::MAX };
            let (used, count) = decode_apps_with(
                padded.as_bytes(),
                &mut dec,
                &mut cur_id,
                &mut limit,
                cap,
                |pair| got.push(pair),
            );
            let capped = expected_pairs.len().min(cap);
            assert_eq!(
                got.as_slice(),
                expected_pairs.get(..capped).unwrap_or_default(),
                "{base}/{round}: {stream}"
            );
            assert_eq!(
                (count, cur_id),
                (capped, base.saturating_add(count)),
                "{base}/{round}"
            );
            assert_eq!(dec.snapshot(), Decimal::new(cur_id).snapshot(), "{cur_id}");
            let bytes: usize = stream
                .lines()
                .take(count)
                .map(|l| l.len().saturating_add(1))
                .sum();
            assert_eq!(used, bytes, "bytes {base}/{round}");
            total_apps = total_apps.saturating_add(count);
        }
    }
    assert!(total_apps > 500 && total_stopped > 50);
}

#[test]
fn decode_apps_with_rejects_short_windows_and_mutations() {
    let mut rng = Rng(2027);
    let short = "{\"app\":{\"arg\":0,\"fn\":0},\"ie\":1}\n";
    let mut dec = Decimal::new(1);
    let (mut id, mut limit, mut got) = (1_usize, 1_u32, Vec::new());
    let (used, count) = decode_apps_with(short.as_bytes(), &mut dec, &mut id, &mut limit, 8, |p| {
        got.push(p);
    });
    assert_eq!((used, count, got.len()), (0, 0, 0));
    let mut stopped = 0_usize;
    for round in 0..2_000_usize {
        let base = 1_usize.saturating_add(rng.below(120_000_000));
        let arg = rng.below(base.max(1));
        let func = rng.below(base.max(1));
        let mutated = rng.mutate(format!(
            r#"{{"app":{{"arg":{arg},"fn":{func}}},"ie":{base}}}"#
        ));
        let line = format!("{mutated}\n{:72}", "");
        let mut dec = Decimal::new(base);
        let (mut id, mut limit, mut got) = (
            base,
            u32::try_from(base).map_or(1_u32 << 31, |n| n.min(1_u32 << 31)),
            Vec::new(),
        );
        let (_, count) = decode_apps_with(line.as_bytes(), &mut dec, &mut id, &mut limit, 1, |p| {
            got.push(p);
        });
        if let Some(pair) = reference_app(&mutated, base) {
            assert_eq!(got.as_slice(), &[pair], "fuzz {round}: {mutated}");
            assert_eq!(count, 1);
        } else {
            assert_eq!(count, 0, "fuzz accept {round}: {mutated} -> {got:?}");
            stopped = stopped.saturating_add(1);
        }
    }
    assert!(stopped > 1_000);
}
