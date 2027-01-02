use std::collections::BTreeMap;

use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nat::Nat;
use proofseam_kcheck_core::nbe::Switches;

use super::super::store::Shared;
use super::super::tests::META;
use super::super::vectors::{BYTES, FORGED, SCALING};
use super::super::{CheckError, Pool};
use super::{
    ALL, KEPT_ARENAS, LIMITS, Random, Result, SWITCHES, Verdict, as_u64, compare, current, decimal,
    masked, sweep, verdict,
};

fn computed_then_read(random: &mut Random) -> (String, String) {
    let base = random.below(9).saturating_add(2);
    let power = random.below(20).saturating_add(41);
    let value = (0..power).fold(Nat::ONE, |n, _| n.mul(&Nat::from_u64(as_u64(base))));
    let before = value.pred().unwrap_or(Nat::ZERO);
    let stream = |literal: &Nat| {
        let mut text = String::from(SCALING);
        let nat = |id: usize, n: &str| format!("{{\"ie\":{id},\"natVal\":\"{n}\"}}\n");
        let app = |id: usize, f: usize, x: usize| {
            format!("{{\"ie\":{id},\"app\":{{\"fn\":{f},\"arg\":{x}}}}}\n")
        };
        let bind = |id: usize, kind: &str, ty: usize, body: usize| {
            format!(
                "{{\"ie\":{id},\"{kind}\":{{\"name\":0,\"type\":{ty},\"body\":{body},\"binderInfo\":\"default\"}}}}\n"
            )
        };
        let theorem = |name: usize, ty: usize, value: usize| {
            format!(
                "{{\"in\":{name},\"str\":{{\"pre\":0,\"str\":\"n{name}\"}}}}\n{{\"thm\":{{\"name\":{name},\"levelParams\":[],\"type\":{ty},\"value\":{value},\"all\":[{name}]}}}}\n"
            )
        };
        text += &nat(129, &base.to_string());
        text += &nat(130, &power.to_string());
        text += &app(131, 109, 129);
        text += &app(132, 131, 130);
        text += "{\"in\":14,\"str\":{\"pre\":0,\"str\":\"v\"}}\n{\"def\":{\"name\":14,\"levelParams\":[],\"type\":0,\"value\":132,\"hints\":{\"regular\":9},\"safety\":\"safe\",\"all\":[14]}}\n";
        text += "{\"ie\":133,\"const\":{\"name\":14,\"us\":[]}}\n";
        text += &app(134, 3, 133);
        text += &nat(135, &decimal(&before));
        text += &app(136, 9, 135);
        text += &app(137, 10, 136);
        text += &bind(138, "forallE", 134, 137);
        text += &bind(139, "forallE", 86, 138);
        text += &bind(140, "lam", 134, 3);
        text += &bind(141, "lam", 86, 140);
        text += &theorem(15, 139, 141);
        text += &nat(142, &decimal(literal));
        text += &app(143, 10, 142);
        text += &bind(144, "forallE", 134, 143);
        text += &bind(145, "forallE", 86, 144);
        text += &theorem(16, 145, 141);
        text
    };
    (stream(&value), stream(&value.succ()))
}

#[test]
fn literals_read_after_the_same_value_was_computed_still_agree() -> Result<()> {
    let masks = [0, ALL & !KEPT_ARENAS];
    sweep(40, |seed| {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let (right, wrong) = computed_then_read(&mut random);
        let accepted = compare(&format!("value {seed}"), &right, &masks)?;
        let refused = compare(&format!("successor {seed}"), &wrong, &masks)?;
        if (accepted, refused) != (Some(true), Some(false)) {
            return Err(format!("value {seed}: {accepted:?} {refused:?}\n{right}"));
        }
        Ok(accepted)
    })?;
    Ok(())
}

#[test]
fn byte_literals_need_uniformly_typed_list_constructors() -> Result<()> {
    let masks = [0, ALL & !KEPT_ARENAS];
    let found = sweep(4, |id| {
        let stream = usize::try_from(id).ok().and_then(|id| BYTES.get(id));
        let verdict = compare(&format!("bytes {id}"), stream.ok_or("missing")?, &masks)?;
        if verdict != Some(id == 0) {
            return Err(format!("bytes {id}: {verdict:?}"));
        }
        Ok(verdict)
    })?;
    assert_eq!(found, (1, 3));
    Ok(())
}

#[test]
fn forged_fixtures_are_refused_with_each_cache_disabled() -> Result<()> {
    let masks: Vec<u32> = std::iter::once(0)
        .chain((0..SWITCHES).map(|bit| ALL & !(1 << bit)))
        .collect();
    let count = u64::try_from(FORGED.len()).unwrap_or(0);
    let found = sweep(count, |id| {
        let stream = usize::try_from(id).ok().and_then(|id| FORGED.get(id));
        compare(&format!("forged {id}"), stream.ok_or("missing")?, &masks)
    })?;
    assert_eq!(found, (0, u32::try_from(count).unwrap_or(0)));
    Ok(())
}

#[test]
fn refusals_read_the_same_in_both_cores() -> Result<()> {
    let head = [
        META,
        r#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"P"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"d"}}"#,
        r#"{"il":1,"param":1}"#,
        r#"{"il":2,"succ":0}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"sort":2}"#,
        r#"{"ie":2,"sort":1}"#,
    ]
    .join("\n");
    let mut seen = BTreeMap::new();
    for given in 0..3_usize {
        for wanted in 0..3_usize {
            for (kind, label) in [("[]", 3), ("[1]", 3), ("[1,1]", 3), ("[]", 2)] {
                let params = ["[]", "[1]", "[1,2]"].get(wanted).ok_or("params")?;
                let us = ["[]", "[0]", "[0,0]"].get(given).ok_or("levels")?;
                let stream = format!(
                    "{head}\n{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":{params},\"name\":2,\"type\":1}}}}\n{{\"const\":{{\"name\":2,\"us\":{us}}},\"ie\":3}}\n{{\"def\":{{\"all\":[{label}],\"hints\":\"abbrev\",\"levelParams\":{kind},\"name\":{label},\"safety\":\"safe\",\"type\":1,\"value\":3}}}}\n"
                );
                let (first, second) = (current(&stream), masked(&stream, ALL));
                let (Verdict::Reject(first), Verdict::Reject(second)) = (&first, &second) else {
                    assert_eq!(first, second, "{stream}");
                    continue;
                };
                let words = |error: &CheckError| {
                    let text = error.message.split('#').next().unwrap_or_default();
                    (error.line, String::from(text))
                };
                assert_eq!(words(first), words(second), "{stream}");
                let known = seen.entry(words(second).1).or_insert(0_u32);
                *known = known.saturating_add(1);
            }
        }
    }
    for reason in [
        "duplicate declaration: P",
        "duplicate universe parameter u in declaration d",
        "universe level argument count mismatch for P: expected 1, got 2",
    ] {
        assert!(seen.contains_key(reason), "{reason}: {seen:?}");
    }
    Ok(())
}

#[test]
fn the_export_limit_and_the_session_limit_are_separate() {
    let run = |max_export: u32, max_nodes: u32| {
        let limits = Limits {
            max_nodes,
            ..LIMITS
        };
        let store = Shared::new(limits, max_export, Switches::ALL, Pool::ALONE);
        verdict(SCALING.as_bytes(), store, limits, max_export, Pool::ALONE)
    };
    assert!(matches!(run(5_000, LIMITS.max_nodes), Verdict::Accept(_)));
    assert_eq!(run(100, LIMITS.max_nodes), Verdict::Limit);
    assert_eq!(run(5_000, 5), Verdict::Limit);
    assert!(matches!(run(5_000, 5_000), Verdict::Accept(_)));
}
