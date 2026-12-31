use super::builder::{CoreIds, NdjsonBuilder, accept};
use super::builder_types::emit_eq_and_false;
use super::{
    ANNOTATIONS, CHOICES_320, FAMILIES, FLAGS_320, FORGED, FORGED_CHOICES_320,
    FORGED_ERASED_NESTED_320, FORGED_IMPREDICATIVE_320, FORGED_NESTED_320, FORGED_NESTED_ELIM_320,
    FORGED_NESTED_IMPREDICATIVE_320, IMPREDICATIVE_320, NESTED_320, NESTED_ELIM_320,
    PARAMETER_ONLY_320, PROP_ETA_320, reject, reject_standard, run_cli, run_standard,
};

pub(crate) fn accepts_inner_binder_annotations_and_canonical_axioms() -> Result<(), String> {
    let out = run_standard(&[], ANNOTATIONS)?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let summary = String::from_utf8_lossy(&out.stdout);
    assert!(summary.contains("axioms=3 defs=5 thms=1"));
    assert!(summary.contains("inductives=8 ctors=14 recs=9"));
    for (name, params, id, ty) in [
        ("propext", "[]", 100, 647),
        ("Classical.choice", "[2]", 106, 670),
        ("Quot.sound", "[2]", 113, 724),
    ] {
        let row = |value: u32| {
            format!(
                r#"{{"axiom":{{"isUnsafe":false,"levelParams":{params},"name":{id},"type":{value}}}}}"#
            )
        };
        let original = row(ty);
        assert_eq!(ANNOTATIONS.matches(&original).count(), 1);
        let (prefix, _) = ANNOTATIONS
            .split_once(&original)
            .ok_or("missing standard axiom")?;
        reject_standard(
            &[],
            &format!("{prefix}{}\n", row(540)),
            &format!("standard axiom does not have its canonical type: {name}"),
        )?;
    }
    Ok(())
}

pub(crate) fn rejects_standard_axioms_with_forged_types() -> Result<(), String> {
    for path in [
        vec!["propext"],
        vec!["Classical", "choice"],
        vec!["Quot", "sound"],
    ] {
        let mut b = NdjsonBuilder::new();
        let ids = CoreIds::new(&mut b);
        let (_, _, _, absurd) = emit_eq_and_false(&mut b, &ids);
        let mut name = 0;
        for part in &path {
            name = b.name(name, part);
        }
        b.push(format!(
            r#"{{"axiom":{{"name":{name},"levelParams":[],"type":{absurd},"isUnsafe":false}}}}"#
        ));
        let proof = b.c(name, &[]);
        b.theorem("boom", absurd, proof);
        let stream = b.finish();
        let reason = format!(
            "standard axiom does not have its canonical type: {}",
            path.join(".")
        );
        reject_standard(&[], &stream, &reason)?;
        let output = run_cli(&["-"], &stream)?;
        assert_eq!(output.status.code(), Some(1));
        let renamed = stream.replace(r#""str":"propext""#, r#""str":"assumed""#);
        if path == ["propext"] {
            let allowed = run_cli(
                &["--strict-axioms", "--allow-axiom", "assumed", "-"],
                &renamed,
            )?;
            assert!(allowed.status.success());
        }
    }
    Ok(())
}

pub(crate) fn rejects_standard_axioms_over_forged_families() -> Result<(), String> {
    let reason = "standard axiom does not have its canonical type:";
    reject_standard(&[], FORGED, &format!("{reason} Classical.choice"))?;
    let without_choice = FORGED
        .lines()
        .filter(|line| {
            !line.starts_with(r#"{"thm":"#)
                && (!line.starts_with(r#"{"axiom":"#) || line.contains(r#""levelParams":[]"#))
        })
        .collect::<Vec<_>>()
        .join("\n");
    reject_standard(&[], &without_choice, &format!("{reason} propext"))
}

pub(crate) fn rejects_unvalidated_record_fields() -> Result<(), String> {
    for flag in [
        "hasLargeElim",
        "hasEta",
        "hasProjections",
        "isK",
        "isImpredicative",
    ] {
        for (record, label) in [
            (r#""isReflexive":false"#, "inductive.type"),
            (r#""cidx":0"#, "inductive.ctor"),
            (r#""k":false"#, "inductive.rec"),
        ] {
            let stream = FAMILIES.replacen(record, &format!(r#"{record},"{flag}":true"#), 1);
            reject(&stream, &format!("unexpected field in '{label}'"))?;
            let parse_only = run_cli(&["--parse-only", "-"], &stream)?;
            assert_eq!(parse_only.status.code(), Some(1));
        }
    }
    Ok(())
}

pub(crate) fn accepts_real_320_fixture_and_rejects_forged_inductive_flags() -> Result<(), String> {
    accept(FLAGS_320)?;
    for (from, to) in [
        (r#""isRec":true"#, r#""isRec":false"#),
        (r#""isImpredicative":false"#, r#""isImpredicative":true"#),
        (r#""hasProjections":true"#, r#""hasProjections":false"#),
        (r#""isK":false,"isRec":true"#, r#""isK":true,"isRec":true"#),
    ] {
        reject(&FLAGS_320.replacen(from, to, 1), "incorrect")?;
    }
    reject(
        &FLAGS_320.replacen(r#""isImpredicative":true"#, r#""isImpredicative":false"#, 1),
        "field universe exceeds inductive universe",
    )?;
    accept(&FLAGS_320.replacen(r#""hasEta":true"#, r#""hasEta":false"#, 1))?;
    reject(
        &FLAGS_320.replacen(r#""hasLargeElim":true"#, r#""hasLargeElim":false"#, 1),
        "forbidden large elimination",
    )?;
    reject(
        &FLAGS_320.replacen(r#""isK":true"#, r#""isK":false"#, 1),
        "recursor metadata mismatch",
    )?;
    reject(
        &FLAGS_320.replace(r#""k":true"#, r#""k":false"#),
        "recursor metadata",
    )?;
    reject(
        &FLAGS_320.replace(r#""isUnsafe":false"#, r#""isUnsafe":true"#),
        "unsafe",
    )?;
    let line = r#""isK":true,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0"#;
    for unknown in [r#","isReflexive":false"#, r#","isNested":true"#] {
        let with_unknown = format!("{line}{unknown}");
        assert!(FLAGS_320.contains(line));
        reject(
            &FLAGS_320.replace(line, &with_unknown),
            "unexpected field in 'inductive.type'",
        )?;
    }
    reject(
        &FLAGS_320.replace(r#""isK":true,"#, ""),
        "missing 'isK' field",
    )?;
    let nested = FLAGS_320.replacen(
        r#""name":13,"numIndices":0,"numNested":0"#,
        r#""name":13,"numIndices":0,"numNested":1"#,
        1,
    );
    reject(&nested, "nested family count mismatch")?;
    reject(
        &FAMILIES.replace(
            r#""isRec":true,"isReflexive":false"#,
            r#""isRec":true,"isReflexive":true"#,
        ),
        "incorrect recursion flags",
    )
}

pub(crate) fn accepts_320_direct_nested_and_rejects_indirect_nested_impredicativity(
    ) -> Result<(,
), String> {
    accept(NESTED_320)?;
    reject(
        FORGED_NESTED_320,
        "field universe exceeds inductive universe",
    )?;
    reject(
        &FORGED_NESTED_320.replace(
            r#""hasEta":false,"hasLargeElim":false,"hasProjections":true,"isImpredicative":false,"isK":false,"isRec":true"#,
            r#""hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":true,"isK":false,"isRec":true"#,
        ),
        "incorrect nested projections flag",
    )?;
    reject(
        &NESTED_320.replace(
            r#""hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":true,"isK":false,"isRec":true"#,
            r#""hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":true"#,
        ),
        "field universe exceeds inductive universe",
    )?;
    reject(FORGED_ERASED_NESTED_320, "unexpected nested inductive")
}

pub(crate) fn rejects_large_elimination_around_small_eliminating_containers(
    ) -> Result<(,
), String> {
    accept(NESTED_ELIM_320)?;
    reject(
        FORGED_NESTED_ELIM_320,
        "incorrect nested large-elimination flag",
    )
}

pub(crate) fn rejects_families_declared_predicative_around_impredicative_ones(
    ) -> Result<(,
), String> {
    accept(PARAMETER_ONLY_320)?;
    reject(
        FORGED_NESTED_IMPREDICATIVE_320,
        "incorrect nested impredicativity flag",
    )?;
    for (from, to) in [
        (
            r#""isImpredicative":false,"isK":false,"isRec":true"#,
            r#""isImpredicative":true,"isK":false,"isRec":true"#,
        ),
        (
            r#""isImpredicative":true,"isK":false,"isRec":false"#,
            r#""isImpredicative":false,"isK":false,"isRec":false"#,
        ),
    ] {
        assert_eq!(FORGED_NESTED_IMPREDICATIVE_320.matches(from).count(), 1);
        accept(&FORGED_NESTED_IMPREDICATIVE_320.replace(from, to))?;
    }
    Ok(())
}

pub(crate) fn accepts_declared_impredicativity_within_its_universe_bounds() -> Result<(), String> {
    accept(IMPREDICATIVE_320)?;
    reject(
        FORGED_IMPREDICATIVE_320,
        "field universe exceeds inductive universe",
    )?;
    reject(
        &FLAGS_320.replace(
            r#""hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false"#,
            r#""hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":true"#,
        ),
        "incorrect impredicativity flag",
    )
}

pub(crate) fn expands_proofs_of_structures_with_eta_before_reducing_them() -> Result<(), String> {
    let limited =
        |stream: &str| run_cli(&["--strict-axioms", "--max-steps", "100000", "-"], stream);
    let forged = PROP_ETA_320.rfind(r#"{"thm":"#).ok_or("missing theorem")?;
    let output = limited(PROP_ETA_320.get(..forged).ok_or("bad offset")?)?;
    let message = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{message}");
    reject(PROP_ETA_320, "line 414: type mismatch")?;
    for (flag, reason) in [
        ("hasEta", "incorrect eta flag"),
        ("hasProjections", "incorrect projections flag"),
        ("hasLargeElim", "incorrect large-elimination flag"),
    ] {
        let (denied, granted) = (format!(r#""{flag}":false"#), format!(r#""{flag}":true"#));
        assert!(IMPREDICATIVE_320.contains(&denied));
        reject(&IMPREDICATIVE_320.replacen(&denied, &granted, 1), reason)?;
    }
    let old = [
        r#""hasEta":true,"hasLargeElim":true,"hasProjections":true,"isImpredicative":false,"isK":false,"#,
        r#""hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":true,"#,
    ]
    .iter()
    .fold(
        PROP_ETA_320.replace(r#""version":"3.2.0""#, r#""version":"3.1.0""#),
        |stream, flags| stream.replace(flags, r#""isReflexive":false,"#),
    );
    reject(&old, "line 162: type mismatch")
}

pub(crate) fn accepts_declared_flag_choices_and_honors_them() -> Result<(), String> {
    accept(CHOICES_320)?;
    reject(FORGED_CHOICES_320, "type mismatch")?;
    for (from, to, reason) in [
        (
            r#""isK":false,"hasProjections":true,"hasEta":true,"hasLargeElim":true"#,
            r#""isK":false,"hasProjections":true,"hasEta":false,"hasLargeElim":true"#,
            "incorrect large-elimination flag",
        ),
        (
            r#""isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":true"#,
            r#""isK":false,"hasProjections":false,"hasEta":true,"hasLargeElim":true"#,
            "incorrect eta flag",
        ),
        (
            r#""isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":false"#,
            r#""isK":false,"hasProjections":true,"hasEta":false,"hasLargeElim":false"#,
            "incorrect projections flag",
        ),
    ] {
        assert!(CHOICES_320.contains(from));
        reject(&CHOICES_320.replacen(from, to, 1), reason)?;
    }
    let mut forged_k = String::from(CHOICES_320);
    for (from, to) in [
        (
            r#""isK":false,"hasProjections":false,"hasEta":false,"hasLargeElim":false"#,
            r#""isK":true,"hasProjections":false,"hasEta":false,"hasLargeElim":false"#,
        ),
        (
            r#""numMinors":2,"k":false,"rules":[]"#,
            r#""numMinors":2,"k":true,"rules":[]"#,
        ),
    ] {
        assert_eq!(forged_k.matches(from).count(), 1);
        forged_k = forged_k.replace(from, to);
    }
    reject(&forged_k, "incorrect K-like flag")
}
