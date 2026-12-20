import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const digest = C.sha256Digest("replay-trace-1");

const confirmedEvidence = (
  over: Partial<C.CounterexampleTriageEvidence> = {}
): C.CounterexampleTriageEvidence => ({
  subject: "Core.checkedAdd",
  property: "no_overflow",
  witnessInput: '{"a":255,"b":1}',
  replay: {
    status: "reproduced",
    untouchedSource: true,
    lawfulInput: true,
    replayDigest: digest,
  },
  semanticsModelError: false,
  toolingError: null,
  ...over,
});

const sourceFix = (
  over: Partial<C.CounterexampleFixAssessment> = {}
): C.CounterexampleFixAssessment => ({
  fixKind: "source_fix",
  premisesNarrowed: false,
  failingInputStillAdmitted: true,
  failingInputPassesAfterFix: true,
  sourceModified: true,
  ...over,
});

const refusalCodes = (v: C.CounterexampleFixVerdict) =>
  Arr.map(v.refusals, (r) => r.code);

describe("5-way counterexample triage taxonomy", () => {
  it("classifies all five categories deterministically and decodes strictly", () => {
    const cases: ReadonlyArray<
      readonly [C.CounterexampleTriageCategory, C.CounterexampleTriageEvidence]
    > = [
      ["confirmed_source_finding", confirmedEvidence()],
      [
        "semantics_model_error",
        confirmedEvidence({ semanticsModelError: true }),
      ],
      [
        "tooling_failure",
        confirmedEvidence({
          replay: {
            status: "tooling_error",
            untouchedSource: true,
            lawfulInput: true,
            replayDigest: null,
          },
          toolingError: "solver timeout",
        }),
      ],
      [
        "impossible_input_domain_gap",
        confirmedEvidence({
          replay: {
            status: "reproduced",
            untouchedSource: true,
            lawfulInput: false,
            replayDigest: digest,
          },
        }),
      ],
      [
        "unresolved_candidate",
        confirmedEvidence({
          replay: {
            status: "unreplayed",
            untouchedSource: true,
            lawfulInput: true,
            replayDigest: null,
          },
        }),
      ],
    ];

    assert.deepStrictEqual(
      Arr.map(cases, ([cat]) => cat),
      [...C.COUNTEREXAMPLE_TRIAGE_CATEGORIES]
    );

    for (const [expected, ev] of cases) {
      assert.isTrue(Result.isSuccess(C.decodeCounterexampleTriageEvidence(ev)));
      const verdict = C.classifyCounterexample(ev);
      assert.strictEqual(verdict.category, expected);
      assert.deepStrictEqual(verdict, C.classifyCounterexample(ev));
      assert.isTrue(
        Result.isSuccess(C.decodeCounterexampleTriageVerdict(verdict))
      );
    }

    const postReplayTooling = C.classifyCounterexample(
      confirmedEvidence({ toolingError: "runner exit 137" })
    );
    assert.strictEqual(postReplayTooling.category, "tooling_failure");
  });

  it("enforces fail-closed classification on un-replayed and incomplete candidates", () => {
    const unreplayedVariants: ReadonlyArray<C.CounterexampleTriageEvidence> = [
      confirmedEvidence({
        replay: {
          status: "unreplayed",
          untouchedSource: true,
          lawfulInput: true,
          replayDigest: digest,
        },
      }),
      confirmedEvidence({
        replay: {
          status: "unreplayed",
          untouchedSource: true,
          lawfulInput: false,
          replayDigest: digest,
        },
        semanticsModelError: true,
        toolingError: "ignored when unreplayed",
      }),
      confirmedEvidence({
        replay: {
          status: "reproduced",
          untouchedSource: false,
          lawfulInput: true,
          replayDigest: digest,
        },
      }),
      confirmedEvidence({
        replay: {
          status: "reproduced",
          untouchedSource: true,
          lawfulInput: true,
          replayDigest: null,
        },
      }),
      confirmedEvidence({
        replay: {
          status: "not_reproduced",
          untouchedSource: true,
          lawfulInput: true,
          replayDigest: digest,
        },
      }),
    ];

    for (const ev of unreplayedVariants) {
      const verdict = C.classifyCounterexample(ev);
      assert.strictEqual(verdict.category, "unresolved_candidate");
      const forgedBody = {
        category: "confirmed_source_finding" as const,
        evidence: ev,
        reason: "forged confirmation",
      };
      const forged = {
        schemaVersion: C.TRIAGE_SCHEMA_VERSION,
        ...forgedBody,
        verdictDigest: C.triageVerdictDigest(forgedBody),
      };
      assert.isTrue(
        Result.isFailure(C.decodeCounterexampleTriageVerdict(forged))
      );
    }
  });

  it("rejects malformed evidence, unknown categories, excess properties, and tampered digests", () => {
    const clean = C.classifyCounterexample(confirmedEvidence());
    const badVerdicts: ReadonlyArray<unknown> = [
      { ...clean, extra: true },
      { ...clean, category: "benign_bug" },
      { ...clean, verdictDigest: C.sha256Digest("tampered") },
      { ...clean, evidence: { ...clean.evidence, extra: 1 } },
      {
        ...clean,
        evidence: {
          ...clean.evidence,
          replay: { ...clean.evidence.replay, replayDigest: "not-a-sha256" },
        },
      },
      { ...clean, evidence: { ...clean.evidence, subject: "" } },
    ];
    for (const raw of badVerdicts)
      assert.isTrue(Result.isFailure(C.decodeCounterexampleTriageVerdict(raw)));
  });

  it("rejects premise-narrowing and failing-input exclusion as confirmed source fixes", () => {
    const cleanFix = sourceFix();
    assert.isTrue(
      Result.isSuccess(
        S.decodeResult(C.CounterexampleFixAssessment)(cleanFix, {
          onExcessProperty: "error",
        })
      )
    );
    const ok = C.evaluateCounterexampleFix({
      category: "confirmed_source_finding",
      fix: cleanFix,
    });
    assert.isTrue(ok.accepted);
    assert.isTrue(ok.countsAsConfirmedSourceFix);
    assert.deepStrictEqual(ok.refusals, []);
    assert.isTrue(
      Result.isSuccess(
        S.decodeResult(C.CounterexampleFixVerdict)(ok, {
          onExcessProperty: "error",
        })
      )
    );

    const gamingAttempts: ReadonlyArray<C.CounterexampleFixAssessment> = [
      sourceFix({ fixKind: "premise_narrowing", premisesNarrowed: true }),
      sourceFix({
        fixKind: "input_exclusion",
        failingInputStillAdmitted: false,
      }),
      sourceFix({ premisesNarrowed: true }),
      sourceFix({ failingInputStillAdmitted: false }),
    ];

    for (const attempt of gamingAttempts) {
      const verdict = C.evaluateCounterexampleFix({
        category: "confirmed_source_finding",
        fix: attempt,
      });
      assert.isFalse(verdict.accepted);
      assert.isFalse(verdict.countsAsConfirmedSourceFix);
      assert.include(refusalCodes(verdict), "premise-exclusion-forbidden");
      assert.isTrue(
        Result.isSuccess(
          S.decodeResult(C.CounterexampleFixVerdict)(verdict, {
            onExcessProperty: "error",
          })
        )
      );
    }

    const unfixed = C.evaluateCounterexampleFix({
      category: "confirmed_source_finding",
      fix: sourceFix({ failingInputPassesAfterFix: false }),
    });
    assert.isFalse(unfixed.accepted);
    assert.deepStrictEqual(refusalCodes(unfixed), [
      "failing-input-not-resolved",
    ]);

    const noSourceEdit = C.evaluateCounterexampleFix({
      category: "confirmed_source_finding",
      fix: sourceFix({ sourceModified: false }),
    });
    assert.isFalse(noSourceEdit.accepted);
    assert.deepStrictEqual(refusalCodes(noSourceEdit), ["non-source-fix"]);
  });

  it("never counts non-source categories or unconfirmed findings as confirmed source fixes", () => {
    const modelFix = C.evaluateCounterexampleFix({
      category: "semantics_model_error",
      fix: {
        fixKind: "model_alignment",
        premisesNarrowed: false,
        failingInputStillAdmitted: true,
        failingInputPassesAfterFix: true,
        sourceModified: false,
      },
    });
    assert.isTrue(modelFix.accepted);
    assert.isFalse(modelFix.countsAsConfirmedSourceFix);

    const domainFix = C.evaluateCounterexampleFix({
      category: "impossible_input_domain_gap",
      fix: {
        fixKind: "domain_refinement",
        premisesNarrowed: true,
        failingInputStillAdmitted: false,
        failingInputPassesAfterFix: true,
        sourceModified: false,
      },
    });
    assert.isTrue(domainFix.accepted);
    assert.isFalse(domainFix.countsAsConfirmedSourceFix);

    for (const unconfirmed of [
      "unresolved_candidate",
      "tooling_failure",
    ] as const) {
      const verdict = C.evaluateCounterexampleFix({
        category: unconfirmed,
        fix: sourceFix(),
      });
      assert.isFalse(verdict.accepted);
      assert.isFalse(verdict.countsAsConfirmedSourceFix);
      assert.deepStrictEqual(refusalCodes(verdict), ["unconfirmed-finding"]);
    }

    const isFixVerdict = S.is(C.CounterexampleFixVerdict);
    assert.isFalse(
      isFixVerdict({
        category: "semantics_model_error",
        accepted: true,
        countsAsConfirmedSourceFix: true,
        refusals: [],
      })
    );
    assert.isFalse(
      isFixVerdict({
        category: "confirmed_source_finding",
        accepted: false,
        countsAsConfirmedSourceFix: false,
        refusals: [],
      })
    );
  });
});
