import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as Option from "effect/Option";

import { H, must } from "./helpers.ts";

const h = C.sha256Digest;
const ev = (
  over: Partial<W.SpecDriftWitnessEvidence> = {}
): W.SpecDriftWitnessEvidence => ({
  baseSpecHash: h("base-spec"),
  headSpecHash: h("head-spec"),
  subject: "Spec.f",
  obligation: "SPEC_CHANGED:incomparable",
  concreteInput: "0",
  baseOutcome: "1",
  headOutcome: "2",
  source: "human-acknowledged",
  humanVerdict: "bug",
  ...over,
});
const rp = (
  over: Partial<W.WitnessReplayAttestation> = {}
): W.WitnessReplayAttestation => ({
  source: "kernel-verified",
  status: "proven",
  ...over,
});
const bind = (e = ev(), r = rp()) =>
  W.bindWitnessTranscript({ evidence: e, replay: r });
const chk = (v: W.WitnessTranscriptBindingVerdict) =>
  Arr.join(
    Arr.map(v.refusals, (r) => r.check),
    ","
  );
const ver = W.verifyWitnessTranscriptBinding;
const OB = "obligation-binding,event-projection";
const ED = "event-projection,decision-binding";

describe("witness transcript binding", () => {
  it("binds valid witnesses, rejects weaker sources, tampering, and field mutations", () => {
    const input = { evidence: ev(), replay: rp() };
    const b0 = W.bindWitnessTranscript(input);
    assert.deepStrictEqual(b0, W.bindWitnessTranscript(input));
    H.eq(b0.claimHash, W.witnessObligationHash(input.evidence));
    H.eq(
      `${Arr.join(
        Arr.map(b0.transcript.entries, (e) => e.event.source),
        ","
      )}/${b0.transcript.entries[0]?.event.verdict}`,
      "human-acknowledged,kernel-verified/regression"
    );
    const v = ver(b0);
    H.eq(
      `${v.accepted}/${v.refusals.length}/${v.transcript?.status}/${v.transcript?.validPrefix}`,
      "true/0/proven/2"
    );
    H.eq(
      `${ver({}).accepted}/${ver(bind(ev({ humanVerdict: "intended" }))).accepted}`,
      "false/true"
    );
    for (const s of [
      "prose-mention",
      "untrusted-proposal",
      "untrusted-ai",
      "diagnostic-audit",
    ] as const) {
      const [a, r] = [
        ver(bind(ev({ source: s }))),
        ver(bind(ev(), rp({ source: s }))),
      ];
      assert.isFalse(a.accepted || r.accepted, s);
      assert.include(chk(a), "acknowledgement-source", s);
      assert.include(chk(r), "replay-source", s);
    }
    for (const b of [
      bind(ev({ source: "kernel-verified" })),
      bind(ev(), rp({ source: "human-acknowledged" })),
      bind(ev(), rp({ status: "refuted" })),
    ])
      assert.isFalse(ver(b).accepted);
    for (const [patch, exp] of [
      [
        { source: "diagnostic-audit" },
        "event-projection,acknowledgement-source",
      ],
      [{ subject: "Spec.g" }, OB],
      [{ obligation: "SILENT_WEAKENING:weaker" }, OB],
      [{ baseSpecHash: h("other-base") }, OB],
      [{ headSpecHash: h("other-head") }, OB],
      [{ concreteInput: "1" }, ED],
      [{ baseOutcome: "2" }, ED],
      [{ headOutcome: "1" }, ED],
      [{ humanVerdict: "intended" }, ED],
    ] as const) {
      const mv = ver({ ...b0, evidence: { ...b0.evidence, ...patch } });
      H.eq(`${mv.accepted}/${chk(mv)}`, `false/${exp}`);
    }
    const tx = C.sealWitnessTranscript({
      claimHash: b0.claimHash,
      events: Arr.map(b0.transcript.entries, (e, i) =>
        i === 0 ? { ...e.event, input: "1" } : e.event
      ),
    });
    const tam = ver({ ...b0, transcript: tx });
    H.eq(
      `${C.verifyWitnessTranscript(tx).accepted}/${tam.accepted}/${chk(tam)}/${tam.transcript?.accepted}`,
      `true/false/${ED}/true`
    );
    const sp = ver({
      ...b0,
      transcript: {
        ...b0.transcript,
        entries: Arr.map(b0.transcript.entries, (e, i) =>
          i === 1
            ? {
                ...e,
                event: { ...e.event, source: "human-acknowledged" as const },
              }
            : e
        ),
      },
    });
    assert.isFalse(sp.accepted);
    assert.include(chk(sp), "event-projection");
    assert.include(chk(sp), "transcript-chain");
  });

  it.live(
    "traces an actual diffLeanSpecs witness through binding and replay",
    () =>
      E.gen(function* () {
        const bd = "theorem bound (x : Nat) : f x ≥ x := by unfold f; omega\n";
        const rep = yield* H.diff(
          `def f (x : Nat) : Nat := x + 1\n${bd}`,
          `def f (x : Nat) : Nat := x + 2\n${bd}`
        );
        const f = must(
          Option.getOrUndefined(
            Arr.findFirst(rep.findings, (x) => x.name === "f")
          )
        );
        const w = must(f.witness);
        const input = {
          evidence: ev({
            baseSpecHash: rep.baseHash,
            headSpecHash: rep.headHash,
            subject: f.name,
            obligation: `${f.kind}:${f.direction}`,
            concreteInput: w.input,
            baseOutcome: w.baseOutcome,
            headOutcome: w.headOutcome,
          }),
          replay: rp(),
        };
        const b = W.bindWitnessTranscript(input);
        assert.deepStrictEqual(b, W.bindWitnessTranscript(input));
        H.eq(
          `${ver(b).accepted}/${ver(b).transcript?.status}/${ver({ ...b, evidence: { ...b.evidence, subject: "other" } }).accepted}`,
          "true/proven/false"
        );
      })
  );
});
