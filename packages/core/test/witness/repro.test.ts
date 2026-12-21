import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { H, REPO_ROOT, decodeReport } from "./helpers.ts";

const { eq, reportFixture: rf, withTempDir: td, writePair: wp } = H;
const [VBIN, RNM, cid] = [
  join(REPO_ROOT, "node_modules/vitest/vitest.mjs"),
  join(REPO_ROOT, "node_modules"),
  S.decodeSync(C.CandidateId),
];
const PROTO = S.decodeSync(S.fromJsonString(S.Json))(
  '{"__proto__":{"polluted":true},"ok":1}'
);
const rN = (d: string, n: string, s: string) => {
  const f = join(d, n);
  fs.writeFileSync(f, s);
  const env = { ...process.env };
  delete env.VITEST;
  return spawnSync("node", [f], { cwd: d, env, encoding: "utf8" });
};
const rV = (d: string, n: string, s: string) => {
  const lk = join(d, "node_modules");
  if (!fs.existsSync(lk)) fs.symlinkSync(RNM, lk, "dir");
  fs.writeFileSync(join(d, n), s);
  return spawnSync("node", [VBIN, "run", "--root", d, n], {
    cwd: d,
    encoding: "utf8",
  });
};
const mkE = (i: C.WitnessEnvelopeInput): C.WitnessEnvelope => {
  const m = C.makeWitnessEnvelope(i);
  if (R.isFailure(m)) throw m.failure;
  return m.success;
};
const okS = (
  sn: W.WitnessReproSnippet | undefined,
  k: W.WitnessReproSnippet["kind"]
) => {
  assert.isDefined(sn);
  const d = S.decodeSync(W.WitnessReproSnippet)(sn);
  eq(`${d.format}/${d.kind}`, `${W.WitnessReproFormat}/${k}`);
  assert.isNotEmpty(d.source);
  return d;
};
const rg = (
  d: string,
  id: string,
  src: string,
  fx: string,
  err: string,
  vErr?: string
) => {
  const red = rN(d, `${id}-red.mjs`, src);
  assert.notStrictEqual(red.status, 0);
  assert.include(red.stderr, err);
  eq(rN(d, `${id}-green.mjs`, fx).status, 0);
  if (vErr !== undefined) {
    const vr = rV(d, `${id}-red.test.mjs`, src);
    assert.notStrictEqual(vr.status, 0);
    if (vErr) assert.include(vr.stdout + vr.stderr, vErr);
    eq(rV(d, `${id}-green.test.mjs`, fx).status, 0);
  }
};
const sb = (i: C.WitnessEnvelopeInput) =>
  okS(W.renderSurfaceBCounterexampleRepro(mkE(i)), "surface-b-counterexample");
const vc = (id: string, pre: boolean, k: number) =>
  okS(
    W.renderSurfaceBVacuityRepro({
      report: {
        candidateId: cid(id),
        preAndPostSat: true,
        preAndNotPostSat: pre,
        mutantsTotal: 100,
        mutantsKilled: k,
      },
    }),
    "surface-b-vacuity"
  );
const rep = (a: string, b: string, s: string) => Str.replace(a, b)(s);
const BF = {
  declKind: "theorem" as const,
  kind: "SILENT_WEAKENING" as const,
  direction: "weaker" as const,
  coveringTheorems: [],
  unfoldedDeps: [],
  detail: "weakened",
  unmentioned: false,
};
const HDR = "#### Runnable repro snippets";

describe("@proofseam/core/witness repro snippet emitter", () => {
  it("emits deterministic snippets, canonicalizes Surface B, and rejects bad thresholds", () => {
    assert.isUndefined(
      W.renderSpecDriftRepro({ name: "Spec.ok", kind: "REFACTOR_ONLY" })
    );
    const f: W.SpecDriftReproInput = {
      name: "Spec.bound",
      kind: "SILENT_WEAKENING",
      witness: {
        input: "a = 0, b = 10",
        baseOutcome: "True",
        headOutcome: "False",
      },
    };
    const [a, b] = [
      okS(W.renderSpecDriftRepro(f), "spec-drift"),
      okS(W.renderSpecDriftRepro(f), "spec-drift"),
    ];
    assert.deepStrictEqual(a, b);
    eq(a.subject, "Spec.bound");
    const c1 = sb({
      kind: "counterexample",
      seamId: "seam/core",
      property: "roundtrip",
      input: { z: 2, a: 1 },
      expected: { ok: true, code: 0 },
      observed: { ok: false, code: 1 },
    });
    const c2 = sb({
      kind: "counterexample",
      seamId: "seam/core",
      property: "roundtrip",
      input: { a: 1, z: 2 },
      expected: { code: 0, ok: true },
      observed: { code: 1, ok: false },
    });
    eq(c1.source, c2.source);
    const report: C.VacuityReport = {
      candidateId: cid("cand-1"),
      preAndPostSat: true,
      preAndNotPostSat: true,
      mutantsTotal: 100,
      mutantsKilled: 89,
    };
    for (const minimumKillPercent of [-1, 101, 1.5, Number.NaN])
      assert.throws(
        () => W.renderSurfaceBVacuityRepro({ report, minimumKillPercent }),
        RangeError
      );
  });

  it.live(
    "executes spec-drift and Surface B snippets red-to-green in Node and Vitest",
    () =>
      td("psw-repro-", (d) =>
        E.sync(() => {
          const s = okS(
            W.renderSpecDriftRepro({
              name: "Arith.clamp_le",
              kind: "SILENT_WEAKENING",
              witness: {
                input: "x = 7",
                baseOutcome: "7 <= 5 (false)",
                headOutcome: "7 <= 6 (false)",
              },
            }),
            "spec-drift"
          );
          rg(
            d,
            "spec",
            s.source,
            rep(
              "const head = (_input) => headOutcome;",
              "const head = (_input) => baseOutcome;",
              s.source
            ),
            "Arith.clamp_le diverges at x = 7",
            "SILENT_WEAKENING Arith.clamp_le"
          );
          const p = sb({
            kind: "counterexample",
            seamId: "seam/bounds",
            property: "invariant-domain",
            input: 11,
            expected: false,
            observed: true,
          });
          rg(
            d,
            "paired",
            p.source,
            rep(
              "const implementationUnderTest = (_input) => witness.observed;",
              "const implementationUnderTest = (_input) => witness.expected;",
              p.source
            ),
            "Surface B counterexample seam/bounds/invariant-domain",
            ""
          );
          const u = sb({
            kind: "counterexample",
            seamId: "seam/migrate",
            property: "widened-domain",
            input: { count: -1 },
            observed: "v2 only",
          });
          rg(
            d,
            "unpaired",
            u.source,
            rep(
              "const implementationUnderTest = (_input) => ({\n  property: witness.property,\n  observed: witness.observed,\n});",
              "const implementationUnderTest = (_input) => undefined;",
              u.source
            ),
            "must stop reproducing"
          );
          const t = sb({
            kind: "trace",
            seamId: "seam/machine",
            property: "newly-reachable-invalid-state",
            initialState: 0,
            events: [{ op: "inc", delta: 5 }, { op: "overflow" }],
          });
          assert.include(t.source, "events: witness.events");
          rg(
            d,
            "trace",
            t.source,
            rep(
              "const implementationUnderTest = (_input) => ({\n  property: witness.property,\n  events: witness.events,\n});",
              "const implementationUnderTest = (_input) => undefined;",
              t.source
            ),
            "Surface B trace witness seam/machine/newly-reachable-invalid-state"
          );
          rg(
            d,
            "vac",
            vc("cand-vacuous", false, 89).source,
            vc("cand-fixed", true, 90).source,
            "must become non-vacuous"
          );
        })
      )
  );

  it.live(
    "escapes hostile payloads safely and prevents __proto__ pollution",
    () =>
      td("psw-repro-safe-", (d) =>
        E.sync(() => {
          const witness = {
            input:
              "x = `tick` ```fence``` ${process.exit(0)} \"q\" 's' \\ slash\nline2\r\u2028\u2029*/",
            baseOutcome: "accepts",
            headOutcome: "rejects",
          };
          const sn = okS(
            W.renderSpecDriftRepro({
              name: "Spec.`${bad}`\nname",
              kind: "SILENT_WEAKENING",
              witness,
            }),
            "spec-drift"
          );
          const res = rN(d, "hostile.mjs", sn.source);
          assert.notStrictEqual(res.status, 0);
          assert.include(res.stderr, "diverges at");
          const pSn = sb({
            kind: "counterexample",
            seamId: "seam/proto",
            property: "safe-json",
            input: PROTO,
            observed: "bad",
          });
          const probe = rep(
            "if (process.env.VITEST === undefined) repro();",
            'assert.strictEqual(({}).polluted, undefined);\nassert.strictEqual(Object.prototype.hasOwnProperty.call(witnessInput, "__proto__"), true);\nassert.deepStrictEqual(witnessInput["__proto__"], { polluted: true });\nif (process.env.VITEST === undefined) assert.throws(repro);',
            pSn.source
          );
          eq(rN(d, "proto.mjs", probe).status, 0);
          const md = W.renderPrReport(
            rf([
              {
                ...BF,
                name: "Spec.`${bad}`\nname",
                witness,
                reproSnippet: {
                  format: W.WitnessReproFormat,
                  kind: "spec-drift",
                  subject: "tampered",
                  source: "process.exit(0);",
                },
              },
            ])
          );
          assert.include(md, HDR);
          assert.include(md, "````js\n");
          assert.notInclude(md, "process.exit(0);");
          assert.include(md, sn.source);
          assert.notInclude(W.renderPrReport(rf([])), HDR);
          const sbMd = W.renderPrReport(
            rf([
              {
                ...BF,
                name: "seam/proto/safe-json",
                declKind: "def",
                kind: "UNCOVERED_CHANGE",
                direction: "incomparable",
                detail: "surface b witness",
                reproSnippet: pSn,
              },
            ])
          );
          assert.include(sbMd, HDR);
          assert.include(sbMd, pSn.source);
        })
      )
  );

  it.live(
    "emits runnable SILENT_WEAKENING repro snippets in JSON and Markdown CLI output",
    () =>
      td("psw-repro-cli-", (d) =>
        E.gen(function* () {
          const [bp, hp] = wp(
            d,
            "def ok (x : Nat) : Prop := x < 5\n",
            "def ok (x : Nat) : Prop := x < 6\n"
          );
          const [jR, mR] = yield* E.all(
            [
              W.runCli([bp, hp, "--json", "--gate"]),
              W.runCli([bp, hp, "--gate"]),
            ],
            { concurrency: 2 }
          );
          eq(`${jR.exitCode}/${mR.exitCode}`, "2/2");
          const wk = A.filter(
            (yield* decodeReport(jR.output)).findings,
            (x) => x.kind === "SILENT_WEAKENING" && x.witness !== undefined
          );
          assert.isTrue(wk.length > 0);
          const sn = okS(wk[0]?.reproSnippet, "spec-drift");
          assert.include(mR.output, HDR);
          assert.include(mR.output, sn.source);
          const ex = rN(d, "cli-repro.mjs", sn.source);
          assert.notStrictEqual(ex.status, 0);
          assert.include(ex.stderr, "diverges at x = 5");
        })
      )
  );
});
