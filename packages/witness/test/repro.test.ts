import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as W from "@proofseam/witness";
import { runCli } from "@proofseam/witness/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as T from "./helpers.ts";

const REPO_ROOT = fileURLToPath(new URL("../../..", import.meta.url));
const VITEST_BIN = join(REPO_ROOT, "node_modules/vitest/vitest.mjs");
const REPO_NODE_MODULES = join(REPO_ROOT, "node_modules");
const CAND_VACUOUS = S.decodeSync(C.CandidateId)("cand-vacuous");
const CAND_FIXED = S.decodeSync(C.CandidateId)("cand-fixed");
const PROTO_INPUT = S.decodeSync(S.fromJsonString(S.Json))(
  '{"__proto__":{"polluted":true},"ok":1}'
);

const runNode = (dir: string, name: string, source: string) => {
  const file = join(dir, name);
  fs.writeFileSync(file, source);
  const env = { ...process.env };
  delete env.VITEST;
  return spawnSync("node", [file], { cwd: dir, env, encoding: "utf8" });
};

const runVitest = (dir: string, name: string, source: string) => {
  const link = join(dir, "node_modules");
  if (!fs.existsSync(link)) fs.symlinkSync(REPO_NODE_MODULES, link, "dir");
  const file = join(dir, name);
  fs.writeFileSync(file, source);
  return spawnSync("node", [VITEST_BIN, "run", "--root", dir, name], {
    cwd: dir,
    encoding: "utf8",
  });
};

const makeEnvelope = (input: C.WitnessEnvelopeInput): C.WitnessEnvelope => {
  const made = C.makeWitnessEnvelope(input);
  if (R.isFailure(made)) throw made.failure;
  return made.success;
};

const expectValidSnippet = (
  snippet: W.WitnessReproSnippet | undefined,
  kind: W.WitnessReproSnippet["kind"]
): W.WitnessReproSnippet => {
  assert.isDefined(snippet);
  const decoded = S.decodeSync(W.WitnessReproSnippet)(snippet);
  assert.strictEqual(decoded.format, W.WitnessReproFormat);
  assert.strictEqual(decoded.kind, kind);
  assert.isNotEmpty(decoded.source);
  return decoded;
};

describe("@proofseam/witness repro snippet emitter", () => {
  it("emits deterministic schema-valid spec-drift snippets and skips witnessless findings", () => {
    assert.isUndefined(
      W.renderSpecDriftRepro({ name: "Spec.ok", kind: "REFACTOR_ONLY" })
    );
    const finding: W.SpecDriftReproInput = {
      name: "Spec.bound",
      kind: "SILENT_WEAKENING",
      witness: {
        input: "a = 0, b = 10",
        baseOutcome: "True",
        headOutcome: "False",
      },
    };
    const first = expectValidSnippet(
      W.renderSpecDriftRepro(finding),
      "spec-drift"
    );
    const second = expectValidSnippet(
      W.renderSpecDriftRepro(finding),
      "spec-drift"
    );
    assert.deepStrictEqual(first, second);
    assert.strictEqual(first.subject, "Spec.bound");
  });

  it("canonicalizes Surface B envelopes deterministically and rejects invalid vacuity thresholds", () => {
    const a = makeEnvelope({
      kind: "counterexample",
      seamId: "seam/core",
      property: "roundtrip",
      input: { z: 2, a: 1 },
      expected: { ok: true, code: 0 },
      observed: { ok: false, code: 1 },
    });
    const b = makeEnvelope({
      kind: "counterexample",
      seamId: "seam/core",
      property: "roundtrip",
      input: { a: 1, z: 2 },
      expected: { code: 0, ok: true },
      observed: { code: 1, ok: false },
    });
    const ra = expectValidSnippet(
      W.renderSurfaceBCounterexampleRepro(a),
      "surface-b-counterexample"
    );
    const rb = expectValidSnippet(
      W.renderSurfaceBCounterexampleRepro(b),
      "surface-b-counterexample"
    );
    assert.strictEqual(ra.source, rb.source);

    const vacuous: C.VacuityReport = {
      candidateId: S.decodeSync(C.CandidateId)("cand-1"),
      preAndPostSat: true,
      preAndNotPostSat: true,
      mutantsTotal: 100,
      mutantsKilled: 89,
    };
    assert.throws(
      () =>
        W.renderSurfaceBVacuityRepro({
          report: vacuous,
          minimumKillPercent: -1,
        }),
      RangeError
    );
    assert.throws(
      () =>
        W.renderSurfaceBVacuityRepro({
          report: vacuous,
          minimumKillPercent: 101,
        }),
      RangeError
    );
    assert.throws(
      () =>
        W.renderSurfaceBVacuityRepro({
          report: vacuous,
          minimumKillPercent: 1.5,
        }),
      RangeError
    );
    assert.throws(
      () =>
        W.renderSurfaceBVacuityRepro({
          report: vacuous,
          minimumKillPercent: Number.NaN,
        }),
      RangeError
    );
  });

  it.live(
    "executes spec-drift snippets red on weakened witness and green on fixed spec in Node and Vitest",
    () =>
      T.F.withTempDir("psw-repro-spec-", (dir) =>
        E.sync(() => {
          const snippet = expectValidSnippet(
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
          const red = runNode(dir, "repro-red.mjs", snippet.source);
          assert.notStrictEqual(red.status, 0);
          assert.include(red.stderr, "Arith.clamp_le diverges at x = 7");

          const fixed = Str.replace(
            "const head = (_input) => headOutcome;",
            "const head = (_input) => baseOutcome;"
          )(snippet.source);
          const green = runNode(dir, "repro-green.mjs", fixed);
          assert.strictEqual(green.status, 0, green.stderr);

          const vRed = runVitest(dir, "repro-red.test.mjs", snippet.source);
          assert.notStrictEqual(vRed.status, 0);
          assert.include(
            vRed.stdout + vRed.stderr,
            "SILENT_WEAKENING Arith.clamp_le"
          );

          const vGreen = runVitest(dir, "repro-green.test.mjs", fixed);
          assert.strictEqual(vGreen.status, 0, vGreen.stdout + vGreen.stderr);
        })
      )
  );

  it.live(
    "executes Surface B counterexample, trace, and vacuity snippets red-to-green in Node and Vitest",
    () =>
      T.F.withTempDir("psw-repro-sb-", (dir) =>
        E.sync(() => {
          const paired = makeEnvelope({
            kind: "counterexample",
            seamId: "seam/bounds",
            property: "invariant-domain",
            input: 11,
            expected: false,
            observed: true,
          });
          const pairedSnippet = expectValidSnippet(
            W.renderSurfaceBCounterexampleRepro(paired),
            "surface-b-counterexample"
          );
          const pRed = runNode(dir, "paired-red.mjs", pairedSnippet.source);
          assert.notStrictEqual(pRed.status, 0);
          assert.include(
            pRed.stderr,
            "Surface B counterexample seam/bounds/invariant-domain"
          );
          const pFixed = Str.replace(
            "const implementationUnderTest = (_input) => witness.observed;",
            "const implementationUnderTest = (_input) => witness.expected;"
          )(pairedSnippet.source);
          const pGreen = runNode(dir, "paired-green.mjs", pFixed);
          assert.strictEqual(pGreen.status, 0, pGreen.stderr);

          const vPairedRed = runVitest(
            dir,
            "paired-red.test.mjs",
            pairedSnippet.source
          );
          assert.notStrictEqual(vPairedRed.status, 0);
          const vPairedGreen = runVitest(dir, "paired-green.test.mjs", pFixed);
          assert.strictEqual(
            vPairedGreen.status,
            0,
            vPairedGreen.stdout + vPairedGreen.stderr
          );

          const unpaired = makeEnvelope({
            kind: "counterexample",
            seamId: "seam/migrate",
            property: "widened-domain",
            input: { count: -1 },
            observed: "v2 only",
          });
          const unpairedSnippet = expectValidSnippet(
            W.renderSurfaceBCounterexampleRepro(unpaired),
            "surface-b-counterexample"
          );
          const uRed = runNode(dir, "unpaired-red.mjs", unpairedSnippet.source);
          assert.notStrictEqual(uRed.status, 0);
          assert.include(uRed.stderr, "must stop reproducing");
          const uFixed = Str.replace(
            "const implementationUnderTest = (_input) => ({\n  property: witness.property,\n  observed: witness.observed,\n});",
            "const implementationUnderTest = (_input) => undefined;"
          )(unpairedSnippet.source);
          const uGreen = runNode(dir, "unpaired-green.mjs", uFixed);
          assert.strictEqual(uGreen.status, 0, uGreen.stderr);

          const trace = makeEnvelope({
            kind: "trace",
            seamId: "seam/machine",
            property: "newly-reachable-invalid-state",
            initialState: 0,
            events: [{ op: "inc", delta: 5 }, { op: "overflow" }],
          });
          const traceSnippet = expectValidSnippet(
            W.renderSurfaceBCounterexampleRepro(trace),
            "surface-b-counterexample"
          );
          assert.include(traceSnippet.source, "events: witness.events");
          const tRed = runNode(dir, "trace-red.mjs", traceSnippet.source);
          assert.notStrictEqual(tRed.status, 0);
          assert.include(
            tRed.stderr,
            "Surface B trace witness seam/machine/newly-reachable-invalid-state"
          );
          const tFixed = Str.replace(
            "const implementationUnderTest = (_input) => ({\n  property: witness.property,\n  events: witness.events,\n});",
            "const implementationUnderTest = (_input) => undefined;"
          )(traceSnippet.source);
          const tGreen = runNode(dir, "trace-green.mjs", tFixed);
          assert.strictEqual(tGreen.status, 0, tGreen.stderr);

          const vacuous: C.VacuityReport = {
            candidateId: CAND_VACUOUS,
            preAndPostSat: true,
            preAndNotPostSat: false,
            mutantsTotal: 100,
            mutantsKilled: 89,
          };
          const vacSnippet = expectValidSnippet(
            W.renderSurfaceBVacuityRepro({ report: vacuous }),
            "surface-b-vacuity"
          );
          const vacRed = runNode(dir, "vac-red.mjs", vacSnippet.source);
          assert.notStrictEqual(vacRed.status, 0);
          assert.include(vacRed.stderr, "must become non-vacuous");

          const nonVacuous: C.VacuityReport = {
            candidateId: CAND_FIXED,
            preAndPostSat: true,
            preAndNotPostSat: true,
            mutantsTotal: 100,
            mutantsKilled: 90,
          };
          const okSnippet = expectValidSnippet(
            W.renderSurfaceBVacuityRepro({ report: nonVacuous }),
            "surface-b-vacuity"
          );
          const vacGreen = runNode(dir, "vac-green.mjs", okSnippet.source);
          assert.strictEqual(vacGreen.status, 0, vacGreen.stderr);
        })
      )
  );

  it.live(
    "escapes hostile payloads safely and prevents __proto__ pollution",
    () =>
      T.F.withTempDir("psw-repro-safe-", (dir) =>
        E.sync(() => {
          const hostile =
            "x = `tick` ```fence``` ${process.exit(0)} \"q\" 's' \\ slash\nline2\r\u2028\u2029*/";
          const snippet = expectValidSnippet(
            W.renderSpecDriftRepro({
              name: "Spec.`${bad}`\nname",
              kind: "SILENT_WEAKENING",
              witness: {
                input: hostile,
                baseOutcome: "accepts",
                headOutcome: "rejects",
              },
            }),
            "spec-drift"
          );
          const res = runNode(dir, "hostile.mjs", snippet.source);
          assert.notStrictEqual(res.status, 0);
          assert.include(res.stderr, "diverges at");

          const protoEnv = makeEnvelope({
            kind: "counterexample",
            seamId: "seam/proto",
            property: "safe-json",
            input: PROTO_INPUT,
            observed: "bad",
          });
          const protoSnippet = expectValidSnippet(
            W.renderSurfaceBCounterexampleRepro(protoEnv),
            "surface-b-counterexample"
          );
          const probeSource = Str.replace(
            "if (process.env.VITEST === undefined) repro();",
            'assert.strictEqual(({}).polluted, undefined);\nassert.strictEqual(Object.prototype.hasOwnProperty.call(witnessInput, "__proto__"), true);\nassert.deepStrictEqual(witnessInput["__proto__"], { polluted: true });\nif (process.env.VITEST === undefined) assert.throws(repro);'
          )(protoSnippet.source);
          const protoRes = runNode(dir, "proto.mjs", probeSource);
          assert.strictEqual(protoRes.status, 0, protoRes.stderr);

          const md = W.renderPrReport(
            T.F.reportFixture([
              {
                name: "Spec.`${bad}`\nname",
                declKind: "theorem",
                kind: "SILENT_WEAKENING",
                direction: "weaker",
                coveringTheorems: [],
                unfoldedDeps: [],
                detail: "weakened",
                unmentioned: false,
                witness: {
                  input: hostile,
                  baseOutcome: "accepts",
                  headOutcome: "rejects",
                },
                reproSnippet: {
                  format: W.WitnessReproFormat,
                  kind: "spec-drift",
                  subject: "tampered",
                  source: "process.exit(0);",
                },
              },
            ])
          );
          assert.include(md, "#### Runnable repro snippets");
          assert.include(md, "````js\n");
          assert.notInclude(md, "process.exit(0);");
          assert.include(md, snippet.source);

          const cleanMd = W.renderPrReport(T.F.reportFixture([]));
          assert.notInclude(cleanMd, "#### Runnable repro snippets");

          const explicitSb: W.DeclFinding = {
            name: "seam/proto/safe-json",
            declKind: "def",
            kind: "UNCOVERED_CHANGE",
            direction: "incomparable",
            coveringTheorems: [],
            unfoldedDeps: [],
            detail: "surface b witness",
            unmentioned: false,
            reproSnippet: protoSnippet,
          };
          const sbMd = W.renderPrReport(T.F.reportFixture([explicitSb]));
          assert.include(sbMd, "#### Runnable repro snippets");
          assert.include(sbMd, protoSnippet.source);
        })
      )
  );

  it.live(
    "emits runnable SILENT_WEAKENING repro snippets in JSON and Markdown CLI output",
    () =>
      T.F.withTempDir("psw-repro-cli-", (dir) =>
        E.gen(function* () {
          const basePath = join(dir, "base.lean");
          const headPath = join(dir, "head.lean");
          fs.writeFileSync(basePath, "def ok (x : Nat) : Prop := x < 5\n");
          fs.writeFileSync(headPath, "def ok (x : Nat) : Prop := x < 6\n");

          const jsonRun = yield* runCli([
            basePath,
            headPath,
            "--json",
            "--gate",
          ]);
          assert.strictEqual(jsonRun.exitCode, 2);
          const report = yield* S.decodeEffect(
            S.fromJsonString(W.WitnessReport)
          )(jsonRun.output);
          const weakened = A.filter(
            report.findings,
            (f) => f.kind === "SILENT_WEAKENING" && f.witness !== undefined
          );
          assert.isTrue(weakened.length > 0);
          const snippet = expectValidSnippet(
            weakened[0]?.reproSnippet,
            "spec-drift"
          );

          const mdRun = yield* runCli([basePath, headPath, "--gate"]);
          assert.strictEqual(mdRun.exitCode, 2);
          assert.include(mdRun.output, "#### Runnable repro snippets");
          assert.include(mdRun.output, snippet.source);

          const exec = runNode(dir, "cli-repro.mjs", snippet.source);
          assert.notStrictEqual(exec.status, 0);
          assert.include(exec.stderr, "diverges at x = 5");
        })
      )
  );
});
