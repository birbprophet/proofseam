import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import * as PublicContract from "./contract.ts";
import {
  DISK_EXPECTED,
  DISK_FAULTS,
  hostPremiseOps,
  JSON_CASE_NAMES,
  JSON_CASES,
  RAW_VALID,
  RENT_FIXTURE,
  ReportSchema,
  SOURCE_FILES,
  VALID_INPUT,
  type JsonCase,
} from "./host-premise-witness-gate/fixtures.fake.ts";
import { runCli } from "./index.ts";

const { setupDiskFault } = hostPremiseOps;

it.effect(
  "gates host premise witnesses fail-closed via CLI and enforces strict UTF-8 and unlinked inputs",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const realTarget = path.join(dir, "real-valid.json");
        putFile(dir)("real-valid.json", RAW_VALID);
        const realNested = path.join(dir, "real-nested");
        fs.mkdirSync(realNested, { recursive: true });
        putFile(realNested)("valid.json", RAW_VALID);
        const linkedParent = path.join(dir, "linked-parent");
        fs.symlinkSync(realNested, linkedParent);
        const verdict = yield* exhaustive({
          axes: {
            name: JSON_CASE_NAMES,
            form: ["positional", "--input"],
            json: [false, true],
          } as const,
          prop: ({ name, form, json }) =>
            Effect.gen(function* () {
              const [fixture, exitCode, codes]: JsonCase = JSON_CASES[name];
              let file = path.join(dir, `${name}.json`);
              if (fixture._tag === "symlinkAncestor") {
                file = path.join(linkedParent, "valid.json");
              } else {
                fs.rmSync(file, { force: true });
                if (fixture._tag === "symlink") {
                  fs.symlinkSync(realTarget, file);
                } else if (fixture._tag === "bytes") {
                  fs.writeFileSync(file, fixture.raw);
                } else if (fixture._tag === "text") {
                  putFile(dir)(`${name}.json`, fixture.raw);
                }
              }
              const result = yield* runCli([
                "gate",
                "host-premise-witness",
                ...(form === "positional" ? [file] : [form, file]),
                ...(json ? ["--json"] : []),
              ]);
              assert.strictEqual(result.exitCode, exitCode, result.output);
              const report = yield* S.decodeEffect(ReportSchema)(result.output);
              assert.strictEqual(report.ok, exitCode === 0);
              const ioError = fixture._tag !== "text";
              assert.strictEqual(
                report.error?.code,
                ioError ? "io" : undefined
              );
              if (fixture._tag !== "text") {
                assert.isNull(report.verdict);
                return;
              }
              assert.deepStrictEqual(
                report.verdict,
                C.evaluateHostPremiseWitnessSeamJson(fixture.raw)
              );
              assert.sameMembers(
                Arr.dedupe(
                  Arr.map(report.verdict?.violations ?? [], (v) => v.code)
                ),
                [...codes],
                name
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const validFile = path.join(dir, "valid.json");
        const disallowed = yield* exhaustive({
          axes: {
            flag: [
              "--input",
              "--manifest",
              "--base-manifest",
              "--observed",
              "--known-violations",
              "--base-receipt",
              "--head-receipt",
            ],
          } as const,
          prop: ({ flag }) =>
            Effect.gen(function* () {
              const result = yield* Effect.result(
                runCli([
                  "gate",
                  "host-premise-witness",
                  validFile,
                  flag,
                  validFile,
                ])
              );
              assert.isTrue(Result.isFailure(result), flag);
              if (Result.isFailure(result))
                assert.strictEqual(result.failure.code, "usage");
            }),
        });
        assert.strictEqual(
          disallowed._tag,
          "Passed",
          JSON.stringify(disallowed)
        );
        const replaceRejected = yield* Effect.result(
          runCli(["gate", "host-premise-witness", validFile, "--replace", "x"])
        );
        assert.isTrue(Result.isFailure(replaceRejected));
        if (Result.isFailure(replaceRejected))
          assert.strictEqual(replaceRejected.failure.code, "usage");

        const help = yield* runCli(["gate", "--help"]);
        assert.include(
          help.output,
          "proofseam gate host-premise-witness [INPUT] [--input PATH] [--cwd DIR] [--json]"
        );
        const usage = yield* runCli(["help"]);
        assert.include(usage.output, "|host-premise-witness");
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  { timeout: 60_000 }
);

it.effect(
  "verifies declared Lean source theorem symbols on disk under --cwd with strict UTF-8 and symlink checks",
  () =>
    withConsumer((root) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { fault: DISK_FAULTS, positional: [false, true] },
          prop: ({ fault, positional }) =>
            Effect.gen(function* () {
              const work = fs.mkdtempSync(path.join(root, "disk-"));
              const realDir = path.join(work, "real");
              fs.mkdirSync(realDir, { recursive: true });
              for (const [rel, text] of Rec.toEntries(SOURCE_FILES))
                putFile(realDir)(rel, text);
              const inputPath = path.join(work, "input.json");
              putFile(work)(
                "input.json",
                fault === "malformedJson" ? "{" : RAW_VALID
              );
              const cwd = setupDiskFault(work, realDir, fault);
              const result = yield* runCli([
                "gate",
                "host-premise-witness",
                ...(positional ? [inputPath] : ["--input", inputPath]),
                "--cwd",
                cwd,
                "--json",
              ]);
              const [exitCode, codes] = DISK_EXPECTED[fault];
              assert.strictEqual(result.exitCode, exitCode, result.output);
              const report = yield* S.decodeEffect(ReportSchema)(result.output);
              assert.strictEqual(report.ok, exitCode === 0, fault);
              assert.isNull(report.error, fault);
              assert.isNotNull(report.verdict, fault);
              assert.sameMembers(
                Arr.dedupe(Arr.map(report.verdict.violations, (v) => v.code)),
                [...codes],
                fault
              );
              if (codes[0] === "invalid-input") {
                assert.isNull(report.verdict.sourcesDigest, fault);
              } else {
                assert.isNotNull(report.verdict.sourcesDigest, fault);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        assert.strictEqual(
          PublicContract.evaluateHostPremiseWitnessSeam,
          C.evaluateHostPremiseWitnessSeam
        );
        assert.strictEqual(
          PublicContract.evaluateHostPremiseWitnessSeamJson,
          C.evaluateHostPremiseWitnessSeamJson
        );
        assert.strictEqual(
          PublicContract.evaluateHostPremiseWitnessSeamWithSources,
          C.evaluateHostPremiseWitnessSeamWithSources
        );
        assert.strictEqual(
          PublicContract.refuseHostPremiseWitness,
          C.refuseHostPremiseWitness
        );
        const badA = { ...RENT_FIXTURE, snapshotHash: "bad" };
        const badB = { ...RENT_FIXTURE, fixtureId: "fx2", slotOrBlock: -1 };
        const rev1 = path.join(root, "rev1.json");
        const rev2 = path.join(root, "rev2.json");
        putFile(root)(
          "rev1.json",
          JSON.stringify({ ...VALID_INPUT, fixtures: [badA, badB] })
        );
        putFile(root)(
          "rev2.json",
          JSON.stringify({ ...VALID_INPUT, fixtures: [badB, badA] })
        );
        const out1 = yield* runCli([
          "gate",
          "host-premise-witness",
          rev1,
          "--json",
        ]);
        const out2 = yield* runCli([
          "gate",
          "host-premise-witness",
          rev2,
          "--json",
        ]);
        const rep1 = yield* S.decodeEffect(ReportSchema)(out1.output);
        const rep2 = yield* S.decodeEffect(ReportSchema)(out2.output);
        assert.strictEqual(out1.exitCode, 2);
        assert.strictEqual(out2.exitCode, 2);
        assert.strictEqual(
          rep1.verdict?.verdictDigest,
          rep2.verdict?.verdictDigest
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  { timeout: 60_000 }
);
