import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";

const CLEAN_TEST_SOURCE =
  'import { afterEach, expect, it, vi } from "vitest";\nit("ok", () => { vi.stubGlobal("fetch", () => null); expect(1).toBe(1); });\nafterEach(() => { vi.unstubAllGlobals(); vi.resetModules(); });\n';

const VALID_INPUT: C.TestReceiptIntegrityInput = {
  schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
  receiptId: "cli-receipt-1",
  parserPolicy: {
    minExecutedPassedTests: 1,
    minExecutedAssertions: 1,
    requireExecutedCountsOnPassed: true,
  },
  workerPool: {
    isolate: false,
    sharedWorker: true,
  },
  requiredFiles: ["src/a.test.ts"],
  files: [
    {
      filePath: "src/a.test.ts",
      status: "passed",
      totalTests: 2,
      passedTests: 2,
      failedTests: 0,
      skippedTests: 0,
      todoTests: 0,
      pendingTests: 0,
      executedAssertions: 3,
    },
  ],
  hygiene: [
    {
      filePath: "src/a.test.ts",
    },
  ],
};

const VALID_INLINE: C.TestReceiptIntegrityInput = {
  ...VALID_INPUT,
  hygiene: [
    {
      filePath: "src/a.test.ts",
      inlineSource: CLEAN_TEST_SOURCE,
    },
  ],
};

const RAW_VALID = JSON.stringify(VALID_INPUT);
const RAW_VALID_INLINE = JSON.stringify(VALID_INLINE);

const SKIPPED_ONLY_PASSED: C.TestReceiptIntegrityInput = {
  ...VALID_INLINE,
  files: [
    {
      filePath: "src/a.test.ts",
      status: "passed",
      totalTests: 2,
      passedTests: 0,
      failedTests: 0,
      skippedTests: 2,
      todoTests: 0,
      pendingTests: 0,
      executedAssertions: 0,
    },
  ],
};

const TODO_ONLY_PASSED: C.TestReceiptIntegrityInput = {
  ...VALID_INLINE,
  files: [
    {
      filePath: "src/a.test.ts",
      status: "passed",
      totalTests: 1,
      passedTests: 0,
      failedTests: 0,
      skippedTests: 0,
      todoTests: 1,
      pendingTests: 0,
      executedAssertions: 0,
    },
  ],
};

const ZERO_ASSERTIONS: C.TestReceiptIntegrityInput = {
  ...VALID_INLINE,
  files: [
    {
      filePath: "src/a.test.ts",
      status: "passed",
      totalTests: 1,
      passedTests: 1,
      failedTests: 0,
      skippedTests: 0,
      todoTests: 0,
      pendingTests: 0,
      executedAssertions: 0,
    },
  ],
};

const WEAK_POLICY: C.TestReceiptIntegrityInput = {
  ...VALID_INLINE,
  parserPolicy: {
    minExecutedPassedTests: 0,
    minExecutedAssertions: 0,
    requireExecutedCountsOnPassed: false,
  },
};

const MISSING_RESET: C.TestReceiptIntegrityInput = {
  ...VALID_INLINE,
  hygiene: [
    {
      filePath: "src/a.test.ts",
      inlineSource: 'globalThis.leak = 1; vi.mock("./x");\n',
    },
  ],
};

const DEAD_BRANCH_RESET: C.TestReceiptIntegrityInput = {
  ...VALID_INLINE,
  hygiene: [
    {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (false) { vi.resetModules(); vi.unstubAllGlobals(); } });\n',
    },
  ],
};

type InputFixture =
  | { readonly _tag: "text"; readonly raw: string }
  | { readonly _tag: "bytes"; readonly raw: Buffer }
  | { readonly _tag: "missing" }
  | { readonly _tag: "symlink" }
  | { readonly _tag: "symlinkAncestor" };

type JsonCase = readonly [
  fixture: InputFixture,
  exitCode: number,
  codes: ReadonlyArray<C.TestReceiptIntegrityViolationCode>,
];

const JSON_CASES = {
  valid: [{ _tag: "text", raw: RAW_VALID_INLINE }, 0, []],
  skippedOnlyPassed: [
    { _tag: "text", raw: JSON.stringify(SKIPPED_ONLY_PASSED) },
    2,
    [
      "skipped-only-passed-file",
      "insufficient-executed-assertions",
      "vacuous-receipt",
    ],
  ],
  todoOnlyPassed: [
    { _tag: "text", raw: JSON.stringify(TODO_ONLY_PASSED) },
    2,
    [
      "todo-only-passed-file",
      "insufficient-executed-assertions",
      "vacuous-receipt",
    ],
  ],
  zeroAssertions: [
    { _tag: "text", raw: JSON.stringify(ZERO_ASSERTIONS) },
    2,
    ["insufficient-executed-assertions", "vacuous-receipt"],
  ],
  weakPolicy: [
    { _tag: "text", raw: JSON.stringify(WEAK_POLICY) },
    2,
    ["weak-parser-policy"],
  ],
  missingReset: [
    { _tag: "text", raw: JSON.stringify(MISSING_RESET) },
    2,
    [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
      "missing-mock-restore-in-teardown",
    ],
  ],
  deadBranchReset: [
    { _tag: "text", raw: JSON.stringify(DEAD_BRANCH_RESET) },
    2,
    [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  ],
  duplicateKey: [
    {
      _tag: "text",
      raw: `{"receiptId":"dup",${Str.slice(1)(RAW_VALID_INLINE)}`,
    },
    2,
    ["invalid-input"],
  ],
  unknownKey: [
    { _tag: "text", raw: `{"accepted":true,${Str.slice(1)(RAW_VALID_INLINE)}` },
    2,
    ["invalid-input"],
  ],
  protoKey: [
    { _tag: "text", raw: `{"__proto__":{},${Str.slice(1)(RAW_VALID_INLINE)}` },
    2,
    ["invalid-input"],
  ],
  notJson: [{ _tag: "text", raw: "{" }, 2, ["invalid-input"]],
  invalidUtf8: [
    {
      _tag: "bytes",
      raw: Buffer.concat([Buffer.from(RAW_VALID_INLINE), Buffer.from([0xff])]),
    },
    1,
    [],
  ],
  symlinkInput: [{ _tag: "symlink" }, 1, []],
  symlinkInputAncestor: [{ _tag: "symlinkAncestor" }, 1, []],
  missingFile: [{ _tag: "missing" }, 1, []],
} satisfies Readonly<Record<string, JsonCase>>;

const JSON_CASE_NAMES = [
  "valid",
  "skippedOnlyPassed",
  "todoOnlyPassed",
  "zeroAssertions",
  "weakPolicy",
  "missingReset",
  "deadBranchReset",
  "duplicateKey",
  "unknownKey",
  "protoKey",
  "notJson",
  "invalidUtf8",
  "symlinkInput",
  "symlinkInputAncestor",
  "missingFile",
] as const satisfies ReadonlyArray<keyof typeof JSON_CASES>;

const ReportSchema = S.fromJsonString(
  S.Struct({
    gate: S.Literal("test-receipt-integrity"),
    ok: S.Boolean,
    verdict: S.NullOr(C.TestReceiptIntegrityVerdict),
    error: S.NullOr(S.Struct({ code: S.String })),
  })
);

it.effect(
  "gates test receipt integrity fail-closed via CLI and enforces strict UTF-8 and unlinked inputs",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const realTarget = path.join(dir, "real-valid.json");
        putFile(dir)("real-valid.json", RAW_VALID_INLINE);
        const realNested = path.join(dir, "real-nested");
        fs.mkdirSync(realNested, { recursive: true });
        putFile(realNested)("valid.json", RAW_VALID_INLINE);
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
                "test-receipt-integrity",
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
                C.evaluateTestReceiptIntegritySeamJson(fixture.raw)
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
                  "test-receipt-integrity",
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

        const help = yield* runCli(["gate", "--help"]);
        assert.include(
          help.output,
          "proofseam gate test-receipt-integrity [INPUT] [--input PATH] [--cwd DIR] [--json]"
        );
        const usage = yield* runCli(["help"]);
        assert.include(usage.output, "|test-receipt-integrity");
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

const DISK_FAULTS = [
  "valid",
  "validScanReceiptFiles",
  "scanReceiptFilesAltSourceLeakingActual",
  "missingSource",
  "unresetMutation",
  "commentOnlyReset",
  "deadBranchReset",
  "sourceContentMismatch",
  "symlinkSource",
  "symlinkSourceAncestor",
  "invalidUtf8Source",
  "oversizedSource",
  "oversizedInvalidUtf8Source",
  "symlinkCwd",
  "symlinkCwdAncestor",
  "malformedJson",
] as const;

const DISK_EXPECTED: Readonly<
  Record<
    (typeof DISK_FAULTS)[number],
    readonly [number, ReadonlyArray<C.TestReceiptIntegrityViolationCode>]
  >
> = {
  valid: [0, []],
  validScanReceiptFiles: [0, []],
  scanReceiptFilesAltSourceLeakingActual: [
    2,
    ["missing-module-reset-in-teardown", "missing-global-restore-in-teardown"],
  ],
  missingSource: [2, ["unresolved-source"]],
  unresetMutation: [
    2,
    ["missing-module-reset-in-teardown", "missing-global-restore-in-teardown"],
  ],
  commentOnlyReset: [
    2,
    ["missing-module-reset-in-teardown", "missing-global-restore-in-teardown"],
  ],
  deadBranchReset: [
    2,
    [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  ],
  sourceContentMismatch: [2, ["source-content-mismatch"]],
  symlinkSource: [2, ["unresolved-source"]],
  symlinkSourceAncestor: [2, ["unresolved-source"]],
  invalidUtf8Source: [2, ["unresolved-source"]],
  oversizedSource: [2, ["invalid-input"]],
  oversizedInvalidUtf8Source: [2, ["invalid-input"]],
  symlinkCwd: [2, ["invalid-input"]],
  symlinkCwdAncestor: [2, ["invalid-input"]],
  malformedJson: [2, ["invalid-input"]],
};

it.effect(
  "scans test source files on disk under --cwd with strict UTF-8 and symlink checks",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { fault: DISK_FAULTS },
          prop: ({ fault }) =>
            Effect.gen(function* () {
              const caseDir = path.join(dir, fault);
              const repo = path.join(caseDir, "repo");
              fs.mkdirSync(repo, { recursive: true });
              putFile(repo)("src/a.test.ts", CLEAN_TEST_SOURCE);
              let cwd = repo;
              let raw = RAW_VALID;
              if (fault === "validScanReceiptFiles") {
                raw = JSON.stringify({
                  ...VALID_INPUT,
                  hygiene: undefined,
                  scanReceiptFiles: true,
                });
              } else if (fault === "scanReceiptFilesAltSourceLeakingActual") {
                putFile(repo)("src/b.ts", "export const clean = 1;\n");
                putFile(repo)("src/a.test.ts", "globalThis.leak = 1;\n");
                raw = JSON.stringify({
                  ...VALID_INPUT,
                  scanReceiptFiles: true,
                  hygiene: [
                    { filePath: "src/a.test.ts", sourcePath: "src/b.ts" },
                  ],
                });
              } else if (fault === "missingSource") {
                fs.rmSync(path.join(repo, "src/a.test.ts"));
              } else if (fault === "unresetMutation") {
                putFile(repo)("src/a.test.ts", "globalThis.leak = 1;\n");
              } else if (fault === "commentOnlyReset") {
                putFile(repo)(
                  "src/a.test.ts",
                  'vi.stubGlobal("fetch", fn);\nafterEach(() => { /* vi.resetModules(); vi.unstubAllGlobals(); */ });\n'
                );
              } else if (fault === "deadBranchReset") {
                putFile(repo)(
                  "src/a.test.ts",
                  'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (false) { vi.resetModules(); vi.unstubAllGlobals(); } });\n'
                );
              } else if (fault === "sourceContentMismatch") {
                raw = RAW_VALID_INLINE;
                putFile(repo)("src/a.test.ts", "globalThis.tampered = 1;\n");
              } else if (fault === "symlinkSource") {
                const outside = path.join(caseDir, "outside.test.ts");
                fs.writeFileSync(outside, CLEAN_TEST_SOURCE);
                fs.rmSync(path.join(repo, "src/a.test.ts"));
                fs.symlinkSync(outside, path.join(repo, "src/a.test.ts"));
              } else if (fault === "symlinkSourceAncestor") {
                const realSrc = path.join(caseDir, "real-src");
                fs.mkdirSync(realSrc, { recursive: true });
                putFile(realSrc)("a.test.ts", CLEAN_TEST_SOURCE);
                fs.rmSync(path.join(repo, "src"), { recursive: true });
                fs.symlinkSync(realSrc, path.join(repo, "src"));
              } else if (fault === "invalidUtf8Source") {
                fs.writeFileSync(
                  path.join(repo, "src/a.test.ts"),
                  Buffer.concat([
                    Buffer.from(CLEAN_TEST_SOURCE),
                    Buffer.from([0xff]),
                  ])
                );
              } else if (fault === "oversizedSource") {
                const target = path.join(repo, "src/a.test.ts");
                fs.truncateSync(
                  target,
                  C.MAX_TEST_RECEIPT_SOURCE_CHARS * 4 + 1
                );
              } else if (fault === "oversizedInvalidUtf8Source") {
                const target = path.join(repo, "src/a.test.ts");
                fs.writeFileSync(target, Buffer.from([0xff]));
                fs.truncateSync(
                  target,
                  C.MAX_TEST_RECEIPT_SOURCE_CHARS * 4 + 1
                );
              } else if (fault === "symlinkCwd") {
                cwd = path.join(caseDir, "repo-link");
                fs.symlinkSync(repo, cwd);
              } else if (fault === "symlinkCwdAncestor") {
                const realParent = path.join(caseDir, "real-parent");
                const nestedRepo = path.join(realParent, "repo");
                fs.mkdirSync(nestedRepo, { recursive: true });
                putFile(nestedRepo)("src/a.test.ts", CLEAN_TEST_SOURCE);
                const linkedParent = path.join(caseDir, "linked-parent");
                fs.symlinkSync(realParent, linkedParent);
                cwd = path.join(linkedParent, "repo");
              } else if (fault === "malformedJson") {
                raw = "{";
              }
              const inputFile = path.join(caseDir, "input.json");
              putFile(caseDir)("input.json", raw);
              const result = yield* runCli([
                "gate",
                "test-receipt-integrity",
                inputFile,
                "--cwd",
                cwd,
                "--json",
              ]);
              const [expectedExit, expectedCodes] = DISK_EXPECTED[fault];
              assert.strictEqual(
                result.exitCode,
                expectedExit,
                `${fault}: ${result.output}`
              );
              const report = yield* S.decodeEffect(ReportSchema)(result.output);
              assert.strictEqual(report.ok, expectedExit === 0, fault);
              assert.sameMembers(
                Arr.dedupe(
                  Arr.map(report.verdict?.violations ?? [], (v) => v.code)
                ),
                [...expectedCodes],
                fault
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const noCwdScanFile = path.join(dir, "no-cwd-scan.json");
        putFile(dir)(
          "no-cwd-scan.json",
          JSON.stringify({
            ...VALID_INPUT,
            hygiene: undefined,
            scanReceiptFiles: true,
          })
        );
        const noCwdRes = yield* runCli([
          "gate",
          "test-receipt-integrity",
          noCwdScanFile,
          "--json",
        ]);
        assert.strictEqual(noCwdRes.exitCode, 2, noCwdRes.output);
        const noCwdRep = yield* S.decodeEffect(ReportSchema)(noCwdRes.output);
        assert.isFalse(noCwdRep.ok);
        assert.sameMembers(
          Arr.dedupe(
            Arr.map(noCwdRep.verdict?.violations ?? [], (v) => v.code)
          ),
          ["unresolved-source"]
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
