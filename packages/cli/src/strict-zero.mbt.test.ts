import fs from "node:fs";
import { syncBuiltinESMExports } from "node:module";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { describe, expect, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Schema from "effect/Schema";
import type * as AST from "effect/SchemaAST";
import * as T from "effect/String";

import { main, runCli } from "./index.ts";
import {
  DEFAULT_BASELINE_FILE,
  strictConfigRefusals,
  verifyStrictZeroAnalysisResult,
} from "./strict-zero.ts";

const parseOkJson = Schema.decodeUnknownSync(
  Schema.fromJsonString(Schema.Struct({ ok: Schema.Boolean }))
);

const makeTempDir = (prefix: string) =>
  fs.mkdtempSync(path.join(os.tmpdir(), prefix));

const writeText = (root: string, rel: string, content: string) => {
  const full = path.join(root, rel);
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, content, "utf8");
  return full;
};

const runCliRaw = (args: ReadonlyArray<string>) =>
  E.runPromiseExit(runCli(args).pipe(E.provide(NodeServices.layer)));

const captureMain = async (args: ReadonlyArray<string>) => {
  const out: Array<string> = [];
  const err: Array<string> = [];
  const origOut = process.stdout.write.bind(process.stdout);
  const origErr = process.stderr.write.bind(process.stderr);
  process.stdout.write = (chunk: string | Uint8Array) => {
    out.push(String(chunk));
    return true;
  };
  process.stderr.write = (chunk: string | Uint8Array) => {
    err.push(String(chunk));
    return true;
  };
  try {
    const code = await main(args);
    return { code, stdout: A.join(out, ""), stderr: A.join(err, "") };
  } finally {
    process.stdout.write = origOut;
    process.stderr.write = origErr;
  }
};

const cleanConfig = JSON.stringify({
  version: 1,
  mode: "gate",
  witness: {},
});

const checkInvalidBaseline = (
  ...results: ReadonlyArray<Awaited<ReturnType<typeof captureMain>>>
) => {
  for (const res of results) {
    expect(res.code).toBe(1);
    expect(res.stderr).toContain("path escapes repo root");
    expect(res.stdout).toBe("");
  }
};
const commands = [["analyze"], ["check"], ["witness", "analyze"]];
const gate = { version: 1, mode: "gate", witness: {} };
const configSchema = Schema.Struct({
  ...C.ProofseamConfig.fields,
  coverage: W.CoverageConfig,
});
const schemaKeys = (root: AST.AST = configSchema.ast) => {
  const active = new Set<AST.AST>();
  const keys = new Set<string>();
  const walk = (ast: AST.AST, prefix: string) => {
    expect(active.has(ast), "recursive configuration schema").toBe(false);
    active.add(ast);
    for (const link of ast.encoding ?? []) walk(link.to, prefix);
    if (ast._tag === "Suspend") walk(ast.thunk(), prefix);
    else if (ast._tag === "Objects") {
      for (const field of ast.propertySignatures) {
        const name =
          prefix === ""
            ? String(field.name)
            : `${prefix}.${String(field.name)}`;
        keys.add(name);
        walk(field.type, name);
      }
      for (const entry of ast.indexSignatures) walk(entry.type, `${prefix}.*`);
    } else if (ast._tag === "Arrays") {
      for (const item of [...ast.elements, ...ast.rest])
        walk(item, `${prefix}[]`);
    } else if (ast._tag === "Union") {
      for (const member of ast.types) walk(member, prefix);
    } else checkLeaf(ast);
    active.delete(ast);
  };
  const checkLeaf = (ast: AST.AST) =>
    expect([
      "Literal",
      "String",
      "Boolean",
      "Number",
      "Null",
      "Undefined",
      "Never",
    ]).toContain(ast._tag);
  walk(root, "");
  return keys;
};

type Pair = readonly [unknown, unknown];
const boundary = { include: ["src/**"] };
const crate = { path: "crates/a" };
const dep = { name: "libm", exactVersion: "=0.2.16" };
const binding = {
  moduleName: "Example",
  target: "Example",
  theorem: "proof",
  entry: "main",
  seed: 1,
  artifactPath: "a.json",
};
const diff = { seam: "x", refTrace: "r", portTrace: "p" };
const audit = { manifest: "a" };
const lock = { manifest: "l" };
const seam = { id: "a", file: "src/pure.ts" };
const input = { kind: "boundary", input: "a" };
const variants = {
  version: [1, 0],
  mode: ["gate", "advisory"],
  witness: [{}, { exclude: ["src/**"] }],
  "witness.specRoots": [["specs"], ["unused"]],
  "witness.baseline": [DEFAULT_BASELINE_FILE, "custom.json"],
  "witness.immutability": [true, false],
  "witness.theorems": [["proof"], []],
  "witness.include": [["**"], ["other/**"]],
  "witness.exclude": [["unused"], ["src/**"]],
  "witness.mathPaths": [["src/**"], ["src/*.rs"]],
  "witness.governedConfigModules": [[], ["config"]],
  "witness.liveStateCalls": [[], ["oracle"]],
  realize: [{ crates: [crate] }, { crates: [] }],
  "realize.check": ["verify", "audit"],
  "realize.crates": [[crate], []],
  "realize.crates[].path": ["crates/a", "other"],
  "realize.crates[].workspace": ["workspace", "other"],
  "realize.crates[].request": ["request", "other"],
  "realize.crates[].maxFileBytes": [1024, 1],
  "realize.crates[].trimWorkspace": [false, true],
  "realize.crates[].excludeCfgTest": [false, true],
  "realize.crates[].allowedFeatures": [[], ["foo"]],
  "realize.crates[].allowedCrateTypes": [[], ["cdylib"]],
  "realize.crates[].allowedNoStdDeps": [[], [dep]],
  "realize.crates[].allowedNoStdDeps[].name": ["libm", "other"],
  "realize.crates[].allowedNoStdDeps[].exactVersion": ["=0.2.16", "=1.0.0"],
  "realize.toolchainPins": [{ charonCommit: "a" }, {}],
  "realize.toolchainPins.charonCommit": ["a", "b"],
  "realize.toolchainPins.aeneasVersion": ["1", "2"],
  verifier: [{}, { checkEmitters: false }],
  "verifier.leanRoots": [["lean"], ["unused"]],
  "verifier.checkEmitters": [true, false],
  "verifier.assayTargets": [["Example"], ["Other"]],
  "verifier.assaySamples": [1000, 1],
  "verifier.antiTheater": [[binding], [{ ...binding, seed: 0 }]],
  "verifier.antiTheater[].moduleName": ["Example", "Other"],
  "verifier.antiTheater[].target": ["Example", "Other"],
  "verifier.antiTheater[].theorem": ["proof", "other"],
  "verifier.antiTheater[].entry": ["main", "other"],
  "verifier.antiTheater[].seed": [1, 0],
  "verifier.antiTheater[].artifactPath": ["a", "b"],
  gates: [[input], [{ ...input, input: "other" }]],
  "gates[].kind": ["boundary", "seam-manifest"],
  "gates[].input": ["a", "b"],
  "gates[].manifest": ["a", "b"],
  "gates[].baseManifest": ["base", "other"],
  contractLocks: [[lock], [{ manifest: "other" }]],
  "contractLocks[].manifest": ["a", "b"],
  "contractLocks[].baseManifest": ["base", "other"],
  "contractLocks[].observed": ["a", "b"],
  traceChecks: [{ diffs: [diff] }, { audits: [audit] }],
  "traceChecks.diffs": [[diff], [{ ...diff, tolerance: "abs:1" }]],
  "traceChecks.diffs[].seam": ["x", "other"],
  "traceChecks.diffs[].refTrace": ["r", "p"],
  "traceChecks.diffs[].portTrace": ["p", "r"],
  "traceChecks.diffs[].refCmd": ["reference", "port"],
  "traceChecks.diffs[].portCmd": ["port", "reference"],
  "traceChecks.diffs[].refEntry": ["r", "p"],
  "traceChecks.diffs[].portEntry": ["p", "r"],
  "traceChecks.diffs[].negativeControlTrace": ["control", "p"],
  "traceChecks.diffs[].negativeControlCmd": ["control", "port"],
  "traceChecks.diffs[].negativeControlEntry": ["control", "p"],
  "traceChecks.diffs[].tolerance": ["exact", "abs:1"],
  "traceChecks.diffs[].float32": [false, true],
  "traceChecks.diffs[].fieldTolerance": [{ x: "exact" }, { x: "abs:1" }],
  "traceChecks.diffs[].minTicks": [100, 1],
  "traceChecks.diffs[].maxTicks": [100, 1],
  "traceChecks.diffs[].seed": [1, 0],
  "traceChecks.diffs[].timeoutMs": [1000, 1],
  "traceChecks.diffs[].auditTimeoutMs": [1000, 1],
  "traceChecks.diffs[].requireStateRevisit": [true, false],
  "traceChecks.diffs[].outReceipt": ["receipt", "other"],
  "traceChecks.diffs[].outVector": ["vector", "other"],
  "traceChecks.audits": [[audit], [{ manifest: "other" }]],
  "traceChecks.audits[].manifest": ["a", "b"],
  "traceChecks.audits[].receipts": [["a", "b"], ["b"]],
  "traceChecks.audits[].auditTimeoutMs": [1000, 1],
  coverage: [
    { boundaries: { core: boundary } },
    { boundaries: { core: { ...boundary, allowEmptyFiles: true } } },
  ],
  "coverage.boundaries": [
    { core: boundary },
    { core: { include: ["other/**"] } },
  ],
  "coverage.boundaries.*.include": [["src/**"], ["other/**"]],
  "coverage.boundaries.*.exclude": [["other/**"], ["src/**"]],
  "coverage.boundaries.*.symbolPatterns": [[".*"], ["^__never_match__$"]],
  "coverage.boundaries.*.exportKinds": [
    ["ts_const", "ts_function"],
    ["ts_type"],
  ],
  "coverage.boundaries.*.minSeams": [2, 1],
  "coverage.boundaries.*.requiredSeamKinds": [["proof", "test"], ["test"]],
  "coverage.boundaries.*.allowEmptyFiles": [false, true],
  "coverage.boundaries.*.allowEmptySymbols": [false, true],
  "coverage.boundaries.*.seamMatch": ["symbol-only", "file-or-symbol"],
  "coverage.seams": [[seam], []],
  "coverage.seams[].id": ["a", "b"],
  "coverage.seams[].kind": ["proof", "test"],
  "coverage.seams[].boundary": ["core", "other"],
  "coverage.seams[].file": ["src/pure.ts", "other.ts"],
  "coverage.seams[].symbol": ["x", "other"],
  "coverage.specsPath": ["specs.json", "other"],
  "coverage.seamManifestPath": ["manifest", "other"],
} satisfies Record<string, Pair>;

const buildCase = (key: string, value: unknown) => {
  const defaults = new Map<string, Record<string, unknown>>(
    Rec.toEntries({
      coverage: { boundaries: { core: boundary } },
      "coverage.boundaries.*": boundary,
      realize: { crates: [crate] },
      "realize.crates[]": crate,
      "realize.crates[].allowedNoStdDeps[]": dep,
      "coverage.seams[]": seam,
      "verifier.antiTheater[]": binding,
      "gates[]": input,
      "contractLocks[]": lock,
      "traceChecks.diffs[]": diff,
      "traceChecks.audits[]": audit,
    })
  );
  if (key === "realize.check" && value === "verify")
    defaults.set("realize", { crates: [{ ...crate, request: "request" }] });
  if (
    key === "realize.crates[].workspace" ||
    key === "realize.crates[].request"
  ) {
    defaults.set("realize", { check: "verify" });
    defaults.set("realize.crates[]", { ...crate, request: "request" });
  }
  if (
    key === "gates[].manifest" ||
    key === "gates[].baseManifest" ||
    value === "seam-manifest"
  )
    defaults.set("gates[]", { kind: "seam-manifest", manifest: "a" });
  if (key === "traceChecks.diffs[].float32")
    defaults.set("traceChecks.diffs[]", { ...diff, tolerance: "ulp:1" });
  if (key === "traceChecks.diffs[].refCmd")
    defaults.set("traceChecks.diffs[]", { seam: "x", portTrace: "p" });
  if (key === "traceChecks.diffs[].portCmd")
    defaults.set("traceChecks.diffs[]", { seam: "x", refTrace: "r" });
  if (key === "traceChecks.diffs[].negativeControlEntry")
    defaults.set("traceChecks.diffs[]", {
      ...diff,
      negativeControlTrace: "control",
    });
  const parts = T.split(".")(key);
  let result = value;
  while (parts.length > 0) {
    const item = parts.pop() ?? "";
    const field = item === "*" ? "core" : T.replace("[]", "")(item);
    result = {
      ...(parts.length === 0 ? gate : defaults.get(A.join(parts, "."))),
      [field]: T.endsWith("[]")(item) ? [result] : result,
    };
  }
  return result;
};

const additions = new Map<string, string>([
  ["witness.mathPaths", "formula"],
  ...A.map(
    ["realize", "realize.crates", "realize.crates[].path"],
    (k) => [k, "realize"] as const
  ),
  ...A.map(
    [
      "verifier",
      "verifier.checkEmitters",
      "verifier.antiTheater",
      ...A.map(Rec.keys(binding), (k) => `verifier.antiTheater[].${k}`),
    ],
    (k) => [k, "verifier"] as const
  ),
  ...A.map(
    [
      "traceChecks",
      "traceChecks.diffs",
      "traceChecks.diffs[].seam",
      "traceChecks.diffs[].refTrace",
      "traceChecks.diffs[].portTrace",
      "traceChecks.diffs[].tolerance",
    ],
    (k) => [k, "trace-diff"] as const
  ),
  ...A.map(
    [
      "coverage",
      "coverage.boundaries",
      "coverage.boundaries.*.include",
      "coverage.boundaries.*.minSeams",
      "coverage.boundaries.*.requiredSeamKinds",
    ],
    (k) => [k, "coverage"] as const
  ),
]);
const acceptedPair = (key: string, i: number) =>
  additions.has(key) &&
  (i === 0 ||
    !A.contains(
      [
        "realize",
        "realize.crates",
        "verifier",
        "verifier.checkEmitters",
        "traceChecks",
        "traceChecks.diffs[].refTrace",
        "traceChecks.diffs[].portTrace",
        "traceChecks.diffs",
        "traceChecks.diffs[].tolerance",
        "coverage",
      ],
      key
    ));
const finding = Schema.Struct({
  file: Schema.String,
  code: Schema.String,
  line: Schema.optionalKey(Schema.Number),
});
const scan = Schema.Struct({
  scannedFiles: Schema.Number,
  findings: Schema.Array(finding),
});
const decodeEvidence = Schema.decodeSync(
  Schema.fromJsonString(
    Schema.Struct({
      configDigest: C.Sha256Digest,
      configMode: Schema.Literal("gate"),
      tiers: Schema.Array(
        Schema.Struct({
          tier: Schema.String,
          ok: Schema.Boolean,
          report: Schema.optionalKey(Schema.Unknown),
        })
      ),
      formula: Schema.optionalKey(scan),
      coverage: Schema.optionalKey(W.CoverageReport),
      checks: Schema.optionalKey(
        Schema.Array(Schema.Struct({ kind: Schema.String, ok: Schema.Boolean }))
      ),
    })
  )
);
const witnessScan = (record: ReturnType<typeof decodeEvidence>) => {
  const [w] = A.filter(record.tiers, (t) => t.tier === "witness");
  expect(w).toBeDefined();
  const result = Schema.decodeUnknownSync(scan)(w?.report);
  expect(result.scannedFiles).toBeGreaterThan(0);
  return result;
};
const runPairSide = async (dir: string, cfg: unknown) => {
  const contents = JSON.stringify(cfg);
  writeText(dir, "proofseam.json", contents);
  const res = await captureMain([
    "check",
    "--strict-zero",
    "--json",
    "--cwd",
    dir,
  ]);
  expect(res.code, contents + res.stderr).toBe(2);
  const report = decodeEvidence(res.stdout);
  expect(report.configDigest).toBe(C.sha256Digest(contents));
  return report;
};

const checkAdditionalEvidence = (output: string) => {
  const report = decodeEvidence(output);
  expect(report.coverage?.scannedFiles).toBeGreaterThan(0);
  expect(report.tiers).toContainEqual(
    expect.objectContaining({ tier: "realize", ok: false })
  );
  expect(output).toContain("crates/a");
};
const pairs = new Map<string, Pair>(Rec.toEntries(variants));

const expectPolicyRefusal = async (dir: string, reason: string) => {
  for (const format of [[], ["--json"]]) {
    const result = await captureMain([
      "check",
      "--strict-zero",
      "--cwd",
      dir,
      ...format,
    ]);
    expect(result.code, result.stderr + result.stdout).toBe(2);
    expect(result.stdout).toContain(reason);
    if (format.length === 0) continue;
    const refusal = Schema.decodeSync(
      Schema.fromJsonString(
        Schema.Struct({
          ok: Schema.Boolean,
          ran: Schema.Array(Schema.String),
          tiers: Schema.Array(Schema.Unknown),
          refusals: Schema.Array(Schema.String),
        })
      )
    )(result.stdout);
    expect(refusal).toMatchObject({ ok: false, ran: [], tiers: [] });
    expect(refusal.refusals).toContainEqual(expect.stringContaining(reason));
  }
};

describe("strict-zero CLI mode", () => {
  it("refuses external policy files before running any tier in both formats", async () => {
    const dir = makeTempDir("ps-policy-input-");
    try {
      writeText(
        dir,
        "src/ext.ts",
        'import { foo } from "unverified-pkg"; export const y = foo();'
      );
      writeText(
        dir,
        "src/float.ts",
        "export const fee = (x: number) => x * 0.003;"
      );
      writeText(dir, "sub/pure.ts", "export const x = 1;");
      const manifest = "policy.json";
      const cases = [
        {
          settings: { gates: [{ kind: "boundary", input: manifest }] },
          reason: "Boundary inputs",
          policies: [
            { seamDependencies: { require: false } },
            { seamDependencies: { require: true, allow: ["unverified-pkg"] } },
            {
              cwd: "sub",
              roots: ["pure.ts"],
              seamDependencies: { require: true },
            },
          ],
        },
        {
          settings: { gates: [{ kind: "seam-manifest", manifest }] },
          reason: "Seam manifests",
          policies: [
            { openObligations: [{ id: "no-parity", reason: "deferred" }] },
            { anchor: { _tag: "bootstrap", reason: "initial" } },
            { replacements: ["previous"] },
          ],
        },
        {
          settings: { contractLocks: [{ manifest }] },
          reason: "Workflow locks",
          policies: [
            { allowContinueOnError: true },
            { permissions: "write-all" },
            { if: "github.event_name == 'never'" },
            { allowedLocalActions: true },
          ],
        },
        {
          settings: { traceChecks: { audits: [{ manifest }] } },
          reason: "Trace audit manifests",
          policies: [{ seams: [{ tolerance: "abs:1" }] }],
        },
      ];
      for (const { settings, reason, policies } of cases) {
        writeText(
          dir,
          "proofseam.json",
          JSON.stringify({ ...gate, ...settings })
        );
        for (const policy of [...policies, { future: true }, {}]) {
          writeText(dir, manifest, JSON.stringify(policy));
          await expectPolicyRefusal(dir, reason);
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
  it("refuses repeated crate paths and identical trace files in both formats", async () => {
    const dir = makeTempDir("ps-inputs-");
    try {
      writeText(dir, "src/pure.ts", "export const x = 1;");
      const refTrace = "r.jsonl";
      const file = writeText(dir, refTrace, '{"tick":0}\n');
      fs.linkSync(file, path.join(dir, "alias.jsonl"));
      const setTrace = (portTrace: string) =>
        writeText(
          dir,
          "proofseam.json",
          JSON.stringify({
            ...gate,
            traceChecks: { diffs: [{ seam: "x", refTrace, portTrace }] },
          })
        );
      for (const portTrace of [refTrace, "alias.jsonl"]) {
        setTrace(portTrace);
        await expectPolicyRefusal(dir, "Use distinct");
      }
      setTrace("./r.jsonl");
      for (const flags of [[], ["--json"]]) {
        const res = await captureMain([
          "check",
          "--strict-zero",
          "--cwd",
          dir,
          ...flags,
        ]);
        expect(res.code).toBe(1);
        expect(res.stderr).toContain("Invalid config");
      }
      for (const name of [crate.path, "./crates/a"]) {
        writeText(
          dir,
          "proofseam.json",
          JSON.stringify({
            ...gate,
            realize: { crates: [crate, { path: name }] },
          })
        );
        await expectPolicyRefusal(dir, "duplicate realize.crates");
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
  it("rejects CLI policy overrides and reports the configuration once", async () => {
    const dir = makeTempDir("ps-flags-");
    try {
      writeText(dir, "src/pure.ts", "export const x = 1;");
      const base = ["check", "--strict-zero", "--cwd", dir];
      writeText(
        dir,
        "proofseam.json",
        JSON.stringify({ ...gate, verifier: { checkEmitters: true } })
      );
      for (const [flag, value] of [
        ["--assay-samples", "1"],
        ["--assay", "Example"],
        ["--audit-timeout-ms", "1000"],
      ] as const)
        for (const args of [[flag, value], [`${flag}=${value}`]])
          for (const format of [[], ["--json"]]) {
            const result = await captureMain([...base, ...args, ...format]);
            expect(result.code).toBe(1);
            expect(result.stderr).toContain(
              `--strict-zero cannot be combined with ${flag}`
            );
          }
      for (const witness of [{}, { mathPaths: ["src/*.ts"] }]) {
        const contents = JSON.stringify({ ...gate, witness });
        writeText(dir, "proofseam.json", contents);
        const result = await captureMain(base);
        expect(result.code, result.stderr + result.stdout).toBe(0);
        expect(
          A.filter(T.split("\n")(result.stdout), (line) =>
            T.startsWith("Config:")(line)
          )
        ).toEqual([`Config: gate ${C.sha256Digest(contents)}`]);
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
  it("retains generated findings and executes each admitted check", async () => {
    const dir = makeTempDir("ps-add-");
    try {
      for (const n of [1, 2]) {
        for (let i = 0; i < n; i += 1)
          writeText(
            dir,
            `src/f${String(i)}.ts`,
            "export const now = Date.now();\nexport const fee = (x: number) => x * 0.003;"
          );
        const before = await runPairSide(dir, { version: 1, mode: "gate" });
        const original = witnessScan(before);
        expect(original.findings.length).toBeGreaterThanOrEqual(n);
        for (const key of [
          "gates",
          "gates[].kind",
          "gates[].input",
          "gates[].manifest",
          "contractLocks",
          "contractLocks[].manifest",
          "traceChecks.audits",
          "traceChecks.audits[].manifest",
        ]) {
          const pair = pairs.get(key);
          expect(pair, key).toBeDefined();
          for (const value of pair ?? []) {
            writeText(
              dir,
              "proofseam.json",
              JSON.stringify(buildCase(key, value))
            );
            await expectPolicyRefusal(dir, T.replaceAll("[]", "[0]")(key));
          }
        }
        for (const [key, kind] of [
          ["witness", "witness"] as const,
          ...additions,
        ]) {
          const pair = pairs.get(key);
          expect(pair, key).toBeDefined();
          const value = pair?.[0];
          const after = await runPairSide(dir, buildCase(key, value));
          const actual = witnessScan(after);
          expect(actual.findings, key).toEqual(
            expect.arrayContaining([...original.findings])
          );
          expect(actual.scannedFiles, key).toBeGreaterThanOrEqual(
            original.scannedFiles
          );
          const evidence = [
            ...A.map(after.tiers, (t) => t.tier),
            ...A.map(after.checks ?? [], (c) => c.kind),
          ];
          if (
            after.coverage !== undefined &&
            after.coverage.boundaries.length > 0
          )
            evidence.push("coverage");
          if (
            after.formula !== undefined &&
            A.some(
              after.formula.findings,
              (f) => f.code === "PROOFSEAM_MAGIC_CONSTANT"
            )
          )
            evidence.push("formula");
          expect(
            A.some(evidence, (s) => T.startsWith(kind)(s)),
            key
          ).toBe(true);
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
  it("reports the exact snapshot and uses it after the file changes", async () => {
    const dir = makeTempDir("ps-snapshot-");
    const stat = fs.lstatSync;
    try {
      writeText(
        dir,
        "src/pure.ts",
        "export const fee = (x: number) => x * 0.003;"
      );
      for (const cmd of commands) {
        const witness = cmd[0] === "witness";
        const audit =
          cmd[0] === "check"
            ? {
                realize: { crates: [crate] },
                coverage: { boundaries: { core: boundary } },
              }
            : {};
        const cfg = witness
          ? gate
          : { ...gate, ...audit, witness: { mathPaths: ["src/*.ts"] } };
        const contents = JSON.stringify(cfg, null, 2);
        const file = writeText(dir, "proofseam.json", contents);
        let changed = false;
        fs.lstatSync = new Proxy(stat, {
          apply(target, _self, args: Parameters<typeof fs.lstatSync>) {
            if (!changed && args[0] === path.join(dir, DEFAULT_BASELINE_FILE)) {
              changed = true;
              fs.writeFileSync(
                file,
                JSON.stringify({ ...gate, mode: "advisory" })
              );
            }
            return target(...args);
          },
        });
        syncBuiltinESMExports();
        const res = await captureMain([
          ...cmd,
          "--strict-zero",
          "--json",
          "--cwd",
          dir,
        ]);
        fs.lstatSync = stat;
        syncBuiltinESMExports();
        expect(changed).toBe(true);
        if (cmd[0] === "check") checkAdditionalEvidence(res.stdout);
        expect(res.code, res.stderr).toBe(witness ? 0 : 2);
        expect(res.stdout).toContain(C.sha256Digest(contents));
        expect(res.stdout).toContain('"configMode":"gate"');
        expect(T.includes("PROOFSEAM_MAGIC_CONSTANT")(res.stdout)).toBe(
          !witness
        );
      }
    } finally {
      fs.lstatSync = stat;
      syncBuiltinESMExports();
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
  it("prioritizes directory and schema errors over policy refusals", async () => {
    const dir = makeTempDir("ps-invalid-");
    try {
      const outside = { baseline: "../out.json" };
      const file = writeText(dir, "src/pure.ts", "export const x = 1;");
      for (const cmd of commands)
        for (const flags of [[], ["--json"]]) {
          for (const target of [path.join(dir, "missing"), "-weird", file]) {
            const res = await captureMain([
              ...cmd,
              "--strict-zero",
              `--cwd=${target}`,
              ...flags,
            ]);
            expect(res.code).toBe(1);
            expect(res.stderr).toContain(
              `Not a directory: ${path.resolve(target)}`
            );
          }
          for (const config of [
            { ...gate, version: 999, witness: outside },
            { ...gate, witness: { ...outside, exlude: ["src/**"] } },
            { ...gate, mode: "ADVISORY", witness: outside },
            { ...gate, witness: { baseline: "sub/../../out.json" } },
            { ...gate, witness: { baseline: "" } },
          ]) {
            writeText(dir, "proofseam.json", JSON.stringify(config));
            const res = await captureMain([
              ...cmd,
              "--strict-zero",
              "--cwd",
              dir,
              ...flags,
            ]);
            expect(res.code).toBe(1);
            expect(res.stderr).toContain("Invalid config");
          }
        }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("classifies every schema path for both values across all strict commands", async () => {
    expect(new Set(Rec.keys(variants))).toEqual(schemaKeys());
    const suspended = Schema.suspend(() =>
      Schema.Struct({ legacy: Schema.String })
    );
    const transformed = suspended.pipe(
      Schema.decodeTo(Schema.Struct({ current: Schema.String }))
    );
    expect(schemaKeys(transformed.ast)).toEqual(new Set(["legacy", "current"]));
    for (const fresh of [{ future: false }, { witness: { future: null } }])
      expect(strictConfigRefusals({ ...gate, ...fresh })).toHaveLength(1);
    const dir = makeTempDir("ps-policy-");
    try {
      writeText(
        dir,
        "src/pure.ts",
        "export const add = (a: number, b: number) => a + b;"
      );
      for (const [key, pair] of Rec.toEntries(variants)) {
        for (const [i, value] of pair.entries()) {
          const cfg = buildCase(key, value);
          const expected =
            i === 0 && A.contains(["version", "mode", "witness"], key) ? 0 : 2;
          const ordinary = key === "version" && i === 1 ? 1 : expected;
          writeText(dir, "proofseam.json", JSON.stringify(cfg));
          for (const cmd of commands) {
            const result = await captureMain([
              ...cmd,
              "--strict-zero",
              "--cwd",
              dir,
              "--json",
            ]);
            const label = JSON.stringify([key, cmd, cfg, result.stderr]);
            const formula = key === "witness.mathPaths" && cmd[0] !== "witness";
            const code = formula ? i : ordinary;
            expect(result.code, label).toBe(code);
            if (code !== 1 && cmd[0] === "check" && acceptedPair(key, i)) {
              const report = decodeEvidence(result.stdout);
              witnessScan(report);
              continue;
            }
            if (code !== 2) continue;
            expect(result.stdout, label).toContain(
              T.replace("*", "core")(T.replaceAll("[]", "[0]")(key))
            );
          }
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
  it("requires explicit gate mode even when the decoder supplies a default", async () => {
    const dir = makeTempDir("ps-mode-");
    try {
      writeText(
        dir,
        "src/pure.ts",
        "export const add = (a: number, b: number) => a + b;"
      );
      for (const config of [undefined, { version: 1, witness: {} }]) {
        if (config !== undefined)
          writeText(dir, "proofseam.json", JSON.stringify(config));
        for (const cmd of commands) {
          const result = await captureMain([
            ...cmd,
            "--strict-zero",
            "--cwd",
            dir,
            "--json",
          ]);
          expect(result.code).toBe(2);
          expect(result.stdout).toContain("mode");
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
  it("requires strict decoding before policy across all analysis entry points", async () => {
    const dir = makeTempDir("ps-decode-");
    try {
      writeText(
        dir,
        "src/pure.ts",
        "export const add = (a: number, b: number) => a + b;"
      );
      for (const config of [
        { ...gate, mode: "ADVISORY" },
        { ...gate, mode: 123 },
        { ...gate, witness: { exlude: ["src/**"] } },
        { ...gate, witness: { basline: "b.json" } },
        ...A.map(
          [
            { excludeCfgTest: "true" },
            { trimWorkspace: 1 },
            { allowedNoStdDeps: null },
            { allowedFeatures: null },
            { allowedCrateTypes: null },
          ],
          (v) => ({ ...gate, realize: { crates: [{ ...crate, ...v }] } })
        ),
        { ...gate, ignoreWarnings: true },
        {
          ...gate,
          coverage: {
            boundaries: { core: { ...boundary, exlude: ["src/a.ts"] } },
          },
        },
        {},
        [],
        "gate",
        null,
        { ...gate, coverage: { version: 1, boundaries: { core: boundary } } },
        { ...gate, witness: { baseline: "a\u0000b" } },
        ...A.flatMap(["exclude", "include", "baseline"], (k) =>
          A.map([null, []], (v) => ({ ...gate, witness: { [k]: v } }))
        ),
        ...A.map([null, []], (exclude) => ({
          ...gate,
          coverage: { boundaries: { core: { ...boundary, exclude } } },
        })),
      ]) {
        writeText(dir, "proofseam.json", JSON.stringify(config));
        for (const cmd of commands) {
          const result = await captureMain([
            ...cmd,
            "--strict-zero",
            "--cwd",
            dir,
          ]);
          expect(result.code, JSON.stringify([config, cmd])).toBe(1);
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
  it("tracks baseline creation and removal at every observation across all commands", async () => {
    const dir = makeTempDir("ps-race-");
    const file = path.join(dir, DEFAULT_BASELINE_FILE);
    const empty = C.makeBaselineManifest([]);
    expect(R.isSuccess(empty)).toBe(true);
    const manifest = JSON.stringify(R.getOrUndefined(empty));
    const stat = fs.lstatSync;
    try {
      writeText(dir, "proofseam.json", cleanConfig);
      writeText(dir, "src/pure.ts", "export const x = 1;");
      for (const cmd of commands)
        for (const step of [1, 2, 3])
          for (const transient of [true, false]) {
            let n = 0;
            fs.lstatSync = new Proxy(stat, {
              apply(target, _self, args: Parameters<typeof fs.lstatSync>) {
                if (args[0] !== file) return target(...args);
                n += 1;
                if (n === step) fs.writeFileSync(file, manifest);
                const result = target(...args);
                if (n === step && transient) fs.unlinkSync(file);
                return result;
              },
            });
            syncBuiltinESMExports();
            const result = await captureMain([
              ...cmd,
              "--strict-zero",
              "--cwd",
              dir,
              "--json",
            ]);
            fs.lstatSync = stat;
            syncBuiltinESMExports();
            fs.rmSync(file, { force: true });
            expect(
              result.code,
              JSON.stringify([cmd, step, transient, result])
            ).toBe(2);
            expect(
              Schema.decodeSync(Schema.fromJsonString(Schema.Unknown))(
                result.stdout
              )
            ).toMatchObject({
              ok: false,
              baseline: {
                action: "none",
                existed: true,
                read: false,
                wrote: false,
                path: DEFAULT_BASELINE_FILE,
              },
            });
          }
    } finally {
      fs.lstatSync = stat;
      syncBuiltinESMExports();
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
  it("checks every field of the witness result against the clean report model", async () => {
    const dir = makeTempDir("ps-report-");
    try {
      writeText(dir, "proofseam.json", cleanConfig);
      writeText(dir, "src/lib.rs", "pub fn f() -> u32 { 1 }");
      for (const cmd of commands)
        expect(
          (await captureMain([...cmd, "--cwd", dir, "--strict-zero"])).code
        ).toBe(0);
      const argv = ["witness", "analyze", "--strict-zero", "--cwd", dir];
      const res = await captureMain([...argv, "--json"]);
      const report = Schema.decodeSync(Schema.fromJsonString(W.AnalysisReport))(
        res.stdout
      );
      expect(verifyStrictZeroAnalysisResult(report)).toEqual([]);
      const fields: Record<string, unknown> = report;
      const base: Record<string, unknown> = report.baseline ?? {};
      for (const k of Rec.keys(fields))
        expect(
          verifyStrictZeroAnalysisResult(Rec.remove(fields, k)).length,
          k
        ).toBeGreaterThan(0);
      for (const k of Rec.keys(base))
        expect(
          verifyStrictZeroAnalysisResult({
            ...report,
            baseline: Rec.remove(base, k),
          }).length,
          k
        ).toBeGreaterThan(0);
      for (const fault of [
        { tool: "other" },
        { future: true },
        { baseline: { ...report.baseline, future: true } },
        { preview: true },
        { fix: true },
        { dryRun: true },
        { mode: "advisory" },
        { baseline: { ...report.baseline, read: true } },
        { baseline: { ...report.baseline, wrote: true } },
        { baseline: { ...report.baseline, existed: true } },
        {
          baseline: { ...report.baseline, action: "check" },
          preview: true,
          dryRun: true,
          mode: "advisory",
        },
      ])
        expect(
          verifyStrictZeroAnalysisResult({ ...report, ...fault }).length
        ).toBeGreaterThan(0);
      writeText(
        dir,
        "proofseam.json",
        JSON.stringify({ ...gate, witness: { mathPaths: ["src/*.rs"] } })
      );
      for (const cmd of commands)
        expect(
          (await captureMain([...cmd, "--cwd", dir, "--strict-zero"])).code
        ).toBe(cmd[0] === "witness" ? 2 : 0);
      for (const flag of ["--help", "--version"])
        expect((await captureMain([...argv, flag])).code).toBe(0);
      expect(
        (await captureMain(["witness", "analyze", "--strict-zero", "--cwd"]))
          .code
      ).toBe(1);
      writeText(
        dir,
        "proofseam.json",
        JSON.stringify({ ...gate, witness: { baseline: "custom.json" } })
      );
      writeText(dir, "custom.json", "");
      for (const cmd of commands) {
        const result = await captureMain([
          ...cmd,
          "--cwd",
          dir,
          "--strict-zero",
          "--json",
        ]);
        expect(
          Schema.decodeSync(Schema.fromJsonString(Schema.Unknown))(
            result.stdout
          )
        ).toMatchObject({
          ok: false,
          baseline: {
            path: "custom.json",
            existed: true,
            read: false,
            wrote: false,
          },
        });
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("refuses --strict-zero on every unsupported command and accepts only analyze, check, and witness analyze", async () => {
    const unsupported: ReadonlyArray<ReadonlyArray<string>> = [
      ["help"],
      ["mcp"],
      ["env"],
      ["profile"],
      ["watch"],
      ["verify", "Foo"],
      ["gate", "boundary"],
      ["lock"],
      ["cache", "key"],
      ["coverage"],
      ["formal"],
      ["realize", "audit"],
      ["trace-audit", "--manifest", "m.json"],
      ["trace-diff", "--ref-trace", "a.json", "--port-trace", "b.json"],
      ["witness", "explain", "PROOFSEAM_NONDETERMINISM"],
      ["witness", "--base", "a.lean", "--head", "b.lean"],
    ];
    for (const cmd of unsupported) {
      const res = await captureMain([...cmd, "--strict-zero"]);
      expect(res.code, `expected refusal for ${A.join(cmd, " ")}`).toBe(1);
      expect(res.stderr).toContain("--strict-zero");
    }
    const dir = makeTempDir("ps-sz-accept-");
    try {
      writeText(dir, "proofseam.json", cleanConfig);
      writeText(
        dir,
        "src/pure.ts",
        "export const add = (a: number, b: number) => a + b;\n"
      );
      for (const cmd of [
        ["analyze", "--cwd", dir],
        ["check", "--cwd", dir],
        ["witness", "analyze", "--cwd", dir],
      ]) {
        const text = await captureMain([...cmd, "--strict-zero"]);
        const json = await captureMain([...cmd, "--strict-zero", "--json"]);
        expect(text.code, `expected pass for ${A.join(cmd, " ")}`).toBe(0);
        expect(json.code, `expected pass for ${A.join(cmd, " ")} --json`).toBe(
          0
        );
        expect(parseOkJson(json.stdout).ok).toBe(true);
      }
      for (const args of [
        ["--strict-zero", "analyze"],
        ["--help", "--strict-zero"],
        ["witness", "--strict-zero"],
        [
          "check",
          "--config",
          "proofseam.json",
          "--config",
          "proofseam.json",
          "--strict-zero",
          "--cwd",
          dir,
        ],
        ...A.map(commands, (c) => [
          ...c,
          "--strict-zero",
          "--cwd",
          dir,
          "--cwd",
          dir,
        ]),
        ...A.map(commands, (c) => [...c, "--strict-zero=false", "--cwd", dir]),
      ]) {
        expect((await captureMain(args)).code, A.join(args, " ")).toBe(1);
      }
      expect(
        (
          await captureMain([
            "witness",
            "--strict-zero",
            "analyze",
            "--cwd",
            dir,
          ])
        ).code
      ).toBe(0);
      for (const cmd of commands)
        expect(
          (await captureMain([...cmd, "--help", "--strict-zero"])).code
        ).toBe(0);
      writeText(
        dir,
        "proofseam.json",
        JSON.stringify({ version: 1, mode: "gate" })
      );
      writeText(
        dir,
        "src/pure.ts",
        "// proofseam-disable\nexport const time = Date.now();"
      );
      for (const cmd of commands)
        expect(
          (await captureMain([...cmd, "--cwd", dir, "--strict-zero"])).code
        ).toBe(2);
      expect(
        (
          await captureMain([
            "witness",
            "analyze",
            "--strict-zero",
            "--cwd",
            "-h",
          ])
        ).code
      ).toBe(1);
      const eq = await captureMain([
        "analyze",
        "--cwd",
        dir,
        "--strict-zero=true",
      ]);
      expect(eq.code).toBe(1);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("rejects the full matrix of CLI exception flags across analyze, check, and witness analyze under --strict-zero", async () => {
    const dir = makeTempDir("ps-sz-matrix-");
    try {
      writeText(dir, "proofseam.json", cleanConfig);
      writeText(dir, "src/pure.ts", "export const x = 1;\n");
      const matrix: ReadonlyArray<{
        readonly label: string;
        readonly base: ReadonlyArray<string>;
        readonly badFlags: ReadonlyArray<ReadonlyArray<string>>;
      }> = [
        {
          label: "analyze",
          base: ["analyze", "--cwd", dir, "--strict-zero"],
          badFlags: [
            ["--preview"],
            ["--fix"],
            ["--dry-run"],
            ["--math-path", "src/**"],
            ["--lang", "ts"],
            ["--lang", "rust"],
            ["--baseline", "init"],
            ["--baseline", "update"],
            ["--baseline", "custom"],
            ["--include", "src/**"],
            ["--exclude", "src/**"],
            ["--known-violations", "kv.json"],
          ],
        },
        {
          label: "check",
          base: ["check", "--cwd", dir, "--strict-zero"],
          badFlags: [
            ["--tui"],
            ["--preview"],
            ["--baseline", "init"],
            ["--exclude", "src/**"],
            ["--known-violations", "kv.json"],
          ],
        },
        {
          label: "witness analyze",
          base: ["witness", "analyze", "--cwd", dir, "--strict-zero"],
          badFlags: [
            ["--preview"],
            ["--baseline", "init"],
            ["--baseline", "update"],
            ["--lang", "ts"],
            ["--lang", "rust"],
            ["--baseline-init"],
            ["--baseline-update"],
            ["--include", "src/**"],
            ["--exclude", "src/**"],
            ["--known-violations", "kv.json"],
          ],
        },
      ];
      for (const row of matrix) {
        for (const flags of row.badFlags) {
          const res = await captureMain([...row.base, ...flags]);
          expect(
            res.code,
            `${row.label} ${A.join(flags, " ")} must exit 1`
          ).toBe(1);
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("refuses default and configured baseline files even when empty, malformed, symlinked, or outside cwd", async () => {
    const outer = makeTempDir("ps-sz-outer-");
    const outsideBase = writeText(outer, "ext-baseline.json", "{}");
    const cases: ReadonlyArray<{
      readonly name: string;
      readonly setup: (dir: string) => void;
    }> = [
      {
        name: "empty default baseline",
        setup: (dir) => {
          writeText(dir, DEFAULT_BASELINE_FILE, "");
        },
      },
      {
        name: "malformed default baseline",
        setup: (dir) => {
          writeText(dir, DEFAULT_BASELINE_FILE, "{not json");
        },
      },
      {
        name: "dangling symlink default baseline",
        setup: (dir) => {
          fs.symlinkSync(
            path.join(outer, "missing-target.json"),
            path.join(dir, DEFAULT_BASELINE_FILE)
          );
        },
      },
      {
        name: "symlink to outside file default baseline",
        setup: (dir) => {
          fs.symlinkSync(outsideBase, path.join(dir, DEFAULT_BASELINE_FILE));
        },
      },
      {
        name: "directory default baseline",
        setup: (dir) => {
          fs.mkdirSync(path.join(dir, DEFAULT_BASELINE_FILE));
        },
      },
      {
        name: "configured baseline inside cwd",
        setup: (dir) => {
          writeText(
            dir,
            "proofseam.json",
            JSON.stringify({
              version: 1,
              mode: "gate",
              witness: { baseline: "custom-base.json" },
            })
          );
          writeText(dir, "custom-base.json", "");
        },
      },
      {
        name: "configured baseline outside cwd",
        setup: (dir) => {
          const rel = path.relative(dir, outsideBase);
          writeText(
            dir,
            "proofseam.json",
            JSON.stringify({
              version: 1,
              mode: "gate",
              witness: { baseline: rel },
            })
          );
        },
      },
    ];
    try {
      for (const tc of cases) {
        const dir = makeTempDir("ps-sz-base-");
        try {
          writeText(dir, "proofseam.json", cleanConfig);
          writeText(dir, "src/pure.ts", "export const ok = 42;\n");
          tc.setup(dir);
          for (const cmd of [
            ["analyze", "--cwd", dir, "--strict-zero"],
            ["check", "--cwd", dir, "--strict-zero"],
            ["witness", "analyze", "--cwd", dir, "--strict-zero"],
          ]) {
            const text = await captureMain(cmd);
            const json = await captureMain([...cmd, "--json"]);
            if (tc.name === "configured baseline outside cwd") {
              checkInvalidBaseline(text, json);
              continue;
            }
            expect(text.code, `${tc.name} / ${A.join(cmd, " ")} text`).toBe(2);
            expect(json.code, `${tc.name} / ${A.join(cmd, " ")} json`).toBe(2);
            const parsed = parseOkJson(json.stdout);
            expect(parsed.ok, `${tc.name} / ${A.join(cmd, " ")} json ok`).toBe(
              false
            );
          }
        } finally {
          fs.rmSync(dir, { recursive: true, force: true });
        }
      }
    } finally {
      fs.rmSync(outer, { recursive: true, force: true });
    }
  });

  it("refuses every configured exception field in proofseam.json across analyze, check, and witness analyze", async () => {
    const configs: ReadonlyArray<readonly [string, Record<string, unknown>]> = [
      ["mode advisory", { version: 1, mode: "advisory", witness: {} }],
      [
        "witness.baseline",
        { version: 1, mode: "gate", witness: { baseline: "missing.json" } },
      ],
      [
        "witness.include",
        { version: 1, mode: "gate", witness: { include: ["src/**"] } },
      ],
      [
        "witness.exclude",
        { version: 1, mode: "gate", witness: { exclude: ["src/skip.ts"] } },
      ],
      [
        "witness.governedConfigModules",
        {
          version: 1,
          mode: "gate",
          witness: { governedConfigModules: ["@acme/cfg"] },
        },
      ],
      [
        "witness.liveStateCalls",
        {
          version: 1,
          mode: "gate",
          witness: { liveStateCalls: ["oracle::price"] },
        },
      ],
      [
        "realize.excludeCfgTest",
        {
          version: 1,
          mode: "gate",
          witness: {},
          realize: { crates: [{ path: "crates/a", excludeCfgTest: true }] },
        },
      ],
      [
        "realize.trimWorkspace",
        {
          version: 1,
          mode: "gate",
          witness: {},
          realize: { crates: [{ path: "crates/a", trimWorkspace: true }] },
        },
      ],
      [
        "realize.allowedNoStdDeps",
        {
          version: 1,
          mode: "gate",
          witness: {},
          realize: {
            crates: [
              {
                path: "crates/a",
                allowedNoStdDeps: [{ name: "libm", exactVersion: "=0.2.16" }],
              },
            ],
          },
        },
      ],
      [
        "realize.allowedFeatures",
        {
          version: 1,
          mode: "gate",
          witness: {},
          realize: {
            crates: [{ path: "crates/a", allowedFeatures: ["libm/default"] }],
          },
        },
      ],
      [
        "realize.allowedCrateTypes",
        {
          version: 1,
          mode: "gate",
          witness: {},
          realize: {
            crates: [{ path: "crates/a", allowedCrateTypes: ["cdylib"] }],
          },
        },
      ],
      [
        "coverage.boundaries.exclude",
        {
          version: 1,
          mode: "gate",
          witness: {},
          coverage: {
            boundaries: {
              core: { include: ["src/**"], exclude: ["src/skip.ts"] },
            },
          },
        },
      ],
    ];
    for (const [label, cfg] of configs) {
      const dir = makeTempDir("ps-sz-cfg-");
      try {
        writeText(dir, "proofseam.json", JSON.stringify(cfg));
        writeText(dir, "src/pure.ts", "export const ok = 1;\n");
        for (const cmd of [
          ["analyze", "--cwd", dir, "--strict-zero"],
          ["check", "--cwd", dir, "--strict-zero"],
          ["witness", "analyze", "--cwd", dir, "--strict-zero"],
        ]) {
          const text = await captureMain(cmd);
          const json = await captureMain([...cmd, "--json"]);
          expect(text.code, `${label} / ${A.join(cmd, " ")} text`).toBe(2);
          expect(json.code, `${label} / ${A.join(cmd, " ")} json`).toBe(2);
          expect(parseOkJson(json.stdout).ok, `${label} json ok`).toBe(false);
        }
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }
  });

  it("refuses findings, empty scans, and malformed analysis payloads with matching text and JSON verdicts", async () => {
    const emptyDir = makeTempDir("ps-sz-empty-");
    const dirtyDir = makeTempDir("ps-sz-dirty-");
    try {
      writeText(emptyDir, "proofseam.json", cleanConfig);
      writeText(dirtyDir, "proofseam.json", cleanConfig);
      writeText(dirtyDir, "src/bad.ts", "export const t = () => Date.now();\n");
      for (const [label, dir] of [
        ["empty scan", emptyDir],
        ["finding present", dirtyDir],
      ] as const) {
        for (const cmd of [
          ["analyze", "--cwd", dir, "--strict-zero"],
          ["check", "--cwd", dir, "--strict-zero"],
          ["witness", "analyze", "--cwd", dir, "--strict-zero"],
        ]) {
          const text = await captureMain(cmd);
          const json = await captureMain([...cmd, "--json"]);
          expect(text.code, `${label} / ${A.join(cmd, " ")} text`).toBe(2);
          expect(json.code, `${label} / ${A.join(cmd, " ")} json`).toBe(2);
          expect(parseOkJson(json.stdout).ok, `${label} json ok`).toBe(false);
        }
      }
      const previewWithoutFlag = await runCliRaw([
        "analyze",
        "--cwd",
        dirtyDir,
        "--preview",
      ]);
      expect(
        Exit.isSuccess(previewWithoutFlag) &&
          previewWithoutFlag.value.exitCode === 0
      ).toBe(true);
    } finally {
      fs.rmSync(emptyDir, { recursive: true, force: true });
      fs.rmSync(dirtyDir, { recursive: true, force: true });
    }

    const valid = {
      tool: "proofseam",
      command: "analyze",
      mode: "check",
      ok: true,
      preview: false,
      dryRun: false,
      scannedFiles: 2,
      findings: [],
      regressions: [],
      fix: false,
      lang: "auto",
      message: "Clean",
      groupedByCode: [],
      fixes: [],
      appliedFixes: 0,
      baseline: {
        action: "none",
        path: DEFAULT_BASELINE_FILE,
        existed: false,
        read: false,
        wrote: false,
        entryCount: 0,
        resolved: [],
        addedUnsealed: [],
      },
    };
    expect(verifyStrictZeroAnalysisResult(valid)).toEqual([]);
    const mutants: ReadonlyArray<readonly [string, unknown]> = [
      ["null", null],
      ["array", []],
      ["missing findings", { ...valid, findings: undefined }],
      ["non-array findings", { ...valid, findings: {} }],
      ["warning finding", { ...valid, findings: [{ severity: "warning" }] }],
      ["error finding", { ...valid, findings: [{ severity: "error" }] }],
      ["ok false", { ...valid, ok: false }],
      ["scannedFiles 0", { ...valid, scannedFiles: 0 }],
      ["scannedFiles negative", { ...valid, scannedFiles: -1 }],
      ["scannedFiles float", { ...valid, scannedFiles: 1.5 }],
      ["scannedFiles string", { ...valid, scannedFiles: "1" }],
      ["preview true", { ...valid, preview: true }],
      ["dryRun true", { ...valid, dryRun: true }],
      ["mode preview", { ...valid, mode: "preview" }],
      ["mode baseline-init", { ...valid, mode: "baseline-init" }],
      ["mode baseline-update", { ...valid, mode: "baseline-update" }],
      [
        "baseline existed",
        { ...valid, baseline: { ...valid.baseline, existed: true } },
      ],
      [
        "baseline wrote",
        { ...valid, baseline: { ...valid.baseline, wrote: true } },
      ],
      [
        "baseline action update",
        { ...valid, baseline: { ...valid.baseline, action: "update" } },
      ],
      ["missing baseline summary", { ...valid, baseline: undefined }],
      ["scope present", { ...valid, scope: { exclude: ["a.ts"] } }],
      ["non-empty regressions", { ...valid, regressions: [{ code: "X" }] }],
      ["malformed regressions", { ...valid, regressions: "bad" }],
      ["wrong tool", { ...valid, tool: "other" }],
      ["wrong command", { ...valid, command: "check" }],
    ];
    for (const [name, payload] of mutants) {
      expect(
        verifyStrictZeroAnalysisResult(payload).length,
        `expected refusal for mutant: ${name}`
      ).toBeGreaterThan(0);
    }
  });
});
