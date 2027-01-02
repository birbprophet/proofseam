import { expect } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import type * as AST from "effect/SchemaAST";
import * as T from "effect/String";

import type { AnyRec } from "../cli-shared.ts";
import { DEFAULT_BASELINE_FILE } from "../strict-zero.ts";
import { boundary, crate, gate } from "./fixtures.fake.ts";

const configSchema = Schema.Struct({
  ...C.ProofseamConfig.fields,
  coverage: W.CoverageConfig,
});

export const schemaKeys = (root: AST.AST = configSchema.ast) => {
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

type Pair = readonly [unknown] | readonly [unknown, unknown];
const dep = { name: "libm", exactVersion: "=0.2.16" };
const leanShaA =
  "sha256:0000000000000000000000000000000000000000000000000000000000000000";
const leanShaB =
  "sha256:1111111111111111111111111111111111111111111111111111111111111111";
const leanDep = { root: "Aeneas", sha256: leanShaA };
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

export const variants = {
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
  "verifier.leanPaths": [["vendor/aeneas"], ["vendor/other"]],
  "verifier.leanDeps": [[leanDep], [{ ...leanDep, meta: true }]],
  "verifier.leanDeps[].root": ["Aeneas", "Other"],
  "verifier.leanDeps[].sha256": [leanShaA, leanShaB],
  "verifier.leanDeps[].meta": [false, true],
  "verifier.maxTcbLoc": [1000, 1],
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
  "gates[].kind": ["boundary"],
  "gates[].input": ["a", "b"],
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
  const defaults = new Map<string, Readonly<AnyRec>>(
    Rec.toEntries({
      coverage: { boundaries: { core: boundary } },
      "coverage.boundaries.*": boundary,
      realize: { crates: [crate] },
      "realize.crates[]": crate,
      "realize.crates[].allowedNoStdDeps[]": dep,
      "coverage.seams[]": seam,
      "verifier.leanDeps[]": leanDep,
      "verifier.antiTheater[]": binding,
      "gates[]": input,
      "contractLocks[]": lock,
      "traceChecks.diffs[]": diff,
      "traceChecks.audits[]": audit,
    })
  );
  if (key === "verifier.leanPaths")
    defaults.set("verifier", { leanDeps: [leanDep] });
  if (key === "verifier.leanDeps" || T.startsWith("verifier.leanDeps[].")(key))
    defaults.set("verifier", { leanPaths: ["vendor/aeneas"] });
  if (key === "realize.check" && value === "verify")
    defaults.set("realize", { crates: [{ ...crate, request: "request" }] });
  if (
    key === "realize.crates[].workspace" ||
    key === "realize.crates[].request"
  ) {
    defaults.set("realize", { check: "verify" });
    defaults.set("realize.crates[]", { ...crate, request: "request" });
  }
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

export const additions = new Map<string, string>([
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

export const pairs = new Map<string, Pair>(Rec.toEntries(variants));

export const strictZeroVariantOps = { acceptedPair, buildCase };
