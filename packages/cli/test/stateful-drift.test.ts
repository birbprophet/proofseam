import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { expect, it } from "@effect/vitest";
import { GateReport } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as S from "effect/Schema";

import { CLI, decJson, REPO } from "./cli-test-helpers.ts";

const decG = decJson(GateReport);
const runG = (
  cmd: string,
  args: ReadonlyArray<string>,
  input: S.Json,
  code: number,
  env = process.env
) => {
  const r = spawnSync(cmd, args, {
    input: C.canonicalJson(input),
    encoding: "utf8",
    timeout: 60_000,
    env,
  });
  expect(r.status, r.stdout + r.stderr).toBe(code);
  const rep = decG(r.stdout);
  expect(rep).toMatchObject({
    gate: "stateful-drift",
    ok: code === 0,
    error: null,
  });
  const v = S.decodeUnknownSync(C.GateVerdict)(rep.verdict);
  expect(C.gateExitCode(v)).toBe(code);
  expect(S.is(C.GateVerdict)({ ...v, verdictDigest: C.sha256Digest("") })).toBe(
    false
  );
  return v;
};
const gate = (input: S.Json, code: number, env = process.env) =>
  runG("bun", [CLI, "gate", "stateful-drift", "--json"], input, code, env);
const reason = (v: C.GateVerdict) =>
  v.verdict === "INFRA_ERROR" ? v.reason : expect.fail("expected INFRA_ERROR");
const count = { min: 0, max: 1_000_000 };
const base = { count, kind: ["a", "b"] };
const rec = { kind: "migration", seamId: "record", base, head: base };
const mac = {
  invariant: { min: 0, max: 1 },
  transitions: [
    { from: 0, to: 0, event: "wait" },
    { from: 0, to: 1, event: "start" },
  ],
};
const trs = [...mac.transitions, { from: 1, to: 2, event: "advance" }];
const mdl = {
  kind: "aggregate",
  seamId: "lifecycle",
  base: mac,
  head: { ...mac, transitions: trs },
  initial: 0,
  depth: 4,
};
const tr = { kind: "trace", initialState: 0, events: ["start", "advance"] };

it.each([
  [
    3,
    { ...rec, head: { count } },
    {
      verdict: "BOUNDARY_CHANGE",
      witnesses: [
        {
          property: "meaning-changed",
          input: { count: 0, kind: "a" },
          observed: { count: 0 },
        },
      ],
    },
  ],
  [
    2,
    { ...rec, offset: { count: 1 } },
    {
      verdict: "IMPL_VIOLATION",
      counterexample: { property: "meaning-changed" },
    },
  ],
  [
    0,
    { ...rec, head: { count, kind: ["b", "a"] } },
    { verdict: "PASS_SEALED", rung: "SMT-Bounded" },
  ],
  [
    3,
    { ...mdl, head: { transitions: trs, invariant: { min: 0, max: 2 } } },
    {
      verdict: "BOUNDARY_CHANGE",
      witnesses: [{ ...tr, property: "weakened-invariant" }],
    },
  ],
  [
    2,
    mdl,
    {
      verdict: "IMPL_VIOLATION",
      counterexample: { ...tr, property: "newly-reachable-invalid-state" },
    },
  ],
  [2, { ...rec, negativeControl: rec }, { verdict: "VACUOUS_CHECK" }],
  [
    0,
    { ...rec, negativeControl: { offset: { count: 1 } } },
    { verdict: "PASS_SEALED" },
  ],
  [0, rec, { verdict: "PASS_SEALED" }],
] as const)("evaluates drift case -> exit %i", (c, i, exp) => {
  expect(gate(i, c)).toMatchObject(exp);
});

it.each([
  ["expression", { ...mdl, expression: "unsupported" }, {}],
  ["kind", { ...rec, offset: { kind: 1 } }, {}],
  ["formal obstruction", mdl, { SPOCK_BIN: "/missing/spock" }],
  [
    "PROOFSEAM_STATEFUL_DRIFT_TIMEOUT_MS",
    rec,
    { PROOFSEAM_STATEFUL_DRIFT_TIMEOUT_MS: "0" },
  ],
] as const)("fails closed expecting %s", (sub, i, e) => {
  expect(reason(gate(i, 1, { ...process.env, ...e }))).toContain(sub);
});

it("solves under Node with no bun on PATH", () => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-node-")));
  try {
    const loader = join(root, "loader.mjs");
    fs.writeFileSync(
      loader,
      `import { registerHooks } from "node:module";\nimport { join } from "node:path";\nimport { pathToFileURL } from "node:url";\nconst packages = ${JSON.stringify(join(REPO, "packages"))};\nregisterHooks({ resolve(specifier, context, nextResolve) {\n  if (specifier === "@proofseam/cli") return { url: pathToFileURL(join(packages, "cli", "src", "index.ts")).href, shortCircuit: true };\n  if (specifier === "@proofseam/core") return { url: pathToFileURL(join(packages, "core", "src", "index.ts")).href, shortCircuit: true };\n  if (specifier.startsWith("@proofseam/core/")) {\n    const [first, ...tail] = specifier.slice("@proofseam/core/".length).split("/");\n    const file = tail.length === 0 ? join(first, "index.ts") : join(first, ...tail.slice(0, -1), tail.at(-1).endsWith(".ts") ? tail.at(-1) : tail.at(-1) + ".ts");\n    return { url: pathToFileURL(join(packages, "core", "src", file)).href, shortCircuit: true };\n  }\n  if (specifier.startsWith("@proofseam/cli/")) {\n    const rest = specifier.slice("@proofseam/cli/".length);\n    return { url: pathToFileURL(join(packages, "cli", "src", rest.endsWith(".ts") ? rest : rest + ".ts")).href, shortCircuit: true };\n  }\n  return nextResolve(specifier, context);\n} });\n`
    );
    const binDir = join(root, "bin");
    fs.mkdirSync(binDir);
    fs.symlinkSync(process.execPath, join(binDir, "node"));
    const env = { ...process.env, PATH: binDir };
    const r = (i: S.Json, c: number) =>
      runG(
        process.execPath,
        ["--import", loader, CLI, "gate", "stateful-drift", "--json"],
        i,
        c,
        env
      );
    expect(r({ ...rec, offset: { count: 1 } }, 2)).toMatchObject({
      verdict: "IMPL_VIOLATION",
    });
    expect(r({ ...rec, head: { count } }, 3)).toMatchObject({
      verdict: "BOUNDARY_CHANGE",
    });
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});
