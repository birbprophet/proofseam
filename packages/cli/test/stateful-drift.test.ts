import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { expect, it } from "@effect/vitest";
import { GateReport } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as S from "effect/Schema";

import { CLI, REPO } from "./cli-test-helpers.ts";

const runGate = (
  command: string,
  args: ReadonlyArray<string>,
  input: S.Json,
  code: number,
  env: NodeJS.ProcessEnv = process.env
) => {
  const run = spawnSync(command, args, {
    input: C.canonicalJson(input),
    encoding: "utf8",
    timeout: 60000,
    env,
  });
  expect(run.status, run.stdout + run.stderr).toBe(code);
  const report = S.decodeSync(S.fromJsonString(GateReport))(run.stdout);
  expect(report).toMatchObject({
    gate: "stateful-drift",
    ok: code === 0,
    error: null,
  });
  const verdict = S.decodeUnknownSync(C.GateVerdict)(report.verdict);
  expect(C.gateExitCode(verdict)).toBe(code);
  expect(
    S.is(C.GateVerdict)({ ...verdict, verdictDigest: C.sha256Digest("") })
  ).toBe(false);
  return verdict;
};
const gate = (input: S.Json, code: number, env = process.env) =>
  runGate("bun", [CLI, "gate", "stateful-drift", "--json"], input, code, env);
const reason = (v: C.GateVerdict) =>
  v.verdict === "INFRA_ERROR" ? v.reason : assertInfra();
const assertInfra = (): string => expect.fail("expected INFRA_ERROR");
const count = { min: 0, max: 1_000_000 };
const base = { count, kind: ["a", "b"] };
const record = { kind: "migration", seamId: "record", base, head: base };
const machine = {
  invariant: { min: 0, max: 1 },
  transitions: [
    { from: 0, to: 0, event: "wait" },
    { from: 0, to: 1, event: "start" },
  ],
};
const transitions = [
  ...machine.transitions,
  { from: 1, to: 2, event: "advance" },
];
const model = {
  kind: "aggregate",
  seamId: "lifecycle",
  base: machine,
  head: { ...machine, transitions },
  initial: 0,
  depth: 4,
};
const trace = { kind: "trace", initialState: 0, events: ["start", "advance"] };

it("finds migration boundary changes, implementation violations, and sealed identities", () => {
  expect(gate({ ...record, head: { count } }, 3)).toMatchObject({
    verdict: "BOUNDARY_CHANGE",
    witnesses: [
      {
        property: "meaning-changed",
        input: { count: 0, kind: "a" },
        observed: { count: 0 },
      },
    ],
  });
  expect(gate({ ...record, offset: { count: 1 } }, 2)).toMatchObject({
    verdict: "IMPL_VIOLATION",
    counterexample: { property: "meaning-changed" },
  });
  expect(
    gate({ ...record, head: { count, kind: ["b", "a"] } }, 0)
  ).toMatchObject({ verdict: "PASS_SEALED", rung: "SMT-Bounded" });
});

it("checks aggregate boundaries and reachability with Z3 and Spock", () => {
  expect(
    gate({ ...model, head: { transitions, invariant: { min: 0, max: 2 } } }, 3)
  ).toMatchObject({
    verdict: "BOUNDARY_CHANGE",
    witnesses: [{ ...trace, property: "weakened-invariant" }],
  });
  expect(gate(model, 2)).toMatchObject({
    verdict: "IMPL_VIOLATION",
    counterexample: { ...trace, property: "newly-reachable-invalid-state" },
  });
});

it("checks optional negative controls and fails closed when vacuous", () => {
  expect(gate({ ...record, negativeControl: record }, 2)).toMatchObject({
    verdict: "VACUOUS_CHECK",
  });
  expect(
    gate({ ...record, negativeControl: { offset: { count: 1 } } }, 0)
  ).toMatchObject({ verdict: "PASS_SEALED" });
  expect(gate(record, 0)).toMatchObject({ verdict: "PASS_SEALED" });
});

it("fails closed on unsupported input, solver failure, and bad timeouts", () => {
  expect(reason(gate({ ...model, expression: "unsupported" }, 1))).toContain(
    "expression"
  );
  expect(reason(gate({ ...record, offset: { kind: 1 } }, 1))).toContain("kind");
  const spock = reason(
    gate(model, 1, { ...process.env, SPOCK_BIN: "/missing/spock" })
  );
  expect(spock).toContain("formal obstruction");
  expect(
    reason(
      gate(record, 1, {
        ...process.env,
        PROOFSEAM_STATEFUL_DRIFT_TIMEOUT_MS: "0",
      })
    )
  ).toContain("PROOFSEAM_STATEFUL_DRIFT_TIMEOUT_MS");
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
    const run = (input: S.Json, code: number) =>
      runGate(
        process.execPath,
        ["--import", loader, CLI, "gate", "stateful-drift", "--json"],
        input,
        code,
        env
      );
    expect(run({ ...record, offset: { count: 1 } }, 2)).toMatchObject({
      verdict: "IMPL_VIOLATION",
    });
    expect(run({ ...record, head: { count } }, 3)).toMatchObject({
      verdict: "BOUNDARY_CHANGE",
    });
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});
