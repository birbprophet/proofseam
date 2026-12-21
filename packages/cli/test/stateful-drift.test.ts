import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { expect, it } from "@effect/vitest";
import { GateReport } from "@proofseam/cli";
import * as C from "@proofseam/contract";
import * as S from "effect/Schema";

const runGate = (
  command: string,
  args: ReadonlyArray<string>,
  input: S.Json,
  code: number,
  env: NodeJS.ProcessEnv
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
const cli = join(import.meta.dirname, "../src/cli.ts");
const gate = (input: S.Json, code: number, env = process.env) =>
  runGate("bun", [cli, "gate", "stateful-drift", "--json"], input, code, env);
const count = { min: 0, max: 1_000_000 };
const base = { count, kind: ["a", "b"] };
const record = { kind: "migration", seamId: "record", base, head: base };
it("Z3 minimizes lost fields over the old domain", () => {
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
});
it("Z3 finds the first invalid input across a narrow gap at the upper bound", () => {
  expect(
    gate({ ...record, head: { ...base, count: { min: 0, max: 999_997 } } }, 3)
  ).toMatchObject({
    verdict: "BOUNDARY_CHANGE",
    witnesses: [
      { property: "invalid-v2", input: { count: 999_998, kind: "a" } },
    ],
  });
});
it("finds the newly accepted union member and minimizes independent fields", () => {
  expect(
    gate({ ...record, head: { ...base, kind: ["b", "c", "a"] } }, 3)
  ).toMatchObject({
    verdict: "BOUNDARY_CHANGE",
    witnesses: [{ property: "widened-domain", input: { count: 0, kind: "c" } }],
  });
});
it("distinguishes a bad migration under the same schema", () => {
  expect(gate({ ...record, offset: { count: 1 } }, 2)).toMatchObject({
    verdict: "IMPL_VIOLATION",
    counterexample: {
      property: "meaning-changed",
      input: { count: 0, kind: "a" },
      observed: { count: 1, kind: "a" },
    },
  });
});
it("seals a bounded identity migration", () => {
  expect(
    gate({ ...record, head: { count, kind: ["b", "a"] } }, 0)
  ).toMatchObject({
    verdict: "PASS_SEALED",
    rung: "SMT-Bounded",
  });
});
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
it("checks weakening with Z3 and Spock against the base predicate", () => {
  expect(
    gate({ ...model, head: { transitions, invariant: { min: 0, max: 2 } } }, 3)
  ).toMatchObject({
    verdict: "BOUNDARY_CHANGE",
    witnesses: [{ ...trace, property: "weakened-invariant" }],
  });
});
it("checks newly reachable invalid states with Z3 and Spock", () => {
  expect(gate(model, 2)).toMatchObject({
    verdict: "IMPL_VIOLATION",
    counterexample: { ...trace, property: "newly-reachable-invalid-state" },
  });
});
it("seals only within the requested depth", () => {
  expect(gate({ ...model, depth: 1 }, 0)).toMatchObject({
    verdict: "PASS_SEALED",
    rung: "SMT-Bounded",
  });
});
const reason = (v: C.GateVerdict) => {
  expect(v.verdict).toBe("INFRA_ERROR");
  return v.verdict === "INFRA_ERROR" ? v.reason : "";
};
it("refuses unchecked predicates and invalid arithmetic", () => {
  expect(reason(gate({ ...model, expression: "unsupported" }, 1))).toContain(
    "expression"
  );
  expect(reason(gate({ ...record, offset: { kind: 1 } }, 1))).toContain("kind");
});
it("fails closed if the model checker cannot start", () => {
  const error = reason(
    gate(model, 1, { ...process.env, SPOCK_BIN: "/missing/spock" })
  );
  expect(error).toContain("formal obstruction");
  expect(error).toContain('"events":["start","advance"]');
});
const boundedBase = {
  amount: { min: 0, max: 23 },
  step: { min: 1, max: 3 },
  stage: ["draft", "active", "done"],
};
const boundedHead = {
  stage: ["done", "draft", "active"],
  step: { min: 1, max: 3 },
  amount: { min: 0, max: 23 },
};
const boundedMigration = {
  kind: "migration",
  seamId: "bounded-state",
  base: boundedBase,
  head: boundedHead,
};
it("seals a bounded three-field identity migration", () => {
  expect(gate(boundedMigration, 0)).toMatchObject({
    verdict: "PASS_SEALED",
    rung: "SMT-Bounded",
  });
});
it("rejects a drifted bounded three-field migration with a concrete witness", () => {
  expect(gate({ ...boundedMigration, offset: { amount: 1 } }, 2)).toMatchObject(
    {
      verdict: "IMPL_VIOLATION",
      counterexample: {
        property: "meaning-changed",
        input: { amount: 0, stage: "active", step: 1 },
        observed: { amount: 1, stage: "active", step: 1 },
      },
    }
  );
});
it("fails closed when the configured solver timeout expires", () => {
  const timedOut = reason(
    gate(record, 1, {
      ...process.env,
      PROOFSEAM_STATEFUL_DRIFT_TIMEOUT_MS: "1",
    })
  );
  expect(timedOut).toContain("ETIMEDOUT");
});
it("fails closed when the configured solver timeout is invalid", () => {
  const invalid = reason(
    gate(record, 1, {
      ...process.env,
      PROOFSEAM_STATEFUL_DRIFT_TIMEOUT_MS: "0",
    })
  );
  expect(invalid).toContain("PROOFSEAM_STATEFUL_DRIFT_TIMEOUT_MS");
});
it("resolves @milkenjoyer/formal from a hoisted node_modules layout", () => {
  const repo = fileURLToPath(new URL("../../..", import.meta.url));
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-hoist-")));
  const at = (rel: string) => join(repo, rel);
  try {
    const cliSrc = join(root, "node_modules/@proofseam/cli/src");
    fs.mkdirSync(cliSrc, { recursive: true });
    fs.copyFileSync(
      at("packages/cli/src/stateful-drift.ts"),
      join(cliSrc, "stateful-drift.ts")
    );
    fs.mkdirSync(join(root, "node_modules/@milkenjoyer"), { recursive: true });
    fs.symlinkSync(
      at("node_modules/@milkenjoyer/formal"),
      join(root, "node_modules/@milkenjoyer/formal")
    );
    fs.symlinkSync(
      at("node_modules/effect"),
      join(root, "node_modules/effect")
    );
    fs.writeFileSync(
      join(root, "tsconfig.json"),
      `{"compilerOptions":{"paths":{"@proofseam/contract":["${at("packages/contract/src/index.ts")}"],"@proofseam/witness/stateful-drift":["${at("packages/witness/src/stateful-drift.ts")}"]}}}`
    );
    const runner = join(root, "run.ts");
    fs.writeFileSync(
      runner,
      `import * as E from "effect/Effect";
import { statefulDrift } from "./node_modules/@proofseam/cli/src/stateful-drift.ts";
const count = { min: 0, max: 10 };
const input = { kind: "migration", seamId: "record", base: { count, kind: ["a", "b"] }, head: { count, kind: ["a", "b"] } };
const out = await E.runPromise(statefulDrift(input));
console.log(JSON.stringify(out));
`
    );
    const run = spawnSync("bun", [runner], {
      cwd: root,
      encoding: "utf8",
      timeout: 60000,
    });
    expect(run.status, run.stdout + run.stderr).toBe(0);
    const verdict = S.decodeSync(S.fromJsonString(C.GateVerdict))(run.stdout);
    expect(verdict.verdict).toBe("PASS_SEALED");
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});
it("solves under Node with no bun on PATH", () => {
  const repo = fileURLToPath(new URL("../../..", import.meta.url));
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-node-")));
  try {
    const loader = join(root, "loader.mjs");
    fs.writeFileSync(
      loader,
      `import { registerHooks } from "node:module";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
const packages = ${JSON.stringify(join(repo, "packages"))};
const names = ["contract", "verifier", "realize", "witness", "cli"];
registerHooks({
  resolve(specifier, context, nextResolve) {
    for (const name of names) {
      if (specifier === "@proofseam/" + name)
        return { url: pathToFileURL(join(packages, name, "src", "index.ts")).href, shortCircuit: true };
      const prefix = "@proofseam/" + name + "/";
      if (specifier.startsWith(prefix)) {
        const rest = specifier.slice(prefix.length);
        return { url: pathToFileURL(join(packages, name, "src", rest.endsWith(".ts") ? rest : rest + ".ts")).href, shortCircuit: true };
      }
    }
    return nextResolve(specifier, context);
  },
});`
    );
    const bin = join(root, "bin");
    fs.mkdirSync(bin);
    const node = process.execPath;
    fs.symlinkSync(node, join(bin, "node"));
    const env = { ...process.env, PATH: bin };
    const run = (input: S.Json, code: number) =>
      runGate(
        node,
        ["--import", loader, cli, "gate", "stateful-drift", "--json"],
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
