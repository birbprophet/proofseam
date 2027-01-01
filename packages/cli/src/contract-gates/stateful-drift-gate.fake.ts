import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import { runCli } from "../index.ts";

const DRIFT_CASES = [
  "pass",
  "boundaryNarrow",
  "boundaryWiden",
  "violationOffset",
  "violationInvariant",
  "concurrentPassAndViolation",
  "unsupportedOffset",
] as const;

type DriftCase = (typeof DRIFT_CASES)[number];

const driftSpec = (kind: DriftCase, id: number) => {
  switch (kind) {
    case "pass":
    case "concurrentPassAndViolation":
      return {
        kind: "migration",
        seamId: `seam-pass-${String(id)}`,
        base: { x: { min: 0, max: 10 + id } },
        head: { x: { min: 0, max: 10 + id } },
      };
    case "boundaryNarrow":
      return {
        kind: "migration",
        seamId: `seam-narrow-${String(id)}`,
        base: { x: { min: 0, max: 10 + id } },
        head: { x: { min: 0, max: 5 } },
      };
    case "boundaryWiden":
      return {
        kind: "migration",
        seamId: `seam-widen-${String(id)}`,
        base: { x: { min: 0, max: 5 } },
        head: { x: { min: 0, max: 10 + id } },
      };
    case "violationOffset":
      return {
        kind: "migration",
        seamId: `seam-offset-${String(id)}`,
        base: { x: { min: -5, max: 5 + id } },
        head: { x: { min: -5, max: 5 + id } },
        offset: { x: 1 },
      };
    case "violationInvariant":
      return {
        kind: "migration",
        seamId: `seam-inv-${String(id)}`,
        base: { x: { min: 0, max: 10 + id } },
        head: { x: { min: 0, max: 10 + id } },
        invariant: { x: { min: 2, max: 8 } },
      };
    case "unsupportedOffset":
      return {
        kind: "migration",
        seamId: `seam-unsup-${String(id)}`,
        base: { s: ["a", "b"] },
        head: { s: ["a", "b"] },
        offset: { s: 1 },
      };
  }
};

const expectedDrift = (
  kind: DriftCase
): { readonly exitCode: number; readonly verdict: string | undefined } => {
  switch (kind) {
    case "pass":
    case "concurrentPassAndViolation":
      return { exitCode: 0, verdict: "PASS_SEALED" };
    case "boundaryNarrow":
    case "boundaryWiden":
      return { exitCode: 3, verdict: "BOUNDARY_CHANGE" };
    case "violationOffset":
    case "violationInvariant":
      return { exitCode: 2, verdict: "IMPL_VIOLATION" };
    case "unsupportedOffset":
      return { exitCode: 1, verdict: undefined };
  }
};

const driftVerdictTag = (value: unknown): string | undefined => {
  if (typeof value !== "object" || value === null || !("verdict" in value))
    return undefined;
  return typeof value.verdict === "string" ? value.verdict : undefined;
};

export const testStatefulDriftGate = () =>
  Effect.gen(function* () {
    const seen = new Set<DriftCase>();
    const dir = fs.mkdtempSync(
      path.join(fs.realpathSync(os.tmpdir()), "ps-drift-mem-")
    );
    try {
      const writeSpec = (name: string, spec: ReturnType<typeof driftSpec>) => {
        const file = path.join(dir, name);
        fs.writeFileSync(file, C.canonicalJson(spec), "utf8");
        return file;
      };
      const warmup = yield* runCli([
        "gate",
        "stateful-drift",
        writeSpec("warmup.json", driftSpec("pass", 0)),
        "--json",
      ]).pipe(Effect.provide(NodeServices.layer));
      assert.strictEqual(warmup.exitCode, 0);
      const warmupAb = process.memoryUsage().arrayBuffers;
      const schedule: ReadonlyArray<DriftCase> = [
        ...DRIFT_CASES,
        "pass",
        "boundaryNarrow",
        "violationOffset",
      ];
      const verdict = yield* checkTape({
        seed: 0xc11_0408,
        runs: 24,
        gen: (t) => ({
          kind: t.pick(schedule) ?? "pass",
          id: t.int(1, 20),
        }),
        prop: ({ kind, id }) =>
          Effect.gen(function* () {
            seen.add(kind);
            const file = writeSpec(
              `s-${kind}-${String(id)}.json`,
              driftSpec(kind, id)
            );
            if (kind === "concurrentPassAndViolation") {
              const violFile = writeSpec(
                `s-conc-${String(id)}-v.json`,
                driftSpec("violationOffset", id)
              );
              const [passRes, violRes] = yield* Effect.all(
                [
                  runCli(["gate", "stateful-drift", file, "--json"]),
                  runCli(["gate", "stateful-drift", violFile, "--json"]),
                ],
                { concurrency: 2 }
              ).pipe(Effect.provide(NodeServices.layer));
              assert.strictEqual(passRes.exitCode, 0);
              assert.strictEqual(violRes.exitCode, 2);
              assert.strictEqual(
                driftVerdictTag(passRes.gate?.verdict),
                "PASS_SEALED"
              );
              assert.strictEqual(
                driftVerdictTag(violRes.gate?.verdict),
                "IMPL_VIOLATION"
              );
              return;
            }
            const exp = expectedDrift(kind);
            const res = yield* runCli([
              "gate",
              "stateful-drift",
              file,
              "--json",
            ]).pipe(Effect.provide(NodeServices.layer));
            assert.strictEqual(res.exitCode, exp.exitCode);
            if (exp.verdict !== undefined) {
              assert.strictEqual(
                driftVerdictTag(res.gate?.verdict),
                exp.verdict
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...DRIFT_CASES]);
      const growthBytes = process.memoryUsage().arrayBuffers - warmupAb;
      assert.isBelow(growthBytes, 64 * 1024 * 1024);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
