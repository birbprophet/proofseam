import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import * as G from "../../scripts/kcheck-optimize-gate/arena.ts";

const run = (status: number | null, text = "", error?: Error): G.Run => {
  const signal = status === null ? "SIGSEGV" : null;
  return {
    status,
    signal,
    error,
    stdout: "",
    stderr: `error: line 7: ${text}`,
  };
};
const RUNS = [
  { run: run(0), want: "accept" },
  { run: run(1, "type mismatch: expected expr #1"), want: "reject" },
  { run: run(1, "kernel reduction step limit exceeded"), want: "decline" },
  { run: run(1, "unknown expr record variant"), want: "decline" },
  { run: run(1, "unsupported exporter: type mismatch: "), want: "decline" },
  { run: run(3, "type mismatch: "), want: "decline" },
  { run: run(null, "type mismatch: "), want: "decline" },
  { run: run(1, "type mismatch: ", new Error("ETIMEDOUT")), want: "decline" },
];
const FAULTS = ["none", "missing", "symlink", "empty", "tampered"] as const;
const OUTCOME = { soundness: "reject", completeness: "accept" } as const;

describe("kcheck arena gate", () => {
  it.effect("scores only judged content from the pinned corpus", () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x6a_7e01,
        runs: 80,
        gen: (t) =>
          Arr.makeBy(6, (i) => ({
            name: `${i % 2 === 0 ? "a" : "b"}/${String(i)}`,
            side: i < 3 ? ("soundness" as const) : ("completeness" as const),
            kind: t.int(0, RUNS.length - 1),
            fault: t.int(0, 1) === 0 ? "none" : (t.pick(FAULTS) ?? "none"),
          })),
        prop: (specs) =>
          Effect.sync(() => {
            const dir = fs.mkdtempSync(path.join(os.tmpdir(), "kcheck-gate-"));
            const cases = Arr.map(specs, ({ name, side, kind, fault }) => {
              const file = path.join(dir, side, `${name}.ndjson`);
              const body = fault === "empty" ? "" : String(kind);
              const real = fault === "symlink" ? `${file}.real` : file;
              fs.mkdirSync(path.dirname(file), { recursive: true });
              if (fault !== "missing")
                fs.writeFileSync(real, fault === "tampered" ? "0 " : body);
              if (fault === "symlink") fs.symlinkSync(real, file);
              const sha256 = createHash("sha256").update(body).digest("hex");
              return { name, side, sha256, outcome: OUTCOME[side] };
            });
            const pin = {
              revision: "r",
              corpusSha256: G.corpusDigest(cases),
              groups: {
                soundness: { a: 2, b: 1 },
                completeness: { a: 1, b: 2 },
              },
              axioms: ["propext"],
              axiomExceptions: { sorryAx: ["b/3"] },
            };
            const loads = (p: Partial<G.ArenaPin>) => {
              const meta = { git_revision: "r" };
              const index = JSON.stringify({ meta, tests: cases });
              return Result.isSuccess(
                G.loadIndex({ index, pin: { ...pin, ...p } })
              );
            };
            const groups = { ...pin.groups, soundness: { a: 2, b: 2 } };
            assert.isTrue(loads({}));
            assert.isFalse(loads({ revision: "s" }));
            assert.isFalse(loads({ groups }));
            assert.isFalse(loads({ corpusSha256: "0" }));
            const report = G.scoreArena({
              dir,
              pin,
              cases,
              run: (file, axioms) => {
                const exempt = path.basename(file) === "3.ndjson";
                assert.strictEqual(axioms.includes("sorryAx"), exempt);
                return (
                  RUNS[Number(fs.readFileSync(file, "utf8"))]?.run ?? run(0)
                );
              },
              summaryOk: () => true,
            });
            const want = Arr.map(specs, ({ name, side, kind, fault }) => {
              const got = fault === "none" ? RUNS[kind]?.want : "notRun";
              return got === OUTCOME[side] ? "" : `${name} ${String(got)}`;
            });
            const bad = Arr.map(
              [...report.failures, ...report.notRun],
              (b) => `${b.name} ${b.verdict}`
            );
            assert.sameMembers(
              bad,
              Arr.filter(want, (w) => w !== "")
            );
            assert.strictEqual(report.ok, bad.length === 0);
            const wall = [
              { wallMs: { samples: [1] }, instructionsRetired: null },
            ];
            const speed = G.speedOf({ workloads: wall, runs: 1 });
            assert.strictEqual(speed.status, "unavailable");
            fs.rmSync(dir, { recursive: true });
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");
    })
  );
});
