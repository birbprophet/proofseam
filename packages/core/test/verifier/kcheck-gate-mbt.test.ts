import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import * as G from "../../scripts/kcheck-optimize-gate/arena.ts";

const run = (status: number | null, text = "", error?: Error): G.Run => {
  const signal = status === null ? "SIGSEGV" : null;
  const stderr = `error: line 7: ${text}`;
  return { status, signal, stdout: "", stderr, ...(error && { error }) };
};
const MISMATCH = "type mismatch: expected expr #1, got expr #2";
const RUNS = [
  { run: run(0), want: "accept" },
  { run: run(1, `${MISMATCH}\n`), want: "reject" },
  { run: run(null, `${MISMATCH}\n`), want: "decline" },
  { run: run(3, `${MISMATCH}\n`), want: "decline" },
  { run: run(1, `${MISMATCH}\n`, new Error("ETIMEDOUT")), want: "decline" },
  ...Arr.map(
    [
      "type mismatch: \n",
      `${MISMATCH}\nwarning: more\n`,
      `unsupported exporter: ${MISMATCH}\n`,
      "kernel reduction step limit exceeded\n",
      "invalid inductive block: some new reason\n",
    ],
    (text) => ({ run: run(1, text), want: "decline" })
  ),
];
const GATE = "../../scripts/kcheck-optimize-gate";
const MANIFEST = path.join(import.meta.dirname, GATE, "manifest.json");
const FAULTS = ["none", "missing", "symlink", "empty", "altered"] as const;

it.effect("scores only judged content from the pinned corpus", () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x6a_7e01,
      runs: 80,
      gen: (t) =>
        Arr.makeBy(6, (i) => ({
          name: `g/${String(i)}`,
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
              fs.writeFileSync(real, fault === "altered" ? "0 " : body);
            if (fault === "symlink") fs.symlinkSync(real, file);
            const sha256 = createHash("sha256").update(body).digest("hex");
            return { name, side, sha256, outcome: G.SIDES[side] };
          });
          const pin = {
            revision: "r",
            corpusSha256: G.corpusDigest(cases),
            groups: { soundness: { g: 3 }, completeness: { g: 3 } },
            axioms: ["propext"],
            axiomExceptions: { sorryAx: ["g/3"] },
          };
          const loads = (p: Partial<G.ArenaPin>, manifest = MANIFEST) => {
            const index = JSON.stringify({
              meta: { git_revision: "r" },
              tests: cases,
            });
            return Result.isSuccess(
              G.loadIndex({ index, manifest, pin: { ...pin, ...p } })
            );
          };
          assert.isTrue(loads({}));
          assert.isFalse(loads({}, import.meta.filename));
          assert.isFalse(loads({ revision: "s" }));
          assert.isFalse(loads({ groups: { ...pin.groups, soundness: {} } }));
          assert.isFalse(loads({ corpusSha256: "0" }));
          const score = (scored: ReadonlyArray<G.ArenaCase>) =>
            G.scoreArena({
              dir,
              pin,
              cases: scored,
              run: (file, axioms) => {
                const exempt = path.basename(file) === "3.ndjson";
                assert.strictEqual(axioms.includes("sorryAx"), exempt);
                return (
                  RUNS[Number(fs.readFileSync(file, "utf8"))]?.run ?? run(0)
                );
              },
              summaryOk: () => true,
            });
          const report = score(cases);
          assert.isFalse(score([]).ok);
          const want = Arr.map(specs, ({ name, side, kind, fault }) => {
            const got = fault === "none" ? RUNS[kind]?.want : "notRun";
            const { error, signal, stderr } = RUNS[kind]?.run ?? run(0);
            const said = error?.message ?? signal ?? Str.trim(stderr);
            const why = fault === "none" ? said : fault;
            return got === G.SIDES[side] ? "" : `${name} ${String(got)} ${why}`;
          });
          const bad = Arr.map(
            [...report.failures, ...report.notRun],
            (b) => `${b.name} ${b.verdict} ${b.reason}`
          );
          assert.sameMembers(
            bad,
            Arr.filter(want, (w) => w !== "")
          );
          assert.strictEqual(report.ok, bad.length === 0);
          const wall = { wallMs: { samples: [1] } };
          const speed = G.speedOf({ workloads: [wall], runs: 1 });
          assert.strictEqual(speed.status, "unavailable");
          fs.rmSync(dir, { recursive: true });
        }),
    });
    assert.strictEqual(verdict._tag, "Passed");
  })
);
