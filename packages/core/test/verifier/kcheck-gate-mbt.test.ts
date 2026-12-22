import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arbitrary from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as G from "../../scripts/kcheck-optimize-gate/arena.ts";

const run = (status: number | null, text = "", error?: Error): G.Run => {
  const signal = status === null ? "SIGSEGV" : null;
  const stderr = `error: line 7: ${text}`;
  return { status, signal, stdout: "", stderr, ...(error && { error }) };
};
const MISMATCH = "type mismatch: expected expr #1, got expr #2";
const SURROGATE = "missing low surrogate in JSON string";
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
      "unknown constant: Foo and more\n",
      `${SURROGATE}\n`,
      "duplicate key in JSON object\n",
      "kernel reduction step limit exceeded\n",
      "invalid inductive block: some new reason\n",
    ],
    (text) => ({ run: run(1, text), want: "decline" })
  ),
];
const GATE = "../../scripts/kcheck-optimize-gate";
const MANIFEST = path.join(import.meta.dirname, GATE, "manifest.json");
const decodeManifest = S.decodeUnknownSync(
  S.fromJsonString(S.Struct({ arena: G.ArenaPin }))
);
const decodeReport = S.decodeUnknownSync(
  S.fromJsonString(
    S.Struct({
      stdout: S.String,
      stderr: S.String,
      instructions: S.NullOr(S.Finite),
    })
  )
);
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
          const loads = (p: Partial<G.ArenaPin>) => {
            const index = JSON.stringify({
              meta: { git_revision: "r" },
              tests: cases,
            });
            return Result.isSuccess(
              G.loadIndex({ index, pin: { ...pin, ...p } })
            );
          };
          assert.isTrue(loads({}));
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
          const lost = new Set(
            Arr.map([...report.failures, ...report.notRun], (f) => f.name)
          );
          for (const side of ["soundness", "completeness"]) {
            const kept = (c: G.ArenaCase) =>
              c.side === side && !lost.has(c.name);
            assert.isFalse(score(Arr.filter(cases, kept)).ok);
          }
          assert.deepStrictEqual(report.totals, {
            soundness: 3,
            completeness: 3,
          });
          assert.strictEqual(report.corpusSha256, pin.corpusSha256);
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

it("binds the manifest pin to the reviewed code", () => {
  const { arena } = decodeManifest(fs.readFileSync(MANIFEST, "utf8"));
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "kcheck-pin-"));
  const [link, copy] = [path.join(dir, "link"), path.join(dir, "copy")];
  fs.symlinkSync(MANIFEST, link);
  fs.copyFileSync(MANIFEST, copy);
  const refused = (pin: G.ArenaPin, manifest = MANIFEST) => {
    const loaded = G.loadCorpus({ index: "{}", manifest, pin });
    return Result.isFailure(loaded) && Str.includes("reviewed")(loaded.failure);
  };
  assert.isFalse(refused(arena));
  assert.isTrue(refused(arena, link));
  assert.isTrue(refused(arena, copy));
  const text = JSON.stringify({ arena });
  const scalars = /(?<=[:[,])(?:"[^"]*"|\d+)(?!:)/gu;
  for (const { 0: scalar, index = 0 } of Str.matchAll(scalars)(text)) {
    const swap = Str.startsWith('"')(scalar) ? '"x"' : `1${scalar}`;
    const listed = text[index - 1] !== ":";
    for (const edit of [swap, ...(listed ? [`${scalar},"sorryAx"`] : [])]) {
      const rest = Str.slice(index + scalar.length)(text);
      const edited = decodeManifest(Str.slice(0, index)(text) + edit + rest);
      assert.isTrue(refused(edited.arena), `${scalar} ${edit}`);
    }
  }
  const malformed = run(1, `${SURROGATE}\n`);
  assert.strictEqual(
    G.classify({ ...malformed, name: "other/name-lone-surrogate" }),
    "reject"
  );
  for (const noise of [{ stdout: "x" }, { stderr: `x${malformed.stderr}` }])
    assert.strictEqual(
      G.classify({ ...malformed, ...noise, name: "other/name-lone-surrogate" }),
      "decline"
    );
  fs.rmSync(dir, { recursive: true });
});

const said = Arbitrary.schema(
  S.Literals(['{"instructions":7}', '7\n{"stdout":"é"}\n', '\\"', " ", ""])
);
const isolated = ([out, err]: readonly [string, string]) => {
  const script = 'printf %s "$1"; printf %s "$2" >&2';
  const counter = path.join(path.dirname(MANIFEST), "counter.py");
  const args = ["-I", counter, "0", "0", "/bin/sh", "-c", script, "sh"];
  const r = spawnSync("python3", [...args, out, err], { encoding: "utf8" });
  const report = decodeReport(r.stdout);
  assert.strictEqual(r.stderr, "");
  assert.deepStrictEqual([report.stdout, report.stderr], [out, err]);
  assert.notStrictEqual(report.instructions, 7);
};
it.prop(
  "keeps checker output out of the measurement channel",
  [said, said],
  isolated,
  { arbitrary: { runs: 20, seed: 0x6a_7e02 } }
);
