import { spawn } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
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
      code: S.Int,
      instructions: S.NullOr(S.Finite),
    })
  )
);
const FAULTS = ["none", "missing", "symlink", "empty", "altered"] as const;

it.effect("checks the arena index after the reviewed pin", () =>
  Effect.gen(function* () {
    const { arena } = decodeManifest(fs.readFileSync(MANIFEST, "utf8"));
    const { revision } = arena;
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e05,
      runs: 20,
      gen: (t) => ({
        other: `${revision}${String(t.int(0, 999))}`,
        tests: Arr.makeBy(t.int(1, 4), (i) => ({
          name: `g/${String(i)}`,
          outcome: t.pick(["accept", "reject"]),
          sha256: String(t.int(0, 999)),
        })),
      }),
      prop: ({ other, tests }) =>
        Effect.sync(() => {
          const load = (
            git_revision: string,
            cases: ReadonlyArray<(typeof tests)[number]>
          ) =>
            G.loadCorpus({
              index: JSON.stringify({ meta: { git_revision }, tests: cases }),
              manifest: MANIFEST,
              pin: arena,
            });
          for (const cases of [[], tests])
            assert.deepStrictEqual(
              load(revision, cases),
              Result.fail("arena corpus sha256 mismatch")
            );
          assert.deepStrictEqual(
            load(other, tests),
            Result.fail(`arena revision ${other} is not pinned`)
          );
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(completed, 20);
  })
);

it.effect("scores only judged content from the pinned corpus", () =>
  Effect.gen(function* () {
    let completed = 0;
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
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed");
    assert.strictEqual(completed, 80);
  })
);

it.effect("binds the manifest pin to the reviewed code", () =>
  Effect.gen(function* () {
    const { arena } = decodeManifest(fs.readFileSync(MANIFEST, "utf8"));
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), "kcheck-pin-"));
    const [link, copy] = [path.join(dir, "link"), path.join(dir, "copy")];
    fs.symlinkSync(MANIFEST, link);
    fs.copyFileSync(MANIFEST, copy);
    const text = JSON.stringify({ arena });
    const scalars = /(?<=[:[,])(?:"[^"]*"|\d+)(?!:)/gu;
    const edits = Arr.flatMap(
      [...Str.matchAll(scalars)(text)],
      ({ 0: scalar, index = 0 }) => {
        const swap = Str.startsWith('"')(scalar) ? '"x"' : `1${scalar}`;
        const listed = text[index - 1] !== ":";
        const rest = Str.slice(index + scalar.length)(text);
        return Arr.map(
          [swap, ...(listed ? [`${scalar},"sorryAx"`] : [])],
          (edit) => Str.slice(0, index)(text) + edit + rest
        );
      }
    );
    const { soundness } = arena.groups;
    const original = Arr.map(
      [
        { revision: "r" },
        { corpusSha256: "0" },
        { groups: { ...arena.groups, soundness: { ...soundness, bugs: 1 } } },
        { axioms: [...arena.axioms, "sorryAx"] },
        {
          axiomExceptions: {
            sorryAx: ["init", "init-prelude", "std", "mathlib"],
          },
        },
      ],
      (edit) => JSON.stringify({ arena: { ...arena, ...edit } })
    );
    const pending = new Set([
      { manifest: MANIFEST, pin: text, refused: false },
      { manifest: link, pin: text, refused: true },
      { manifest: copy, pin: text, refused: true },
      ...Arr.map([...original, ...edits], (pin) => ({
        manifest: MANIFEST,
        pin,
        refused: true,
      })),
    ]);
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e03,
      runs: pending.size,
      gen: (t) => t.pick([...pending]),
      prop: (drawn) =>
        Effect.sync(() => {
          assert.isDefined(drawn);
          const { manifest, pin, refused } = drawn;
          const loaded = G.loadCorpus({
            index: "{}",
            manifest,
            pin: decodeManifest(pin).arena,
          });
          assert.isTrue(Result.isFailure(loaded));
          const why = Result.isFailure(loaded) ? loaded.failure : "";
          assert.strictEqual(Str.includes("reviewed")(why), refused, pin);
          pending.delete(drawn);
          completed += 1;
        }),
    });
    fs.rmSync(dir, { recursive: true });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(pending.size, 0);
    assert.strictEqual(completed, 34);
  })
);

it.effect("credits malformed input only in its named case", () =>
  Effect.gen(function* () {
    const malformed = run(1, `${SURROGATE}\n`);
    const pending = new Set(
      Arr.cartesian(
        ["other/name-lone-surrogate", "g/0"],
        [
          malformed,
          { ...malformed, stdout: "x" },
          { ...malformed, stderr: `x${malformed.stderr}` },
          { ...malformed, stderr: `${malformed.stderr}x` },
        ]
      )
    );
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e04,
      runs: pending.size,
      gen: (t) => t.pick([...pending]),
      prop: (drawn) =>
        Effect.sync(() => {
          assert.isDefined(drawn);
          const [name, said] = drawn;
          assert.strictEqual(
            G.classify({ ...said, name }),
            said === malformed && name !== "g/0" ? "reject" : "decline"
          );
          pending.delete(drawn);
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(pending.size, 0);
    assert.strictEqual(completed, 8);
  })
);

const runPython = (args: ReadonlyArray<string>) =>
  Effect.promise(
    () =>
      new Promise<{ readonly stdout: string; readonly stderr: string }>(
        (resolve, reject) => {
          const child = spawn("python3", [...args], {
            stdio: ["ignore", "pipe", "pipe"],
          });
          let stdout = "";
          let stderr = "";
          child.stdout.setEncoding("utf8");
          child.stderr.setEncoding("utf8");
          child.stdout.on("data", (chunk: string) => {
            stdout += chunk;
          });
          child.stderr.on("data", (chunk: string) => {
            stderr += chunk;
          });
          child.on("error", reject);
          child.on("close", () => {
            resolve({ stdout, stderr });
          });
        }
      )
  );

it.live("keeps checker output out of the measurement channel", () =>
  Effect.gen(function* () {
    const forged = '{"instructions":7}';
    const texts = [`${forged}\n`, forged, `${forged}\n{"stdout":"é\\"}\n`, ""];
    const script = 'printf %s "$1"; printf %s "$2" >&2; exit "$3"';
    const counter = path.join(path.dirname(MANIFEST), "counter.py");
    const args = ["-I", counter, "0", "0", "/bin/sh", "-c", script, "sh"];
    const cases = Arr.map(Arr.cartesian(texts, texts), ([out, err], code) => ({
      out,
      err,
      code,
    }));
    const pending = new Set(cases);
    const drawnCases: Array<(typeof cases)[number]> = [];
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e02,
      runs: cases.length,
      gen: (t) => t.pick([...pending]),
      prop: (said) =>
        Effect.sync(() => {
          assert.isDefined(said);
          drawnCases.push(said);
          pending.delete(said);
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(pending.size, 0);
    assert.strictEqual(completed, 16);
    yield* Effect.forEach(
      drawnCases,
      ({ out, err, code }) =>
        Effect.map(runPython([...args, out, err, String(code)]), (r) => {
          const { instructions, ...report } = decodeReport(r.stdout);
          assert.strictEqual(r.stderr, "");
          assert.deepStrictEqual(report, { stdout: out, stderr: err, code });
          assert.notStrictEqual(instructions, 7);
        }),
      { concurrency: 4, discard: true }
    );
  })
);

it.effect("credits every inductive rejection the checker can give", () =>
  Effect.gen(function* () {
    const root = path.join(import.meta.dirname, "../../../..");
    const file = path.join(root, "rust/proofseam-kcheck-core/src/inductive.rs");
    const given = /(?:InvalidInductive\(|,)\s*"([^"]+)",?\s*\)/gu;
    const found = Str.matchAll(given)(fs.readFileSync(file, "utf8"));
    const pending = new Set(Arr.map([...found], (m) => m[1] ?? ""));
    const total = pending.size;
    assert.isTrue(pending.has("incorrect nested impredicativity flag"));
    const uncredited = new Set<string>();
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e05,
      runs: total,
      gen: (t) => ({
        reason: t.pick([...pending]),
        line: t.int(1, 9_999_999),
        noise: t.pick(["x", " ", "\n", "0", "\nwarning: more"]),
      }),
      prop: ({ reason, line, noise }) =>
        Effect.sync(() => {
          assert.isDefined(reason);
          assert.isDefined(noise);
          const said = `error: line ${String(line)}: invalid inductive block: ${reason}`;
          const judge = (stderr: string) => G.classify({ ...run(1), stderr });
          if (judge(`${said}\n`) !== "reject") uncredited.add(reason);
          assert.strictEqual(judge(`${said}${noise}\n`), "decline");
          assert.strictEqual(judge(`${noise}${said}\n`), "decline");
          pending.delete(reason);
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(pending.size, 0);
    assert.strictEqual(completed, total);
    assert.sameMembers(
      [...uncredited],
      ["mixed inductive flag formats", "nested member flag format"]
    );
  })
);
