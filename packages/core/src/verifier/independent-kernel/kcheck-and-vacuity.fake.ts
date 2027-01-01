import { spawn } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import type * as C from "@proofseam/core/contract";
import * as IK from "@proofseam/core/verifier/independent-kernel";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as A from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import {
  FORBIDDEN_AXIOMS,
  h,
  kcheckChecker,
  REQUIRED,
  validExport,
} from "./fixtures.fake.ts";

const MUTATION_CLASSES: ReadonlyArray<VG.MutationClass> = [
  "dropHypothesis",
  "flipComparison",
  "swapConstant",
  "negateConclusion",
];

const OUTCOMES: ReadonlyArray<VG.MutationOutcome> = [
  "killed",
  "survived",
  "timeout",
  "error",
];

const FATES = {
  killed: "sound",
  survived: "vacuous",
  timeout: "inconclusive",
  error: "inconclusive",
  missing: "inconclusive",
} as const;
const FATE_KEYS = [...OUTCOMES, "missing"] as const;
const mutant = (
  id: string,
  fate: keyof typeof FATES,
  kind: VG.MutationClass = "dropHypothesis"
) => ({
  spec: { target: "t", kind, sourceHash: h("src"), mutantHash: h(id) },
  fate,
});
const LEDGERS = [
  [],
  ...Arr.flatMap(MUTATION_CLASSES, (kind) =>
    Arr.map(FATE_KEYS, (fate) => [mutant("a", fate, kind)])
  ),
  ...Arr.map(FATE_KEYS, (fate) => [mutant("a", "killed"), mutant("b", fate)]),
];

const PERMITTED_AXIOMS = Q.NANODA_STRICT_AXIOM_CONFIG.permitted_axioms;

const FAKE_KCHECK =
  '#!/bin/sh\nprintf "%s" "$KC_OUT"\nprintf "%s" "$KC_ERR" >&2\nif [ -n "$KC_SIG" ]; then kill -s "$KC_SIG" $$; fi\nexit "$KC_CODE"\n';

const kcheckLine = (decls: number, axioms: number) =>
  `ok format=3.1.0 lean=4.36.0 names=4 levels=2 exprs=3 decls=${String(decls)} axioms=${String(axioms)} defs=1 thms=0 opaques=0 quots=0 inductives=0 ctors=0 recs=0\n`;

const STDOUT_SHAPES = [
  "valid",
  "count-mismatch",
  "zero-decls",
  "multi-line",
  "malformed",
  "empty",
] as const;

const TERMINATIONS = ["0", "1", "2", "3", "SIGTERM", "SIGKILL"] as const;

export const registerKcheckAndVacuityTests = (): void => {
  it.live(
    "maps proofseam-kcheck exits, stdout, stderr, and axiom policy to fail-closed quorum votes",
    () =>
      Effect.gen(function* () {
        const dir = fs.mkdtempSync(path.join(os.tmpdir(), "ps-kcheck-mbt-"));
        const bin = path.join(dir, "proofseam-kcheck");
        fs.writeFileSync(bin, FAKE_KCHECK, { mode: 0o755 });
        const axiomSet = A.schema(
          S.Array(S.Literals(["propext", "Classical.choice", "Quot.sound"]))
        );
        const runFake = (args: ReadonlyArray<string>, env: NodeJS.ProcessEnv) =>
          Effect.promise(
            () =>
              new Promise<{
                readonly status: number | null;
                readonly signal: NodeJS.Signals | null;
                readonly stdout: string;
                readonly stderr: string;
              }>((resolve, reject) => {
                const child = spawn(bin, [...args], {
                  env,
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
                child.on("close", (status, signal) => {
                  resolve({ status, signal, stdout, stderr });
                });
              })
          );
        let completed = 0;
        yield* checkTapeRuns({
          seed: 0x6b_c4e3,
          runs: 120,
          concurrency: 8,
          gen: (t) => ({
            seed: t.next(),
            term: t.int(0, 1) === 0 ? "0" : (t.pick(TERMINATIONS) ?? "0"),
            shape: t.pick(STDOUT_SHAPES) ?? "valid",
            noisy: t.int(0, 3) === 0,
            forbidden:
              t.int(0, 4) === 0 ? (t.pick(FORBIDDEN_AXIOMS) ?? "sorryAx") : "",
          }),
          prop: ({ seed, term, shape, noisy, forbidden }) =>
            Effect.gen(function* () {
              const [drawn] = yield* A.sampleEffect(axiomSet, {
                seed,
                count: 1,
              });
              assert.isDefined(drawn);
              const permitted = Arr.dedupe(drawn);
              const ax =
                forbidden === "" ? permitted : [...permitted, forbidden];
              const art = validExport(`thm_${String(seed)}`);
              const expPath = path.join(dir, "export.ndjson");
              const args = IK.checkerArgs({
                ch: kcheckChecker(bin),
                dir,
                index: 0,
                exportPath: expPath,
                threads: 4,
              });
              assert.deepStrictEqual(args, [
                "--strict-axioms",
                ...Arr.flatMap(PERMITTED_AXIOMS, (a) => ["--allow-axiom", a]),
                expPath,
              ]);
              const stdout = {
                valid: kcheckLine(3, ax.length),
                "count-mismatch": kcheckLine(3, ax.length + 1),
                "zero-decls": kcheckLine(0, ax.length),
                "multi-line": `${kcheckLine(3, ax.length)}${kcheckLine(3, ax.length)}`,
                malformed: `{"verdict":"accept","axioms":${String(ax.length)}}\n`,
                empty: "",
              }[shape];
              const signal = Str.startsWith("SIG")(term) ? term : "";
              const run = yield* runFake(args, {
                KC_OUT: stdout,
                KC_ERR: noisy ? "warning: slow path\n" : "",
                KC_SIG: Str.slice(3)(signal),
                KC_CODE: signal === "" ? term : "0",
              });
              const code =
                run.status ??
                128 +
                  (signal === "SIGKILL"
                    ? os.constants.signals.SIGKILL
                    : os.constants.signals.SIGTERM);
              assert.strictEqual(run.signal ?? "", signal);
              const p = IK.parseOut({
                kind: "proofseam-kcheck",
                code,
                raw: run.stdout,
                stderr: run.stderr,
                dig: art.expectedDigest,
                axioms: ax,
              });
              const accepts =
                code === 0 && !noisy && forbidden === "" && shape === "valid";
              let expected: C.QuorumCheckerVerdict = "error";
              if (accepts) expected = "accept";
              else if (code === 1) expected = "reject";
              assert.strictEqual(p.verdict, expected);
              assert.strictEqual(p.digest, art.expectedDigest);
              assert.deepStrictEqual(p.axioms, ax);
              assert.strictEqual(
                p.detail === "unexpected-axiom",
                code === 3 || (code === 0 && !noisy && forbidden !== "")
              );
              const peer = {
                kernelId: "nanoda-1",
                verdict: "accept" as const,
                digest: art.expectedDigest,
                axioms: ax,
              };
              const outcome = Q.evaluateKernelQuorum({
                artifact: art,
                required: [
                  REQUIRED[0],
                  {
                    kernelId: "kcheck-1",
                    kernelFamily: "proofseam-kcheck",
                    toolchain: "lean",
                  },
                ],
                reports: [
                  peer,
                  {
                    kernelId: "kcheck-1",
                    verdict: p.verdict,
                    digest: p.digest,
                    axioms: [...p.axioms],
                  },
                ],
              });
              if (forbidden !== "") assert.strictEqual(outcome, "Rejected");
              else if (accepts) assert.strictEqual(outcome, "Proven");
              else if (code === 1) assert.strictEqual(outcome, "Disagreement");
              else assert.strictEqual(outcome, "Inconclusive");
              completed += 1;
            }),
        });
        fs.rmSync(dir, { recursive: true, force: true });
        assert.strictEqual(completed, 120);
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "enforces vacuity gate precedence, non-negation requirement, and tamper-evident digests",
    () =>
      Effect.gen(function* () {
        const pending = new Set(LEDGERS);
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x0ac0_7a1e,
          runs: 120,
          gen: (t) => {
            const count = t.int(1, 4);
            const required = Arr.makeBy(count, (i) => ({
              target: "t",
              kind:
                MUTATION_CLASSES[t.int(0, MUTATION_CLASSES.length - 1)] ??
                "negateConclusion",
              sourceHash: h("src"),
              mutantHash: h(`m-${String(i)}-${String(t.int(0, 999))}`),
            }));
            const results = Arr.map(required, (spec) => ({
              spec,
              outcome: OUTCOMES[t.int(0, OUTCOMES.length - 1)] ?? "error",
            }));
            const lost = t.int(0, count - 1);
            return { required, results, lost, sample: t.pick([...pending]) };
          },
          prop: ({ required: specs, results: drawn, lost, sample }) =>
            Effect.sync(() => {
              const plan = Arr.map(drawn, ({ spec, outcome }) => ({
                spec,
                fate: outcome,
              }));
              const partial = Arr.map(plan, (m, i) =>
                i === lost ? { ...m, fate: "missing" as const } : m
              );
              assert.deepStrictEqual(
                Arr.map(plan, (m) => m.spec),
                specs
              );
              for (const mutants of [plan, partial, sample ?? []]) {
                const required = Arr.map(mutants, (m) => m.spec);
                const results = Arr.flatMap(
                  mutants,
                  ({ spec, fate: outcome }) =>
                    outcome === "missing" ? [] : [{ spec, outcome }]
                );
                const digest = VG.computeMutationLedgerDigest({
                  required,
                  results,
                });
                assert.strictEqual(
                  digest,
                  VG.computeMutationLedgerDigest({
                    required: Arr.reverse(required),
                    results: Arr.reverse(results),
                  })
                );
                const reached = new Set<VG.VacuityVerdict>(
                  Arr.map(mutants, (m) => FATES[m.fate])
                );
                if (Arr.every(required, (m) => m.kind === "negateConclusion"))
                  reached.add("inconclusive");
                const verdict = Option.getOrUndefined(
                  Arr.findFirst(
                    ["vacuous", "inconclusive", "sound"] as const,
                    (v) => reached.has(v)
                  )
                );
                const other = h("tampered");
                for (const [seal, expected] of [
                  [{ digest }, verdict],
                  [{ digest, expectedDigest: digest }, verdict],
                  [{ digest: undefined }, "inconclusive"],
                  [
                    { digest: undefined, expectedDigest: digest },
                    "inconclusive",
                  ],
                  [{ digest: other }, "inconclusive"],
                  [{ digest: other, expectedDigest: digest }, "inconclusive"],
                  [{ digest, expectedDigest: other }, "inconclusive"],
                ] as const)
                  assert.strictEqual(
                    VG.evaluateVacuityGate({ required, results, ...seal }),
                    expected
                  );
              }
              if (sample !== undefined) pending.delete(sample);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 120);
        assert.strictEqual(pending.size, 0);
      })
  );
};
