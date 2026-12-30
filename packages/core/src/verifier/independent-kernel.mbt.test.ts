import { spawn, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, describe, it } from "@effect/vitest";
import { checkTape, encodeTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as IK from "@proofseam/core/verifier/independent-kernel";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as VA from "@proofseam/core/verifier/verdict-axioms";
import * as A from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as N from "effect/Number";
import * as Option from "effect/Option";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { checkTapeRuns } from "../tape-replay.fake.ts";
import { TOOLCHAIN } from "./types.ts";

const h = C.sha256Digest;
const HDR =
  '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}\n';

const bind = (payload: string): Q.LeanExportArtifact => ({
  payload,
  expectedDigest: h(payload),
});

const validExport = (name: string): Q.LeanExportArtifact =>
  bind(
    `${HDR}{"in":1,"str":{"pre":0,"str":"${name}"}}\n{"il":1,"succ":0}\n{"ie":0,"sort":0}\n{"ie":1,"sort":1}\n{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}\n`
  );

const FORBIDDEN_AXIOMS = [
  "sorryAx",
  "Lean.ofReduceBool",
  "Lean.ofReduceNat",
  "Lean.trustCompiler",
  "Custom.forgedAx",
] as const;

const REQUIRED = [
  { kernelId: "nanoda-1", kernelFamily: "nanoda", toolchain: "lean" },
  { kernelId: "con-leche-1", kernelFamily: "con-leche", toolchain: "lean" },
] as const;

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

const kcheckChecker = (command: string): IK.IndependentKernelBinaryChecker => ({
  kind: "proofseam-kcheck",
  kernelId: "kcheck-1",
  kernelFamily: "proofseam-kcheck",
  command,
});

describe("@proofseam/core/verifier quorum, export forgery, and vacuity MBT oracle", () => {
  it.effect(
    "rejects quorum configs with duplicate backend kinds or fewer than two checkers",
    () =>
      Effect.gen(function* () {
        const kinds = A.schema(
          S.Literals(["proofseam-kcheck", "nanoda", "con-leche", "con-ron"])
        );
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x0c_f9e1,
          runs: 80,
          gen: (t) => ({ seed: t.next(), size: t.int(0, 3) }),
          prop: ({ seed, size }) =>
            Effect.gen(function* () {
              const drawn = yield* A.sampleEffect(kinds, {
                seed,
                count: size,
              });
              const checkers = Arr.map(
                drawn,
                (kind, i): IK.IndependentKernelBinaryChecker => ({
                  kind,
                  kernelId: `${kind}-${String(i)}`,
                  kernelFamily: `${kind}-${String(i)}`,
                  command: `/opt/kernels/${kind}`,
                })
              );
              const distinct = new Set(drawn).size === drawn.length;
              const res = IK.checkCfg({ checkers });
              assert.strictEqual(res.ok, distinct && drawn.length >= 2);
              const kcheck = kcheckChecker("/opt/kernels/proofseam-kcheck");
              for (const kind of ["nanoda", "con-leche", "con-ron"] as const)
                for (const kernelId of ["peer-1", kcheck.kernelId])
                  assert.strictEqual(
                    IK.checkCfg({
                      checkers: [
                        kcheck,
                        { ...kcheck, kind, kernelId, kernelFamily: kind },
                      ],
                    }).ok,
                    kernelId === "peer-1"
                  );
              for (const requireCompare of [false, true])
                assert.strictEqual(
                  IK.checkCfg({
                    compareExportPath: "/opt/export.ndjson",
                    checkers: [
                      { ...kcheck, requireCompare },
                      {
                        ...kcheck,
                        kind: "con-leche",
                        kernelId: "peer-1",
                        kernelFamily: "con-leche",
                      },
                    ],
                  }).ok,
                  !requireCompare
                );
              const withKcheck = IK.checkCfg({
                checkers: [
                  kcheckChecker("/opt/kernels/proofseam-kcheck"),
                  ...Arr.filter(checkers, (c) => c.kind !== "proofseam-kcheck"),
                ],
              });
              const others = Arr.dedupe(
                Arr.filter(drawn, (k) => k !== "proofseam-kcheck")
              );
              assert.strictEqual(
                withKcheck.ok,
                others.length >= 1 &&
                  others.length ===
                    Arr.filter(drawn, (k) => k !== "proofseam-kcheck").length
              );
              assert.isFalse(
                IK.checkCfg({
                  checkers: [
                    {
                      ...kcheckChecker("/opt/kernels/proofseam-kcheck"),
                      requireCompare: true,
                    },
                    ...checkers,
                  ],
                }).ok
              );
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 80);
      })
  );

  it.effect(
    "binds the de Bruijn budget to measured TCB LOC rather than checker nominal LOC",
    () =>
      Effect.gen(function* () {
        const peerKinds = ["nanoda", "con-leche", "con-ron"] as const;
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x0b_1d6e,
          runs: 80,
          gen: (t) => ({
            budget: t.int(-5, 2_600),
            measured: t.int(-5, 4_000),
            nominalA: t.int(0, 4) === 0 ? t.int(-2, 0) : t.int(1, 50_000),
            nominalB: t.int(0, 4) === 0 ? t.int(-2, 0) : t.int(1, 50_000),
            omitA: t.int(0, 2) === 0,
            omitB: t.int(0, 2) === 0,
            kindB: t.pick(peerKinds) ?? "nanoda",
          }),
          prop: ({
            budget,
            measured,
            nominalA,
            nominalB,
            omitA,
            omitB,
            kindB,
          }) =>
            Effect.sync(() => {
              const mk = (
                kind: IK.IndependentKernelBinaryKind,
                kernelId: string,
                nominalLoc: number | undefined
              ): IK.IndependentKernelBinaryChecker => ({
                kind,
                kernelId,
                kernelFamily: kernelId,
                command: `/opt/kernels/${kernelId}`,
                ...(nominalLoc === undefined ? {} : { nominalLoc }),
              });
              const checkers = [
                mk(
                  "proofseam-kcheck",
                  "kcheck-1",
                  omitA ? undefined : nominalA
                ),
                mk(kindB, `${kindB}-1`, omitB ? undefined : nominalB),
              ];
              const nominalOk = Arr.every(
                [...(omitA ? [] : [nominalA]), ...(omitB ? [] : [nominalB])],
                (n) => n > 0
              );
              const budgetOk =
                N.between(budget, {
                  minimum: 1,
                  maximum: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
                }) && nominalOk;
              assert.strictEqual(
                IK.checkCfg({ checkers, deBruijnBudgetLoc: budget }).ok,
                budgetOk
              );
              assert.strictEqual(
                IK.measuredTcbFits(measured, budget),
                measured >= 0 &&
                  N.between(budget, {
                    minimum: 1,
                    maximum: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
                  }) &&
                  measured <= budget
              );
              const validCheckers = [
                mk("proofseam-kcheck", "kcheck-1", 50_000),
                mk("nanoda", "nanoda-1", 300),
              ];
              assert.isTrue(IK.checkCfg({ checkers: validCheckers }).ok);
              assert.isTrue(
                IK.checkCfg({
                  checkers: [
                    mk("proofseam-kcheck", "kcheck-1", undefined),
                    mk("nanoda", "nanoda-1", 50_000),
                  ],
                }).ok
              );
              assert.isFalse(
                IK.checkCfg({
                  checkers: validCheckers,
                  deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC + 1,
                }).ok
              );
              assert.isFalse(
                IK.checkCfg({
                  checkers: [
                    mk("proofseam-kcheck", "kcheck-1", 0),
                    mk("nanoda", "nanoda-1", 300),
                  ],
                }).ok
              );
              assert.isFalse(
                IK.checkCfg({
                  checkers: [
                    mk("proofseam-kcheck", "kcheck-1", -1),
                    mk("nanoda", "nanoda-1", 300),
                  ],
                }).ok
              );
              assert.isFalse(
                IK.checkCfg({
                  checkers: [
                    mk("proofseam-kcheck", "kcheck-1", 1.5),
                    mk("nanoda", "nanoda-1", 300),
                  ],
                }).ok
              );
              assert.isFalse(IK.measuredTcbFits(-1, 100));
              assert.isFalse(IK.measuredTcbFits(Number.NaN, 100));
              assert.isFalse(IK.measuredTcbFits(10, 2_201));
              assert.isFalse(IK.measuredTcbFits(10, 0));
              assert.isTrue(IK.measuredTcbFits(2_200, 2_200));
              assert.isFalse(IK.measuredTcbFits(2_201, 2_200));
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 80);
      })
  );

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
    60_000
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
  it.effect(
    "requires one unanimous vote per independent kernel including proofseam-kcheck",
    () =>
      Effect.gen(function* () {
        const required = [
          ...REQUIRED,
          {
            kernelId: "kcheck-1",
            kernelFamily: "proofseam-kcheck",
            toolchain: "lean",
          },
        ];
        const fault = A.schema(S.Literals(["reject", "timeout", "error"]));
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x61_05,
          runs: 60,
          gen: (t) => ({ seed: t.next(), index: t.int(0, 2) }),
          prop: ({ seed, index }) =>
            Effect.gen(function* () {
              const [failure] = yield* A.sampleEffect(fault, {
                seed,
                count: 1,
              });
              assert.isDefined(failure);
              const artifact = validExport(`thm_${String(seed)}`);
              const reports = Arr.map(required, ({ kernelId }) => ({
                kernelId,
                verdict: "accept" as const,
                digest: artifact.expectedDigest,
                axioms: [],
              }));
              const evaluate = (
                votes: ReadonlyArray<typeof Q.NanodaReport.Type>,
                specs: ReadonlyArray<C.QuorumKernelSpec> = required
              ) =>
                Q.evaluateKernelQuorum({
                  artifact,
                  required: specs,
                  reports: votes,
                });
              const duplicate = reports[index];
              assert.isDefined(duplicate);
              assert.strictEqual(evaluate(Arr.reverse(reports)), "Proven");
              assert.strictEqual(
                evaluate(
                  Arr.map(reports, (r, i) =>
                    i === index ? { ...r, verdict: failure } : r
                  )
                ),
                failure === "reject" ? "Disagreement" : "Inconclusive"
              );
              assert.strictEqual(
                evaluate([...reports, duplicate]),
                "Inconclusive"
              );
              assert.strictEqual(
                evaluate(
                  Arr.map(reports, (r, i) =>
                    i === (index + 1) % 3 ? duplicate : r
                  )
                ),
                "Inconclusive"
              );
              assert.strictEqual(
                evaluate(reports.slice(0, 1), required.slice(0, 1)),
                "Inconclusive"
              );
              assert.strictEqual(
                evaluate(
                  reports,
                  Arr.map(required, (r, i) =>
                    i === 0 ? { ...r, kernelFamily: "proofseam-kcheck" } : r
                  )
                ),
                "Inconclusive"
              );
              assert.strictEqual(
                evaluate(
                  reports,
                  Arr.map(required, (r, i) =>
                    i === 0 ? { ...r, kernelId: "kcheck-1" } : r
                  )
                ),
                "Inconclusive"
              );
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 60);
      })
  );

  it.effect(
    "rejects forged exports, prohibited axioms, wildcard approvals, and quorum dissent",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x01ea_2410,
          runs: 120,
          gen: (t) => {
            const name = `thm_${String(t.int(1, 999))}`;
            const badAxiom = t.pick(FORBIDDEN_AXIOMS) ?? "Lean.ofReduceBool";
            const corruption = t.int(0, 6);
            const verdictB =
              t.pick(["reject", "timeout", "error"] as const) ?? "reject";
            return { name, badAxiom, corruption, verdictB };
          },
          prop: ({ name, badAxiom, corruption, verdictB }) =>
            Effect.sync(() => {
              const art = validExport(name);
              assert.isTrue(Q.validateLeanExportArtifact(art));
              const okA = {
                kernelId: "nanoda-1",
                verdict: "accept" as const,
                digest: art.expectedDigest,
                axioms: ["propext"],
              };
              const okB = { ...okA, kernelId: "con-leche-1" };
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: art,
                  required: REQUIRED,
                  reports: [okA, okB],
                }),
                "Proven"
              );
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: art,
                  required: Arr.map(REQUIRED, (k) => ({
                    ...k,
                    kernelFamily: "same",
                  })),
                  reports: [okA, okB],
                }),
                "Inconclusive"
              );
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: art,
                  required: REQUIRED,
                  reports: [okA, { ...okB, axioms: [badAxiom] }],
                }),
                "Rejected"
              );
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: art,
                  required: REQUIRED,
                  reports: [okA, { ...okB, digest: h("forged-digest") }],
                }),
                "Rejected"
              );
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: art,
                  required: REQUIRED,
                  reports: [okA, { ...okB, verdict: verdictB }],
                }),
                verdictB === "reject" ? "Disagreement" : "Inconclusive"
              );
              const forgedPayloads: ReadonlyArray<string> = [
                Str.replace('"3.1.0"', '"9.9.9"')(art.payload),
                Str.replace('"sort":0', '"sort":0,"extra":1')(art.payload),
                `${art.payload}{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}\n`,
                `${HDR}{"in":1,"str":{"pre":0,"str":"${badAxiom}"}}\n{"ie":0,"sort":0}\n{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}\n`,
                Str.slice(0, -10)(art.payload),
                Str.replace('"value":0', '"value":99')(art.payload),
                `${HDR}{"in":1,"str":{"pre":0,"str":"propext"}}\n{"ie":0,"sort":0}\n{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}\n`,
              ];
              const forged = bind(forgedPayloads[corruption] ?? "bad");
              assert.isFalse(Q.validateLeanExportArtifact(forged));
              assert.strictEqual(
                Q.evaluateNanodaQuorum({
                  artifact: forged,
                  required: REQUIRED,
                  reports: [
                    { ...okA, digest: forged.expectedDigest },
                    { ...okB, digest: forged.expectedDigest },
                  ],
                }),
                "Rejected"
              );
              assert.isFalse(
                S.is(VA.VerdictAxiomApproval)({
                  target: name,
                  kind: "axiom",
                  name: "sorryAx",
                  approvedBy: "reviewer",
                  reason: "bypass",
                })
              );
              assert.isFalse(
                S.is(VA.VerdictAxiomApproval)({
                  target: `${name}*`,
                  kind: "extern",
                  name: "ext",
                  approvedBy: "reviewer",
                  reason: "wildcard",
                })
              );
              assert.isTrue(VA.isForbiddenKernelAxiom(`${name}._native.run`));
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 120);
      })
  );

  it.effect(
    "parses all export row shapes with isolated memoized DAG hashes and tamper-checked reuse",
    () =>
      Effect.gen(function* () {
        const hdr = Str.slice(0, -1)(HDR);
        const baseLines = [
          hdr,
          '{"in":1,"str":{"pre":0,"str":"M"}}',
          '{"in":2,"str":{"pre":1,"str":"u"}}',
          '{"in":3,"str":{"pre":1,"str":"v"}}',
          '{"in":4,"num":{"pre":1,"i":0}}',
          '{"in":5,"str":{"pre":1,"str":"T"}}',
          '{"in":6,"str":{"pre":1,"str":"c"}}',
          '{"in":7,"str":{"pre":1,"str":"r"}}',
          '{"in":8,"str":{"pre":1,"str":"d1"}}',
          '{"in":9,"str":{"pre":1,"str":"d2"}}',
          '{"in":10,"str":{"pre":1,"str":"t1"}}',
          '{"in":11,"str":{"pre":1,"str":"t2"}}',
          '{"il":1,"succ":0}',
          '{"il":2,"param":2}',
          '{"il":3,"param":3}',
          '{"il":4,"max":[1,2]}',
          '{"il":5,"imax":[2,3]}',
          '{"ie":0,"sort":0}',
          '{"ie":1,"sort":1}',
          '{"ie":2,"sort":2}',
          '{"ie":3,"sort":3}',
          '{"ie":4,"bvar":0}',
          '{"ie":5,"const":{"name":8,"us":[4]}}',
          '{"ie":6,"app":{"fn":1,"arg":0}}',
          '{"ie":7,"lam":{"name":4,"type":1,"body":4,"binderInfo":"implicit"}}',
          '{"ie":8,"forallE":{"name":4,"type":1,"body":4,"binderInfo":"strictImplicit"}}',
          '{"ie":9,"letE":{"name":4,"type":1,"value":0,"body":4,"nondep":true}}',
          '{"ie":10,"proj":{"typeName":5,"idx":0,"struct":0}}',
          '{"ie":11,"natVal":"42"}',
          '{"ie":12,"strVal":"ok"}',
          '{"ie":13,"mdata":{"data":{"k":"v"},"expr":2}}',
          '{"ie":14,"app":{"fn":13,"arg":3}}',
          '{"ie":15,"lam":{"name":0,"type":2,"body":3,"binderInfo":"instImplicit"}}',
          '{"ie":16,"sort":5}',
        ];
        const inductiveLine =
          '{"inductive":{"ctors":[{"cidx":0,"induct":5,"isUnsafe":false,"levelParams":[],"name":6,"numFields":0,"numParams":0,"type":1}],"recs":[{"all":[5],"isUnsafe":false,"k":false,"levelParams":[],"name":7,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":6,"nfields":0,"rhs":0}],"type":1}],"types":[{"all":[5],"ctors":[6],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":5,"numIndices":0,"numNested":0,"numParams":0,"type":1}]}}';
        const pack = (lines: ReadonlyArray<string>) =>
          bind(`${Arr.join(lines, "\n")}\n`);
        const good = pack([
          ...baseLines,
          inductiveLine,
          '{"def":{"all":[8],"hints":{"regular":1},"levelParams":[2],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"def":{"all":[9],"hints":"abbrev","levelParams":[2,3],"name":9,"safety":"safe","type":15,"value":16}}',
          '{"thm":{"all":[10],"levelParams":[2,3],"name":10,"type":14,"value":0}}',
          '{"thm":{"all":[11],"levelParams":[3,2],"name":11,"type":14,"value":0}}',
        ]);
        const idx = Q.parseLeanExportArtifact({
          artifact: good,
          collectIndex: true,
        });
        assert.isDefined(idx);
        const t1 = idx.decls.get("M.t1");
        const t2 = idx.decls.get("M.t2");
        assert.isDefined(t1);
        assert.isDefined(t2);
        assert.isTrue(t1.kind === "thm" && t2.kind === "thm");
        if (t1.kind === "thm" && t2.kind === "thm")
          assert.notStrictEqual(t1.typeDigest, t2.typeDigest);
        assert.isTrue(Object.isFrozen(t1));
        assert.isTrue(Object.isFrozen(t1.deps));
        idx.theorems.add("M.forged");
        idx.axioms.add("sorryAx");
        idx.decls.clear();
        const slim = Q.parseLeanExportArtifact({
          artifact: good,
          collectIndex: false,
        });
        assert.isDefined(slim);
        assert.strictEqual(slim.decls.size, 0);
        assert.isFalse(slim.theorems.has("M.forged"));
        assert.isFalse(slim.axioms.has("sorryAx"));
        assert.isTrue(
          Q.compareLeanExportStatements({
            actual: good,
            expected: { ...good },
          }).ok
        );
        const mutable = {
          payload: good.payload,
          expectedDigest: good.expectedDigest,
        };
        assert.isTrue(Q.validateLeanExportArtifact(mutable));
        mutable.payload = Str.replace('"42"', '"43"')(mutable.payload);
        assert.isFalse(Q.validateLeanExportArtifact(mutable));
        mutable.payload = good.payload;
        mutable.expectedDigest = h("wrong");
        assert.isFalse(Q.validateLeanExportArtifact(mutable));
        const dupLp = pack([
          ...baseLines,
          inductiveLine,
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[2,2],"name":8,"safety":"safe","type":1,"value":0}}',
        ]);
        assert.isTrue(Q.validateLeanExportArtifact(dupLp));
        assert.isUndefined(
          Q.parseLeanExportArtifact({ artifact: dupLp, collectIndex: true })
        );
        const badRows: ReadonlyArray<string> = [
          '{"def":{"all":[8],"hints":{"regular":-1},"levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"def":{"all":[8],"hints":{"regular":1.5},"levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"def":{"all":[8],"hints":{"regular":100000000000000000000},"levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[],"name":8,"safety":"unsafe","type":1,"value":0}}',
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[],"name":8,"safety":"safe","type":1,"value":0,"extra":1}}',
          '{"ie":17,"natVal":"01"}',
          '{"ie":17,"lam":{"name":0,"type":1,"body":0,"binderInfo":"bad"}}',
          '{"ie":17,"letE":{"name":0,"type":1,"value":0,"body":0,"nondep":"true"}}',
          '{"ie":17,"mdata":{"data":{"":"v"},"expr":0}}',
          '{"ie":17,"mdata":{"data":{"\\ud800":"v"},"expr":0}}',
          '{"ie":17,"mdata":{"data":{"\\udfff":"v"},"expr":0}}',
          '{"ie":17,"__proto__":0}',
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[],"name":8,"safety":"safe","type":1,"value":0},"thm":{"all":[8],"levelParams":[],"name":8,"type":1,"value":0}}',
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[],"levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"def": {"all":[8],"hints":"abbrev","levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"in":12,"str":{"pre":0,"str":"bad.dot"}}',
          '{"il":6,"param":99}',
          '{"thm":{"all":[10],"levelParams":[],"name":10,"type":16,"value":0}}',
        ];
        const def8Line =
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[2],"name":8,"safety":"safe","type":1,"value":0}}';
        const mdataTrailing =
          '{"thm":{"all":[10],"levelParams":[],"name":10,"type":17,"value":0}}';
        for (const validMdata of [
          '{"ie":17,"mdata":{"data":{},"expr":0}}',
          '{"ie":17,"mdata":{"data":{"k":null},"expr":0}}',
          '{"ie":17,"mdata":{"data":{"k":"v"},"expr":0}}',
        ]) {
          const art = pack([
            ...baseLines,
            inductiveLine,
            validMdata,
            def8Line,
            mdataTrailing,
          ]);
          assert.isDefined(
            Q.parseLeanExportArtifact({ artifact: art, collectIndex: true })
          );
          assert.isDefined(
            Q.parseLeanExportArtifact({ artifact: art, collectIndex: false })
          );
        }
        const mdataCompleteCases: ReadonlyArray<string> = [
          '{"ie":17,"mdata":{"data":{"":"v"},"expr":0}}',
          '{"ie":17,"mdata":{"data":{"\\ud800":"v"},"expr":0}}',
          '{"ie":17,"mdata":{"data":{"\\udfff":"v"},"expr":0}}',
          '{"ie":17,"natVal":"01"}',
          '{"ie":17,"lam":{"name":0,"type":1,"body":0,"binderInfo":"bad"}}',
          '{"ie":17,"letE":{"name":0,"type":1,"value":0,"body":0,"nondep":"true"}}',
          '{"ie":17,"__proto__":0}',
        ];
        for (const i of Arr.range(0, mdataCompleteCases.length - 1)) {
          const res = yield* checkTape({
            token: encodeTape([i]),
            gen: (t) =>
              Arr.getUnsafe(
                mdataCompleteCases,
                t.int(0, mdataCompleteCases.length - 1)
              ),
            prop: (bad) =>
              Effect.sync(() => {
                const art = pack([
                  ...baseLines,
                  inductiveLine,
                  bad,
                  def8Line,
                  mdataTrailing,
                ]);
                assert.isUndefined(
                  Q.parseLeanExportArtifact({
                    artifact: art,
                    collectIndex: true,
                  })
                );
                assert.isUndefined(
                  Q.parseLeanExportArtifact({
                    artifact: art,
                    collectIndex: false,
                  })
                );
              }),
          });
          assert.strictEqual(res._tag, "Passed", JSON.stringify(res));
        }
        for (const i of Arr.range(0, badRows.length - 1)) {
          const res = yield* checkTape({
            token: encodeTape([i]),
            gen: (t) => Arr.getUnsafe(badRows, t.int(0, badRows.length - 1)),
            prop: (bad) =>
              Effect.sync(() => {
                const art = pack([...baseLines, inductiveLine, bad]);
                assert.isUndefined(
                  Q.parseLeanExportArtifact({
                    artifact: art,
                    collectIndex: true,
                  })
                );
                assert.isUndefined(
                  Q.parseLeanExportArtifact({
                    artifact: art,
                    collectIndex: false,
                  })
                );
              }),
          });
          assert.strictEqual(res._tag, "Passed", JSON.stringify(res));
        }
      })
  );
});

const peers = ["nanoda", "con-leche", "con-ron"] as const;
const outputFor = (kind: (typeof peers)[number], n: string) =>
  kind === "nanoda"
    ? `Checked ${n} declarations with no errors\n`
    : `${kind}: accepted ${n} declarations (--verified)\n`;

it.effect(
  "requires the complete checker-specific success line and clean termination",
  () =>
    Effect.gen(function* () {
      const result = yield* exhaustive({
        axes: {
          kind: peers,
          count: ["1", "32", "1000000"],
          code: [0, 1, 2, 3],
          stderr: ["", " ", "note\n"],
        },
        prop: ({ kind, count, code, stderr }) =>
          Effect.sync(() => {
            const line = outputFor(kind, count);
            const dig = h(line);
            const cases = [
              ...Arr.map(peers, (peer) => outputFor(peer, count)),
              "",
              "ok\n",
              '{"verdict":"accept"}\n',
              Str.trim(line),
              Str.slice(0, -4)(line),
              ` ${line}`,
              `${line}\n`,
              `${line}${line}`,
              `note\n${line}`,
              `${line}note\n`,
              outputFor(kind, "0"),
              outputFor(kind, "01"),
              outputFor(kind, "-1"),
              Str.replace("--verified", "--trusted")(line),
            ];
            for (const raw of cases) {
              const parsed = IK.parseOut({
                kind,
                raw,
                stderr,
                code,
                dig,
                axioms: ["propext"],
              });
              const accepted = raw === line && code === 0 && stderr === "";
              assert.strictEqual(
                parsed.verdict === "accept",
                accepted,
                `${kind} ${raw}`
              );
              assert.strictEqual(parsed.digest, dig);
              assert.deepStrictEqual(parsed.axioms, ["propext"]);
            }
          }),
      });
      assert.strictEqual(result.runs, 108);
    })
);

it.live(
  "matches all three pinned checker binaries on generated declaration streams",
  () =>
    Effect.gen(function* () {
      const dir = fs.mkdtempSync(path.join(os.tmpdir(), "ps-checkers-"));
      try {
        const bin = path.join(
          process.env.ELAN_HOME ?? path.join(os.homedir(), ".elan"),
          "toolchains",
          Str.replace(":", "---")(Str.replace("/", "--")(TOOLCHAIN)),
          "bin"
        );
        const result = yield* exhaustive({
          axes: { kind: peers, name: ["First", "Second"], jobs: [1, 2] },
          prop: ({ kind, name, jobs }) =>
            Effect.sync(() => {
              const art = validExport(name);
              const file = path.join(dir, "export.ndjson");
              fs.writeFileSync(file, art.payload);
              const config = path.join(dir, "nanoda-0.json");
              fs.writeFileSync(config, IK.nanodaConfig({ path: file, jobs }));
              const command = path.join(
                bin,
                kind === "nanoda" ? "nanoda_bin" : kind
              );
              const args = IK.checkerArgs({
                ch: { kind, kernelId: kind, kernelFamily: kind, command, jobs },
                dir,
                index: 0,
                exportPath: file,
                threads: jobs,
              });
              const run = spawnSync(command, args, {
                encoding: "utf8",
                env: { PATH: "/usr/bin:/bin" },
              });
              assert.strictEqual(
                run.status,
                0,
                run.error?.message ?? run.stderr
              );
              assert.strictEqual(run.stdout, outputFor(kind, "1"));
              assert.strictEqual(run.stderr, "");
              assert.strictEqual(
                IK.parseOut({
                  kind,
                  raw: run.stdout,
                  code: run.status ?? -1,
                  stderr: run.stderr,
                  dig: art.expectedDigest,
                  axioms: [],
                }).verdict,
                "accept"
              );
            }),
        });
        assert.strictEqual(result.runs, 12);
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }),
  120_000
);

it.effect(
  "allows only complete con-leche statistics with successful output",
  () =>
    Effect.gen(function* () {
      const phases =
        "con-leche: stats: phases: parse 0.0s (index 0.0s), check 0.0s\n";
      const single =
        "con-leche: stats: check (one worker): 0.001s wall, 1 worker, 12 records, busy 0.001s (70.2%)\n";
      const pool =
        "con-leche: stats: check pool: 0.002s wall, 2 workers, 12 records, busy 0.002s (47.3%); tail 0.000s after the last start, 2 busy then, 0.000s worker-time in it (43.6%)\n";
      const rss = "con-leche: stats: peak RSS 0.01 GiB\n";
      const result = yield* exhaustive({
        axes: {
          kind: peers,
          code: [0, 1],
          complete: [true, false],
          stats: [
            phases,
            single,
            pool,
            rss,
            phases + single + rss,
            phases + pool + rss,
          ],
        },
        prop: ({ kind, code, complete, stats }) =>
          Effect.sync(() => {
            const line = outputFor(kind, "1");
            const raw = complete ? line : line + "other\n";
            for (const stderr of [
              stats,
              Str.slice(0, -1)(stats),
              Str.slice(0, -1)(stats) + "x",
              "note\n" + stats,
              stats + "con-leche: stats: other\n",
              stats + "\n",
              phases + "warning\n" + rss,
              "con-leche: stats: peak RSS 0x01 GiB\n",
            ]) {
              const parsed = IK.parseOut({
                kind,
                code,
                raw,
                stderr,
                dig: h(line),
                axioms: [],
              });
              const ok =
                kind === "con-leche" &&
                code === 0 &&
                complete &&
                stderr === stats;
              assert.strictEqual(parsed.verdict === "accept", ok, stderr);
              if (!ok) {
                const detail = parsed.detail ?? "";
                assert.include(detail, kind);
                assert.include(detail, Str.trim(outputFor(kind, "N")));
                assert.include(detail, "4.36.0");
                assert.include(detail, "4.37.0");
              }
            }
          }),
      });
      assert.strictEqual(result.runs, 72);
    })
);
