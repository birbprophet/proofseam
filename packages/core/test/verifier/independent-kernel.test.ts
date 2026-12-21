import { spawnSync } from "node:child_process";
import {
  chmodSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { delimiter, join } from "node:path";

import { NodeServices } from "@effect/platform-node";
import { afterAll, assert, beforeAll, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const LIN_STRICT =
  process.platform === "linux" &&
  (process.env.CI === "true" || process.env.PROOFSEAM_REQUIRE_SANDBOX === "1");
const LIN_MODE: V.SandboxMode = LIN_STRICT ? "strict" : "auto";
const MODE: V.SandboxMode = process.platform === "darwin" ? "off" : LIN_MODE;
const OK_SRC = "theorem t : True := trivial\n";
const INTRO_SRC = "theorem t : True := True.intro\n";
const MISMATCH_SRC = "theorem t : 1 = 1 := rfl\n";
const TWO_SRC = "theorem t1 : True := trivial\ntheorem t2 : True := trivial\n";
const VAC_SRC = "theorem v (h : False) : False := h\n";
const OK_REQ: V.VerifyRequest = {
  moduleName: "ps.m",
  specHash: "unpinned",
  sourcePath: "ps/m.lean",
};
const TWO_REQ: V.VerifyRequest = {
  moduleName: "ps.two",
  specHash: "unpinned",
  sourcePath: "ps/two.lean",
};
const VAC_REQ: V.VerifyRequest = {
  moduleName: "ps.v",
  specHash: "unpinned",
  sourcePath: "ps/v.lean",
};

const elanHome = process.env.ELAN_HOME ?? join(homedir(), ".elan");
const elanBin = join(elanHome, "bin");
const leanTcBin = join(elanHome, V.KERNEL_PIN.elanBinDir);

const NanodaCfg = Schema.Struct({
  permitted_axioms: Schema.Array(Schema.String),
  unpermitted_axiom_hard_error: Schema.Boolean,
  use_stdin: Schema.Boolean,
  export_file_path: Schema.String,
});
const decodeNanodaCfg = Schema.decodeUnknownSync(
  Schema.fromJsonString(NanodaCfg)
);

const writeStub = (name: string, body: string): string => {
  const path = join(stubDir, name);
  writeFileSync(path, `#!/bin/sh\n${body}\n`);
  chmodSync(path, 0o755);
  return path;
};

let fixtureDir = "";
let stubDir = "";
let validExport: Q.LeanExportArtifact;
let introExport: Q.LeanExportArtifact;
let mismatchExport: Q.LeanExportArtifact;
let stubs: ReturnType<typeof makeStubs>;
let driverCache: V.LeanDriverCache;

const makeStubs = () => ({
  accept: writeStub("accept.sh", 'printf "ok\\n"\nexit 0'),
  reject: writeStub("reject.sh", 'printf "rejected\\n"\nexit 1'),
  decline: writeStub("decline.sh", 'printf "declined\\n"\nexit 2'),
  usageErr: writeStub("usage-err.sh", 'printf "usage\\n"\nexit 3'),
  sleep: writeStub("sleep.sh", "sleep 5\nexit 0"),
  corruptExp: writeStub("corrupt-exp.sh", 'printf "not-json\\n"\nexit 0'),
  badAxiom: writeStub(
    "bad-axiom.sh",
    'printf \'{"verdict":"accept","axioms":["sorryAx"]}\\n\'\nexit 0'
  ),
  badDigest: writeStub(
    "bad-digest.sh",
    `printf '{"verdict":"accept","digest":"${C.sha256Digest("wrong")}"}\\n'\nexit 0`
  ),
  badJson: writeStub(
    "bad-json.sh",
    'printf \'{"digest":"not-a-sha"}\\n\'\nexit 0'
  ),
  panicAccept: writeStub(
    "panic-accept.sh",
    'printf \'{"verdict":"accept"}\\n\'\nexit 101'
  ),
  silentAccept: writeStub("silent-accept.sh", "exit 0"),
  cdnCheck: writeStub(
    "cdn-check.sh",
    'if [ "$SLEAN_CDN" = "0" ]; then exit 0; else printf "SLEAN_CDN=$SLEAN_CDN\\n" >&2; exit 9; fi'
  ),
});

beforeAll(() => {
  driverCache = V.makeLeanDriverCache();
  fixtureDir = mkdtempSync(join(tmpdir(), "ps-ik-fix-"));
  stubDir = mkdtempSync(join(tmpdir(), "ps-ik-bin-"));
  mkdirSync(join(fixtureDir, "ps"), { recursive: true });
  writeFileSync(join(fixtureDir, "ps", "m.lean"), OK_SRC);
  writeFileSync(join(fixtureDir, "ps", "mi.lean"), INTRO_SRC);
  writeFileSync(join(fixtureDir, "ps", "mm.lean"), MISMATCH_SRC);
  writeFileSync(join(fixtureDir, "ps", "two.lean"), TWO_SRC);
  writeFileSync(join(fixtureDir, "ps", "v.lean"), VAC_SRC);

  const env = {
    ...process.env,
    PATH: `${leanTcBin}${delimiter}${elanBin}${delimiter}${process.env.PATH ?? ""}`,
    LEAN_PATH: fixtureDir,
  };
  const buildExport = (mod: string, rel: string): Q.LeanExportArtifact => {
    const compiled = spawnSync(
      join(leanTcBin, "lean"),
      ["-o", join(fixtureDir, `${rel}.olean`), join(fixtureDir, `${rel}.lean`)],
      { cwd: fixtureDir, env, encoding: "utf8" }
    );
    assert.strictEqual(compiled.status, 0, compiled.stderr);
    const exported = spawnSync(
      join(leanTcBin, "leanexport"),
      [mod, "--", "t"],
      { cwd: fixtureDir, env, encoding: "utf8" }
    );
    assert.strictEqual(exported.status, 0, exported.stderr);
    const art = {
      payload: exported.stdout,
      expectedDigest: C.sha256Digest(exported.stdout),
    };
    assert.isTrue(Q.validateLeanExportArtifact(art));
    return art;
  };
  validExport = buildExport("ps.m", "ps/m");
  introExport = buildExport("ps.mi", "ps/mi");
  mismatchExport = buildExport("ps.mm", "ps/mm");

  stubs = makeStubs();
});

afterAll(() => {
  driverCache.dispose();
  if (fixtureDir) rmSync(fixtureDir, { recursive: true, force: true });
  if (stubDir) rmSync(stubDir, { recursive: true, force: true });
});

interface SpawnRecord {
  readonly command: string;
  readonly args: ReadonlyArray<string>;
  readonly env: ReadonlyMap<string, string | undefined>;
  readonly nanodaConfig?: typeof NanodaCfg.Type | undefined;
}

const isStr = (x: unknown): x is string => typeof x === "string";

const readEnvEntries = (
  args: ReadonlyArray<string>,
  sep: number,
  baseEnv: Readonly<Record<string, unknown>>
): ReadonlyMap<string, string | undefined> => {
  const entries = new Map<string, string | undefined>();
  for (const [k, v] of Rec.toEntries(baseEnv)) {
    if (typeof v === "string") entries.set(k, v);
  }
  if (sep < 0) return entries;
  const pairs = Arr.flatMap(Arr.range(0, sep - 1), (i) =>
    args[i] === "--setenv" ? [[args[i + 1] ?? "", args[i + 2]] as const] : []
  );
  for (const [k, v] of pairs) entries.set(k, v);
  return entries;
};

const recordingLayer = (records: Array<SpawnRecord>) =>
  Layer.effect(
    CPS.ChildProcessSpawner,
    Effect.map(CPS.ChildProcessSpawner, (base) =>
      CPS.make((cmd) => {
        if (cmd._tag === "StandardCommand") {
          const args = Arr.filter(cmd.args, isStr);
          const sep = args.lastIndexOf("--");
          const innerArgs =
            sep >= 0 ? args.slice(sep + 1) : [cmd.command, ...args];
          const innerCmd = innerArgs[0] ?? cmd.command;
          const env = readEnvEntries(args, sep, cmd.options.env ?? {});
          const lastArg = innerArgs[innerArgs.length - 1];
          const nanodaConfig =
            lastArg !== undefined &&
            Str.endsWith(".json")(lastArg) &&
            Str.includes("nanoda-")(lastArg)
              ? decodeNanodaCfg(readFileSync(lastArg, "utf8"))
              : undefined;
          records.push({
            command: innerCmd,
            args: innerArgs.slice(1),
            env,
            nanodaConfig,
          });
        }
        return base.spawn(cmd);
      })
    )
  );

const makeLayer = (
  ov: Partial<V.IndependentKernelVerifierConfig> & {
    readonly checkers: ReadonlyArray<V.IndependentKernelChecker>;
  },
  records?: Array<SpawnRecord>
) => {
  const base = V.makeIndependentKernelVerifierLayer({
    projectDir: fixtureDir,
    workspaceDir: fixtureDir,
    sandboxMode: MODE,
    driverCache,
    ...ov,
  });
  return (
    records ? base.pipe(Layer.provide(recordingLayer(records))) : base
  ).pipe(Layer.provide(NodeServices.layer));
};

const runVerify = (
  layer: Layer.Layer<V.VerifierBackend>,
  req: V.VerifyRequest = OK_REQ
) =>
  Effect.exit(
    Effect.flatMap(V.VerifierBackend, (b) => b.verifyModule(req)).pipe(
      Effect.provide(layer)
    )
  );

const runAudit = (
  layer: Layer.Layer<V.VerifierBackend>,
  req: V.VerifyRequest = OK_REQ
) =>
  Effect.exit(
    Effect.flatMap(V.VerifierBackend, (b) => b.auditModule(req)).pipe(
      Effect.provide(layer)
    )
  );

const ok = <A>(exit: Exit.Exit<A, unknown>): A =>
  Exit.isSuccess(exit)
    ? exit.value
    : assert.fail(String(Cause.squash(exit.cause)));

const failCode = (
  exit: Exit.Exit<unknown, unknown>,
  code: V.VerifierDiagnosticCode,
  re?: RegExp
) => {
  if (!Exit.isFailure(exit)) assert.fail("expected failure");
  const err = Cause.squash(exit.cause);
  if (!Schema.is(V.VerifierError)(err)) assert.fail(String(err));
  assert.strictEqual(err.backend, "independent-kernel");
  assert.strictEqual(err.code, code, err.message);
  if (re) assert.match(err.message, re);
};

const nanodaChecker = (
  command = stubs.accept,
  tcbLoc = 900
): V.IndependentKernelChecker => ({
  kind: "nanoda",
  kernelId: "nanoda-1",
  kernelFamily: "nanoda",
  command,
  tcbLoc,
});

const conLecheChecker = (
  command = stubs.accept,
  tcbLoc = 1200
): V.IndependentKernelChecker => ({
  kind: "con-leche",
  kernelId: "con-leche-1",
  kernelFamily: "con-leche",
  command,
  tcbLoc,
});

const pairCheckers = (nanodaCmd = stubs.accept, conCmd = stubs.accept) => [
  nanodaChecker(nanodaCmd),
  conLecheChecker(conCmd),
];

describe("@proofseam/core/verifier independent-kernel quorum backend (#20 Layer C)", () => {
  describe.concurrent("parallel quorum checks", () => {
    it.live(
      "verifies live Lean 4 export via unanimous nanoda + con-leche compare quorum",
      () =>
        Effect.gen(function* () {
          const records: Array<SpawnRecord> = [];
          const receipt = ok(
            yield* runVerify(
              makeLayer(
                {
                  checkers: pairCheckers(),
                  compareArtifact: validExport,
                  requireCompare: true,
                  meanBeanTcbLoc: 1100,
                },
                records
              )
            )
          );
          assert.strictEqual(receipt.backend, "independent-kernel");
          assert.strictEqual(receipt.mode, "strict");
          assert.isTrue(C.withinAuditBudget(receipt));
          assert.strictEqual(
            receipt.deBruijnBudgetLoc,
            C.DEFAULT_DE_BRUIJN_BUDGET_LOC
          );
          assert.strictEqual(receipt.claims.length, 1);
          assert.strictEqual(receipt.claims[0]?.status, "proven");
          assert.match(
            receipt.claims[0]?.evidence ?? "",
            /quorum=proven\(nanoda-1,con-leche-1\); families=nanoda,con-leche; export=sha256:[a-f0-9]{64}; compare=matched\(con-leche-1\); checkerTcbLoc=1200\/2200/u
          );
          const nanodaCall = Arr.findFirst(
            records,
            (r) => r.nanodaConfig !== undefined
          );
          assert.isTrue(Option.isSome(nanodaCall));
          if (Option.isSome(nanodaCall) && nanodaCall.value.nanodaConfig) {
            assert.deepStrictEqual(
              nanodaCall.value.nanodaConfig.permitted_axioms,
              ["propext", "Classical.choice", "Quot.sound"]
            );
            assert.strictEqual(
              nanodaCall.value.nanodaConfig.unpermitted_axiom_hard_error,
              true
            );
            assert.strictEqual(nanodaCall.value.nanodaConfig.use_stdin, false);
          }
          const conCall = Arr.findFirst(
            records,
            (r) => r.command === stubs.accept && r.nanodaConfig === undefined
          );
          assert.isTrue(Option.isSome(conCall));
          if (Option.isSome(conCall)) {
            assert.isTrue(Arr.contains(conCall.value.args, "--verified"));
            assert.isFalse(Arr.contains(conCall.value.args, "--compare"));
            assert.isTrue(
              Arr.some(conCall.value.args, Str.startsWith("--jobs="))
            );
          }
        })
    );

    it.live(
      "accepts live unanimous quorum with WasmKernelReplayPool + con-ron",
      () =>
        Effect.gen(function* () {
          const replay = yield* Q.makeWasmKernelReplayPool(
            Effect.succeed({
              replay: () => Effect.succeed("accept" as const),
              drop: Effect.void,
            })
          );
          const receipt = ok(
            yield* runVerify(
              makeLayer({
                checkers: [
                  {
                    kind: "wasm",
                    kernelId: "wasm-1",
                    kernelFamily: "lean-wasm",
                    replay,
                    tcbLoc: 500,
                  },
                  {
                    kind: "con-ron",
                    kernelId: "con-ron-1",
                    kernelFamily: "con-ron",
                    command: stubs.accept,
                    tcbLoc: 1200,
                  },
                ],
              })
            )
          );
          assert.strictEqual(receipt.backend, "independent-kernel");
          assert.strictEqual(receipt.claims[0]?.status, "proven");
          assert.match(
            receipt.claims[0]?.evidence ?? "",
            /families=lean-wasm,con-ron/u
          );
        })
    );

    it.live("fails closed on single checker and same kernel family", () =>
      Effect.gen(function* () {
        failCode(
          yield* runVerify(makeLayer({ checkers: [nanodaChecker()] })),
          "process-failed",
          /Inconclusive/u
        );
        failCode(
          yield* runVerify(
            makeLayer({
              checkers: [
                {
                  kind: "nanoda",
                  kernelId: "n1",
                  kernelFamily: "nanoda",
                  command: stubs.accept,
                  tcbLoc: 900,
                },
                {
                  kind: "nanoda",
                  kernelId: "n2",
                  kernelFamily: "nanoda",
                  command: stubs.accept,
                  tcbLoc: 900,
                },
              ],
            })
          ),
          "process-failed",
          /Inconclusive/u
        );
      })
    );

    it.live("fails closed on unanimous reject and checker disagreement", () =>
      Effect.gen(function* () {
        failCode(
          yield* runVerify(
            makeLayer({ checkers: pairCheckers(stubs.reject, stubs.reject) })
          ),
          "process-failed",
          /Rejected/u
        );
        failCode(
          yield* runVerify(
            makeLayer({ checkers: pairCheckers(stubs.accept, stubs.reject) })
          ),
          "spoofing",
          /Disagreement/u
        );
        failCode(
          yield* runVerify(
            makeLayer({ checkers: pairCheckers(stubs.accept, stubs.decline) })
          ),
          "spoofing",
          /Disagreement/u
        );
      })
    );

    it.live(
      "fails closed on missing checker binary, usage error, and timeout",
      () =>
        Effect.gen(function* () {
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: pairCheckers(
                  stubs.accept,
                  join(stubDir, "does-not-exist")
                ),
              })
            ),
            "process-failed",
            /Inconclusive/u
          );
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: pairCheckers(stubs.accept, stubs.usageErr),
              })
            ),
            "process-failed",
            /Inconclusive/u
          );
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: pairCheckers(stubs.accept, stubs.sleep),
                checkerTimeoutMs: 150,
              })
            ),
            "timeout",
            /Inconclusive/u
          );
        })
    );

    it.live(
      "fails closed on corrupted export and mismatched compare statement",
      () =>
        Effect.gen(function* () {
          const expRecords: Array<SpawnRecord> = [];
          failCode(
            yield* runVerify(
              makeLayer(
                {
                  checkers: pairCheckers(),
                  leanExportCommand: stubs.corruptExp,
                },
                expRecords
              )
            ),
            "spoofing",
            /Corrupted/u
          );
          assert.isFalse(
            Arr.some(expRecords, (r) => r.command === stubs.accept)
          );
          const mmRec: Array<SpawnRecord> = [];
          assert.isTrue(
            Q.compareLeanExportStatements({
              actual: introExport,
              expected: validExport,
              requiredClaims: ["t"],
            }).ok
          );
          assert.isTrue(
            Q.compareLeanExportStatements({
              actual: validExport,
              expected: introExport,
              requiredClaims: ["t"],
            }).ok
          );
          failCode(
            yield* runVerify(
              makeLayer(
                {
                  checkers: pairCheckers(),
                  compareArtifact: mismatchExport,
                  requireCompare: true,
                },
                mmRec
              )
            ),
            "spoofing",
            /compare statement mismatch/u
          );
          assert.isFalse(Arr.some(mmRec, (r) => r.command === stubs.accept));
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: pairCheckers(),
                compareArtifact: {
                  payload: "bad\n",
                  expectedDigest: C.sha256Digest("bad\n"),
                },
              })
            ),
            "spoofing",
            /compareArtifact/u
          );
          failCode(
            yield* runVerify(
              makeLayer({ checkers: pairCheckers(), requireCompare: true })
            ),
            "invalid-input",
            /compare artifact required/u
          );
        })
    );

    it.live(
      "fails closed on unpermitted axioms, digest mismatch, and spoofed JSON",
      () =>
        Effect.gen(function* () {
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: pairCheckers(stubs.accept, stubs.badAxiom),
              })
            ),
            "unexpected-axiom"
          );
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: pairCheckers(),
                expectedAxioms: ["sorryAx"],
              })
            ),
            "unexpected-axiom"
          );
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: pairCheckers(stubs.accept, stubs.badDigest),
              })
            ),
            "spoofing"
          );
          failCode(
            yield* runVerify(
              makeLayer({ checkers: pairCheckers(stubs.accept, stubs.badJson) })
            ),
            "spoofing",
            /Disagreement/u
          );
        })
    );
  });

  it.live(
    "enforces SLEAN_CDN=0 on optional preFilter and denies it any quorum weight",
    () =>
      Effect.gen(function* () {
        const prev = process.env.SLEAN_CDN;
        process.env.SLEAN_CDN = "1";
        try {
          const passRec: Array<SpawnRecord> = [];
          const receipt = ok(
            yield* runVerify(
              makeLayer(
                {
                  checkers: pairCheckers(),
                  preFilter: { command: stubs.cdnCheck },
                },
                passRec
              )
            )
          );
          assert.match(
            receipt.claims[0]?.evidence ?? "",
            /prefilter=pass\(non-tcb,SLEAN_CDN=0\)/u
          );
          const pfCall = Arr.findFirst(
            passRec,
            (r) => r.command === stubs.cdnCheck
          );
          assert.isTrue(Option.isSome(pfCall));
          if (Option.isSome(pfCall)) {
            assert.strictEqual(pfCall.value.env.get("SLEAN_CDN"), "0");
          }

          const rejRec: Array<SpawnRecord> = [];
          failCode(
            yield* runVerify(
              makeLayer(
                {
                  checkers: pairCheckers(),
                  preFilter: { command: stubs.reject },
                },
                rejRec
              )
            ),
            "process-failed",
            /pre-filter rejected/u
          );
          assert.isFalse(Arr.some(rejRec, (r) => r.command === stubs.accept));

          failCode(
            yield* runVerify(
              makeLayer({
                checkers: [nanodaChecker()],
                preFilter: { command: stubs.cdnCheck },
              })
            ),
            "process-failed",
            /Inconclusive/u
          );

          failCode(
            yield* runVerify(
              makeLayer({
                checkers: [
                  {
                    kind: "nanoda",
                    kernelId: "slean-kcheck",
                    kernelFamily: "slean",
                    command: stubs.accept,
                    tcbLoc: 100,
                  },
                  conLecheChecker(),
                ],
              })
            ),
            "invalid-input",
            /slean-kcheck/u
          );
        } finally {
          if (prev === undefined) delete process.env.SLEAN_CDN;
          else process.env.SLEAN_CDN = prev;
        }
      })
  );

  describe.concurrent("parallel fail-closed checks", () => {
    it.live(
      "fails closed on budget-exceeded and specHash mismatch with zero spawns",
      () =>
        Effect.gen(function* () {
          const budgetRec: Array<SpawnRecord> = [];
          failCode(
            yield* runVerify(
              makeLayer(
                {
                  checkers: [
                    nanodaChecker(stubs.accept, 2201),
                    conLecheChecker(),
                  ],
                },
                budgetRec
              )
            ),
            "budget-exceeded"
          );
          assert.strictEqual(budgetRec.length, 0);

          failCode(
            yield* runVerify(
              makeLayer({ checkers: pairCheckers(), meanBeanTcbLoc: 2201 })
            ),
            "budget-exceeded"
          );

          const totalRec: Array<SpawnRecord> = [];
          failCode(
            yield* runVerify(
              makeLayer(
                {
                  checkers: [
                    nanodaChecker(stubs.accept, 9),
                    conLecheChecker(stubs.accept, 9),
                  ],
                  deBruijnBudgetLoc: 9,
                },
                totalRec
              )
            ),
            "budget-exceeded"
          );
          assert.isFalse(Arr.some(totalRec, (r) => r.command === stubs.accept));

          const hashRec: Array<SpawnRecord> = [];
          failCode(
            yield* runVerify(
              makeLayer(
                {
                  checkers: pairCheckers(),
                  preFilter: { command: stubs.cdnCheck },
                },
                hashRec
              ),
              { ...OK_REQ, specHash: C.sha256Digest("wrong-spec") }
            ),
            "invalid-input",
            /spec hash/u
          );
          assert.strictEqual(hashRec.length, 0);
        })
    );

    it.live(
      "preserves strict vs diagnostic mode parity including vacuous theorems",
      () =>
        Effect.gen(function* () {
          const layer = makeLayer({ checkers: pairCheckers() });
          const diagOk = ok(yield* runAudit(layer, OK_REQ));
          assert.strictEqual(diagOk.receipt.backend, "independent-kernel");
          assert.strictEqual(diagOk.receipt.mode, "diagnostic");
          assert.isFalse(C.receiptDischargesAll(diagOk.receipt));

          failCode(yield* runVerify(layer, VAC_REQ), "vacuous-theorem");
          const diagVac = ok(yield* runAudit(layer, VAC_REQ));
          assert.strictEqual(diagVac.receipt.backend, "independent-kernel");
          assert.strictEqual(diagVac.receipt.mode, "diagnostic");
          assert.strictEqual(diagVac.receipt.claims[0]?.status, "inconclusive");
          assert.match(
            diagVac.receipt.claims[0]?.evidence ?? "",
            /quorum=proven/u
          );
        })
    );

    it.live(
      "closes R1 P1-1 and P1-4 and runner kernelId: non-zero accept JSON, silent nanoda, missing exported claim, mismatched kernelId",
      () =>
        Effect.gen(function* () {
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: pairCheckers(stubs.panicAccept, stubs.accept),
              })
            ),
            "spoofing",
            /Disagreement/u
          );
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: pairCheckers(stubs.accept, stubs.panicAccept),
              })
            ),
            "process-failed",
            /Inconclusive/u
          );
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: pairCheckers(stubs.silentAccept, stubs.accept),
              })
            ),
            "spoofing",
            /Disagreement/u
          );
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: pairCheckers(),
                exportDeclarations: ["t1"],
              }),
              TWO_REQ
            ),
            "spoofing",
            /Export missing claimed theorems: t2/u
          );
          failCode(
            yield* runVerify(
              makeLayer({
                checkers: [
                  nanodaChecker(),
                  {
                    kind: "runner",
                    kernelId: "runner-1",
                    kernelFamily: "custom",
                    tcbLoc: 400,
                    run: ({ artifact }) =>
                      Effect.succeed({
                        kernelId: "nanoda-1",
                        verdict: "accept" as const,
                        digest: artifact.expectedDigest,
                        axioms: [],
                      }),
                  },
                ],
              })
            ),
            "spoofing",
            /Runner kernelId mismatch/u
          );
        })
    );

    it.live(
      "closes R1 P1-2 and P1-3 with zero spawns: uncompared receipt and missing or non-positive tcbLoc",
      () =>
        Effect.gen(function* () {
          const replay = yield* Q.makeWasmKernelReplayPool(
            Effect.succeed({
              replay: () => Effect.succeed("accept" as const),
              drop: Effect.void,
            })
          );
          const rec: Array<SpawnRecord> = [];
          const wasmChecker: V.IndependentKernelChecker = {
            kind: "wasm",
            kernelId: "wasm-1",
            kernelFamily: "lean-wasm",
            replay,
            tcbLoc: 500,
          };
          const expectInvalid = (
            ov: Parameters<typeof makeLayer>[0],
            re: RegExp
          ) =>
            runVerify(makeLayer(ov, rec)).pipe(
              Effect.tap((e) =>
                Effect.sync(() => failCode(e, "invalid-input", re))
              )
            );
          yield* expectInvalid(
            {
              checkers: [nanodaChecker(), wasmChecker],
              compareArtifact: validExport,
              requireCompare: true,
            },
            /con-leche or con-ron/u
          );
          yield* expectInvalid(
            {
              checkers: [nanodaChecker(), wasmChecker],
              compareArtifact: validExport,
            },
            /con-leche or con-ron/u
          );
          yield* expectInvalid(
            {
              checkers: [
                {
                  kind: "nanoda",
                  kernelId: "nanoda-1",
                  kernelFamily: "nanoda",
                  command: stubs.accept,
                  tcbLoc: 900,
                  requireCompare: true,
                },
                conLecheChecker(),
              ],
              compareArtifact: validExport,
            },
            /does not support compare/u
          );
          const withoutLoc = { ...nanodaChecker() };
          Object.defineProperty(withoutLoc, "tcbLoc", {
            value: undefined,
            enumerable: true,
          });
          yield* expectInvalid(
            { checkers: [withoutLoc, conLecheChecker()] },
            /Positive integer tcbLoc/u
          );
          yield* expectInvalid(
            { checkers: [nanodaChecker(stubs.accept, 0), conLecheChecker()] },
            /Positive integer tcbLoc/u
          );
          assert.strictEqual(rec.length, 0);
        })
    );
  });
});
