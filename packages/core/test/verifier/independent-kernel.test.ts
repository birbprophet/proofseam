import { spawnSync } from "node:child_process";
import {
  chmodSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { delimiter, join } from "node:path";

import { afterAll, assert, beforeAll, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  DW,
  elanBin,
  isStr,
  LEAN_DIR,
  LIVE_MODE,
  NS,
  okVal,
  vh,
} from "./verifier-harness.ts";

const { strictEqual } = assert;
const eq = strictEqual;
const MODE: V.SandboxMode = DW ? "off" : LIVE_MODE;
const rq = (m: string, r: string): V.VerifyRequest => ({
  moduleName: m,
  specHash: "unpinned",
  sourcePath: r,
});
const [OK_REQ, TWO_REQ, VAC_REQ] = [
  rq("ps.m", "ps/m.lean"),
  rq("ps.two", "ps/two.lean"),
  rq("ps.v", "ps/v.lean"),
];
const leanEnv = {
  ...process.env,
  PATH: `${elanBin}${delimiter}${process.env.PATH ?? ""}`,
};
const decodeCfg = Schema.decodeUnknownSync(
  Schema.fromJsonString(
    Schema.Struct({
      permitted_axioms: Schema.Array(Schema.String),
      unpermitted_axiom_hard_error: Schema.Boolean,
      use_stdin: Schema.Boolean,
      export_file_path: Schema.String,
    })
  )
);
type NCfg = ReturnType<typeof decodeCfg>;
type Rec_ = {
  readonly command: string;
  readonly args: ReadonlyArray<string>;
  readonly env: ReadonlyMap<string, string | undefined>;
  readonly nanodaConfig?: NCfg | undefined;
};
type IkOv = Partial<V.IndependentKernelVerifierConfig> & {
  readonly checkers: ReadonlyArray<V.IndependentKernelChecker>;
};

let [fixtureDir, stubDir] = ["", ""];
let [validE, introE, mmE] = [
  { payload: "", expectedDigest: "" },
  { payload: "", expectedDigest: "" },
  { payload: "", expectedDigest: "" },
];
let stubs: Record<string, string> = {};
let cache: V.LeanDriverCache;
const stub = (k: string) => stubs[k] ?? "";

beforeAll(() => {
  cache = V.makeLeanDriverCache();
  fixtureDir = mkdtempSync(join(tmpdir(), "ps-ik-fix-"));
  stubDir = mkdtempSync(join(tmpdir(), "ps-ik-bin-"));
  vh.writeFiles(fixtureDir, [
    ["ps/m.lean", "theorem t : True := trivial\n"],
    ["ps/mi.lean", "theorem t : True := True.intro\n"],
    ["ps/mm.lean", "theorem t : 1 = 1 := rfl\n"],
    [
      "ps/two.lean",
      "theorem t1 : True := trivial\ntheorem t2 : True := trivial\n",
    ],
    ["ps/v.lean", "theorem v (h : False) : False := h\n"],
  ]);
  [validE, introE, mmE] = [
    vh.compileExport(fixtureDir, "ps.m", "ps/m", ["t"]),
    vh.compileExport(fixtureDir, "ps.mi", "ps/mi", ["t"]),
    vh.compileExport(fixtureDir, "ps.mm", "ps/mm", ["t"]),
  ];
  for (const [k, body] of [
    ["accept", 'printf "ok\\n"\nexit 0'],
    ["reject", 'printf "rejected\\n"\nexit 1'],
    ["decline", 'printf "declined\\n"\nexit 2'],
    ["usageErr", 'printf "usage\\n"\nexit 3'],
    ["sleep", "sleep 5\nexit 0"],
    ["corruptExp", 'printf "not-json\\n"\nexit 0'],
    [
      "badAxiom",
      'printf \'{"verdict":"accept","axioms":["sorryAx"]}\\n\'\nexit 0',
    ],
    [
      "badDigest",
      `printf '{"verdict":"accept","digest":"${C.sha256Digest("wrong")}"}\\n'\nexit 0`,
    ],
    ["badJson", 'printf \'{"digest":"not-a-sha"}\\n\'\nexit 0'],
    ["panicAccept", 'printf \'{"verdict":"accept"}\\n\'\nexit 101'],
    ["silentAccept", "exit 0"],
    [
      "cdnCheck",
      'if [ "$SLEAN_CDN" = "0" ]; then exit 0; else printf "SLEAN_CDN=$SLEAN_CDN\\n" >&2; exit 9; fi',
    ],
  ] as const) {
    const p = join(stubDir, `${k}.sh`);
    writeFileSync(p, `#!/bin/sh\n${body}\n`);
    chmodSync(p, 0o755);
    stubs[k] = p;
  }
  const vp = join(stubDir, "validExp.sh");
  writeFileSync(
    vp,
    `#!/bin/sh\ncat <<'__PS_EXP__'\n${validE.payload}__PS_EXP__\n`
  );
  chmodSync(vp, 0o755);
  stubs.validExp = vp;
});
afterAll(() => {
  cache.dispose();
  for (const d of [fixtureDir, stubDir])
    if (d) rmSync(d, { recursive: true, force: true });
});

const recLayer = (recs: Array<Rec_>) =>
  Layer.effect(
    CPS.ChildProcessSpawner,
    Effect.map(CPS.ChildProcessSpawner, (base) =>
      CPS.make((cmd) => {
        if (cmd._tag === "StandardCommand") {
          const args = Arr.filter(cmd.args, isStr);
          const sep = args.lastIndexOf("--");
          const inner = sep >= 0 ? args.slice(sep + 1) : [cmd.command, ...args];
          const env = new Map<string, string | undefined>();
          for (const [k, v] of Rec.toEntries(cmd.options.env ?? {}))
            if (typeof v === "string") env.set(k, v);
          if (sep >= 0)
            for (const i of Arr.range(0, sep - 1))
              if (args[i] === "--setenv")
                env.set(args[i + 1] ?? "", args[i + 2]);
          const last = inner[inner.length - 1];
          recs.push({
            command: inner[0] ?? cmd.command,
            args: inner.slice(1),
            env,
            nanodaConfig:
              last !== undefined &&
              Str.endsWith(".json")(last) &&
              Str.includes("nanoda-")(last)
                ? decodeCfg(readFileSync(last, "utf8"))
                : undefined,
          });
        }
        return base.spawn(cmd);
      })
    )
  );
const mkIk = (ov: IkOv, recs?: Array<Rec_>) => {
  const b = V.makeIndependentKernelVerifierLayer({
    projectDir: fixtureDir,
    workspaceDir: fixtureDir,
    sandboxMode: MODE,
    driverCache: cache,
    ...ov,
  });
  return (recs ? b.pipe(Layer.provide(recLayer(recs))) : b).pipe(
    Layer.provide(NS)
  );
};
const runV = (ov: IkOv, req: V.VerifyRequest = OK_REQ, recs?: Array<Rec_>) =>
  Effect.exit(
    Effect.flatMap(V.VerifierBackend, (s) => s.verifyModule(req)).pipe(
      Effect.provide(mkIk(ov, recs))
    )
  );
const runA = (ov: IkOv, req: V.VerifyRequest = OK_REQ) =>
  Effect.exit(
    Effect.flatMap(V.VerifierBackend, (s) => s.auditModule(req)).pipe(
      Effect.provide(mkIk(ov))
    )
  );
const rej = (
  ov: IkOv,
  code: V.VerifierDiagnosticCode,
  re?: RegExp,
  req: V.VerifyRequest = OK_REQ,
  recs?: Array<Rec_>
) =>
  Effect.map(runV(ov, req, recs), (e) => {
    vh.failCode(e, code, re, "independent-kernel");
    assert.isTrue(e._tag === "Failure");
  });
const nan = (
  command = stub("accept"),
  tcbLoc = 900
): V.IndependentKernelChecker => ({
  kind: "nanoda",
  kernelId: "nanoda-1",
  kernelFamily: "nanoda",
  command,
  tcbLoc,
});
const con = (
  command = stub("accept"),
  tcbLoc = 1200
): V.IndependentKernelChecker => ({
  kind: "con-leche",
  kernelId: "con-leche-1",
  kernelFamily: "con-leche",
  command,
  tcbLoc,
});
const pr = (n = stub("accept"), c = stub("accept")) => [nan(n), con(c)];
const [PF, SP, UA, IV, BE] = [
  "process-failed",
  "spoofing",
  "unexpected-axiom",
  "invalid-input",
  "budget-exceeded",
] as const;

describe("independent-kernel quorum backend (#20 Layer C)", () => {
  describe.concurrent("parallel quorum checks", () => {
    it.live("verifies live export via nanoda + con-leche compare quorum", () =>
      Effect.gen(function* () {
        const recs: Array<Rec_> = [];
        const r = okVal(
          yield* runV(
            {
              checkers: pr(),
              compareArtifact: validE,
              requireCompare: true,
              meanBeanTcbLoc: 1100,
            },
            OK_REQ,
            recs
          )
        );
        eq(r.backend, "independent-kernel");
        eq(r.mode, "strict");
        eq(r.deBruijnBudgetLoc, C.DEFAULT_DE_BRUIJN_BUDGET_LOC);
        assert.isTrue(C.withinAuditBudget(r));
        eq(r.claims.length, 1);
        eq(r.claims[0]?.status, "proven");
        assert.match(
          r.claims[0]?.evidence ?? "",
          /quorum=proven\(nanoda-1,con-leche-1\); families=nanoda,con-leche; export=sha256:[a-f0-9]{64}; compare=matched\(con-leche-1\); checkerTcbLoc=1200\/2200/u
        );
        const nc = Arr.findFirst(recs, (x) => x.nanodaConfig !== undefined);
        assert.isTrue(Option.isSome(nc));
        if (Option.isSome(nc) && nc.value.nanodaConfig) {
          assert.deepStrictEqual(nc.value.nanodaConfig.permitted_axioms, [
            "propext",
            "Classical.choice",
            "Quot.sound",
          ]);
          eq(nc.value.nanodaConfig.unpermitted_axiom_hard_error, true);
          eq(nc.value.nanodaConfig.use_stdin, false);
        }
        const cc = Arr.findFirst(
          recs,
          (x) => x.command === stub("accept") && x.nanodaConfig === undefined
        );
        assert.isTrue(Option.isSome(cc));
        if (Option.isSome(cc))
          assert.isTrue(
            Arr.contains(cc.value.args, "--verified") &&
              !Arr.contains(cc.value.args, "--compare") &&
              Arr.some(cc.value.args, Str.startsWith("--jobs="))
          );
      })
    );

    it.live("accepts WasmKernelReplayPool + con-ron quorum", () =>
      Effect.gen(function* () {
        const replay = yield* Q.makeWasmKernelReplayPool(
          Effect.succeed({
            replay: () => Effect.succeed("accept" as const),
            drop: Effect.void,
          })
        );
        const r = okVal(
          yield* runV({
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
                command: stub("accept"),
                tcbLoc: 1200,
              },
            ],
          })
        );
        eq(r.backend, "independent-kernel");
        eq(r.claims[0]?.status, "proven");
        assert.match(
          r.claims[0]?.evidence ?? "",
          /families=lean-wasm,con-ron/u
        );
      })
    );

    it.live(
      "fails closed across topology, stub outcomes, axioms, and spoofed JSON",
      () =>
        Effect.gen(function* () {
          const cases: ReadonlyArray<
            readonly [IkOv, V.VerifierDiagnosticCode, RegExp?]
          > = [
            [{ checkers: [nan()] }, PF, /Inconclusive/u],
            [
              {
                checkers: [
                  { ...nan(), kernelId: "n1" },
                  { ...nan(), kernelId: "n2" },
                ],
              },
              PF,
              /Inconclusive/u,
            ],
            [{ checkers: pr(stub("reject"), stub("reject")) }, PF, /Rejected/u],
            [
              { checkers: pr(stub("accept"), stub("reject")) },
              SP,
              /Disagreement/u,
            ],
            [
              { checkers: pr(stub("accept"), stub("decline")) },
              SP,
              /Disagreement/u,
            ],
            [
              { checkers: pr(stub("accept"), join(stubDir, "does-not-exist")) },
              PF,
              /Inconclusive/u,
            ],
            [
              { checkers: pr(stub("accept"), stub("usageErr")) },
              PF,
              /Inconclusive/u,
            ],
            [
              {
                checkers: pr(stub("accept"), stub("sleep")),
                checkerTimeoutMs: 150,
              },
              "timeout",
              /Inconclusive/u,
            ],
            [{ checkers: pr(stub("accept"), stub("badAxiom")) }, UA],
            [{ checkers: pr(), expectedAxioms: ["sorryAx"] }, UA],
            [{ checkers: pr(stub("accept"), stub("badDigest")) }, SP],
            [
              { checkers: pr(stub("accept"), stub("badJson")) },
              SP,
              /Disagreement/u,
            ],
          ];
          yield* Effect.forEach(
            cases,
            ([ov, code, re]) =>
              rej({ leanExportCommand: stub("validExp"), ...ov }, code, re),
            { concurrency: 3 }
          );
        }),
      { timeout: 60_000 }
    );

    it.live(
      "fails closed on corrupted export and mismatched compare statement",
      () =>
        Effect.gen(function* () {
          const [eRec, mRec]: [Array<Rec_>, Array<Rec_>] = [[], []];
          yield* rej(
            { checkers: pr(), leanExportCommand: stub("corruptExp") },
            SP,
            /Corrupted/u,
            OK_REQ,
            eRec
          );
          assert.isFalse(Arr.some(eRec, (r) => r.command === stub("accept")));
          assert.isTrue(
            Q.compareLeanExportStatements({
              actual: introE,
              expected: validE,
              requiredClaims: ["t"],
            }).ok
          );
          assert.isTrue(
            Q.compareLeanExportStatements({
              actual: validE,
              expected: introE,
              requiredClaims: ["t"],
            }).ok
          );
          yield* rej(
            { checkers: pr(), compareArtifact: mmE, requireCompare: true },
            SP,
            /compare statement mismatch/u,
            OK_REQ,
            mRec
          );
          assert.isFalse(Arr.some(mRec, (r) => r.command === stub("accept")));
          yield* rej(
            {
              checkers: pr(),
              compareArtifact: {
                payload: "bad\n",
                expectedDigest: C.sha256Digest("bad\n"),
              },
            },
            SP,
            /compareArtifact/u
          );
          yield* rej(
            { checkers: pr(), requireCompare: true },
            IV,
            /compare artifact required/u
          );
        })
    );
  });

  it.live("enforces SLEAN_CDN=0 on preFilter with zero quorum weight", () =>
    Effect.gen(function* () {
      const prev = process.env.SLEAN_CDN;
      process.env.SLEAN_CDN = "1";
      try {
        const [pRec, rRec]: [Array<Rec_>, Array<Rec_>] = [[], []];
        const r = okVal(
          yield* runV(
            { checkers: pr(), preFilter: { command: stub("cdnCheck") } },
            OK_REQ,
            pRec
          )
        );
        assert.match(
          r.claims[0]?.evidence ?? "",
          /prefilter=pass\(non-tcb,SLEAN_CDN=0\)/u
        );
        const pf = Arr.findFirst(pRec, (x) => x.command === stub("cdnCheck"));
        assert.isTrue(Option.isSome(pf));
        if (Option.isSome(pf)) eq(pf.value.env.get("SLEAN_CDN"), "0");
        yield* rej(
          { checkers: pr(), preFilter: { command: stub("reject") } },
          PF,
          /pre-filter rejected/u,
          OK_REQ,
          rRec
        );
        assert.isFalse(Arr.some(rRec, (x) => x.command === stub("accept")));
        yield* rej(
          { checkers: [nan()], preFilter: { command: stub("cdnCheck") } },
          PF,
          /Inconclusive/u
        );
        yield* rej(
          {
            checkers: [
              {
                ...nan(),
                kernelId: "slean-kcheck",
                kernelFamily: "slean",
                tcbLoc: 100,
              },
              con(),
            ],
          },
          IV,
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
      "blocks budget-exceeded and specHash mismatch with zero spawns",
      () =>
        Effect.gen(function* () {
          const [bRec, tRec, hRec]: [Array<Rec_>, Array<Rec_>, Array<Rec_>] = [
            [],
            [],
            [],
          ];
          yield* rej(
            { checkers: [nan(stub("accept"), 2201), con()] },
            BE,
            undefined,
            OK_REQ,
            bRec
          );
          eq(bRec.length, 0);
          yield* rej({ checkers: pr(), meanBeanTcbLoc: 2201 }, BE);
          yield* rej(
            {
              checkers: [nan(stub("accept"), 9), con(stub("accept"), 9)],
              deBruijnBudgetLoc: 9,
            },
            BE,
            undefined,
            OK_REQ,
            tRec
          );
          assert.isFalse(Arr.some(tRec, (r) => r.command === stub("accept")));
          yield* rej(
            { checkers: pr(), preFilter: { command: stub("cdnCheck") } },
            IV,
            /spec hash/u,
            { ...OK_REQ, specHash: C.sha256Digest("wrong-spec") },
            hRec
          );
          eq(hRec.length, 0);
        })
    );

    it.live(
      "preserves strict vs diagnostic parity including vacuous theorems",
      () =>
        Effect.gen(function* () {
          const ov = { checkers: pr() };
          const dOk = okVal(yield* runA(ov, OK_REQ));
          eq(dOk.receipt.backend, "independent-kernel");
          eq(dOk.receipt.mode, "diagnostic");
          assert.isFalse(C.receiptDischargesAll(dOk.receipt));
          yield* rej(ov, "vacuous-theorem", undefined, VAC_REQ);
          const dVac = okVal(yield* runA(ov, VAC_REQ));
          eq(dVac.receipt.backend, "independent-kernel");
          eq(dVac.receipt.mode, "diagnostic");
          eq(dVac.receipt.claims[0]?.status, "inconclusive");
          assert.match(
            dVac.receipt.claims[0]?.evidence ?? "",
            /quorum=proven/u
          );
        })
    );

    it.live(
      "closes R1 P1-1/P1-4 and runner kernelId mismatches",
      () =>
        Effect.gen(function* () {
          const fastExp = stub("validExp");
          yield* rej(
            {
              leanExportCommand: fastExp,
              checkers: pr(stub("panicAccept"), stub("accept")),
            },
            SP,
            /Disagreement/u
          );
          yield* rej(
            {
              leanExportCommand: fastExp,
              checkers: pr(stub("accept"), stub("panicAccept")),
            },
            PF,
            /Inconclusive/u
          );
          yield* rej(
            {
              leanExportCommand: fastExp,
              checkers: pr(stub("silentAccept"), stub("accept")),
            },
            SP,
            /Disagreement/u
          );
          yield* rej(
            { checkers: pr(), exportDeclarations: ["t1"] },
            SP,
            /Export missing claimed theorems: t2/u,
            TWO_REQ
          );
          yield* rej(
            {
              leanExportCommand: fastExp,
              checkers: [
                nan(),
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
            },
            SP,
            /Runner kernelId mismatch/u
          );
        }),
      { timeout: 60_000 }
    );

    it.live("closes R1 P1-2/P1-3 with zero spawns", () =>
      Effect.gen(function* () {
        const replay = yield* Q.makeWasmKernelReplayPool(
          Effect.succeed({
            replay: () => Effect.succeed("accept" as const),
            drop: Effect.void,
          })
        );
        const rec: Array<Rec_> = [];
        const wasm: V.IndependentKernelChecker = {
          kind: "wasm",
          kernelId: "wasm-1",
          kernelFamily: "lean-wasm",
          replay,
          tcbLoc: 500,
        };
        const nanCmp = Object.assign({ ...nan() }, { requireCompare: true });
        const noLoc = { ...nan() };
        Object.defineProperty(noLoc, "tcbLoc", {
          value: undefined,
          enumerable: true,
        });
        for (const [ov, re] of [
          [
            {
              checkers: [nan(), wasm],
              compareArtifact: validE,
              requireCompare: true,
            },
            /con-leche or con-ron/u,
          ],
          [
            { checkers: [nan(), wasm], compareArtifact: validE },
            /con-leche or con-ron/u,
          ],
          [
            { checkers: [nanCmp, con()], compareArtifact: validE },
            /does not support compare/u,
          ],
          [{ checkers: [noLoc, con()] }, /Positive integer tcbLoc/u],
          [
            { checkers: [nan(stub("accept"), 0), con()] },
            /Positive integer tcbLoc/u,
          ],
        ] as const)
          yield* rej(ov, IV, re, OK_REQ, rec);
        eq(rec.length, 0);
      })
    );
  });
});

describe("nanoda quorum export validation", () => {
  const expW = (flags: ReadonlyArray<string>, decls: ReadonlyArray<string>) => {
    const r = spawnSync(
      "lake",
      ["env", "leanexport", ...flags, "Init", "--", ...decls],
      { cwd: LEAN_DIR, env: leanEnv, encoding: "utf8" }
    );
    eq(r.status, 0, r.error?.message ?? r.stderr);
    return r.stdout;
  };
  const exp = (...decls: ReadonlyArray<string>) => expW([], decls);
  const bind = (payload: string) => ({
    payload,
    expectedDigest: C.sha256Digest(payload),
  });
  const required = [
    { kernelId: "a", kernelFamily: "nanoda", toolchain: "lean" },
    { kernelId: "b", kernelFamily: "con-ron", toolchain: "lean" },
  ];
  const mkReps = (digest: string) => {
    const a = {
      kernelId: "a",
      verdict: "accept",
      digest,
      axioms: ["propext"],
    } as const;
    return { a, b: { ...a, kernelId: "b" } };
  };
  let payload = "";
  let artifact: Q.LeanExportArtifact;
  beforeAll(() => {
    payload = exp("propext");
    artifact = bind(payload);
  });
  const evalQ = (...reports: ReadonlyArray<typeof Q.NanodaReport.Type>) =>
    Q.evaluateNanodaQuorum({ artifact, required, reports });

  it("pins strict nanoda JSON and accepts unanimous replay and --export-mdata", () => {
    assert.deepStrictEqual(
      Schema.decodeSync(Schema.fromJsonString(Q.NanodaAxiomConfig))(
        Q.formatNanodaAxiomConfig()
      ),
      {
        permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
        unpermitted_axiom_hard_error: true,
      }
    );
    assert.isTrue(Q.validateLeanExportArtifact(artifact));
    assert.isTrue(
      Q.validateLeanExportArtifact(
        bind(
          exp(
            "id",
            "id_eq",
            "Classical.choice",
            "Quot.sound",
            "Prod.fst",
            "Nat.zero_add",
            "Nat.lt_irrefl"
          )
        )
      )
    );
    assert.isTrue(
      Q.validateLeanExportArtifact(
        bind(expW(["--export-mdata"], ["Nat.lt_irrefl"]))
      )
    );
    const { a, b } = mkReps(artifact.expectedDigest);
    eq(evalQ(a, b), "Proven");
    eq(
      Q.evaluateNanodaQuorum({
        artifact,
        required: Arr.map(required, (k) => ({ ...k, kernelFamily: "same" })),
        reports: [a, b],
      }),
      "Inconclusive"
    );
  });

  it("rejects prohibited axioms, structural corruption, and forged declarations", () => {
    const { a, b } = mkReps(artifact.expectedDigest);
    for (const name of ["Lean.ofReduceBool", "sorryAx", "Custom"]) {
      eq(evalQ(a, { ...b, axioms: [name] }), "Rejected");
      assert.isFalse(
        Q.validateLeanExportArtifact(
          bind(Str.replace(payload, '"propext"', `"${name}"`))
        )
      );
    }
    assert.isFalse(
      Q.validateLeanExportArtifact(
        bind(
          Str.replace(
            Str.replace(
              payload,
              '{"in":22,"str":{"pre":0,"str":"propext"}}',
              '{"in":22,"str":{"pre":0,"str":"Lean"}}\n{"in":23,"str":{"pre":22,"str":"ofReduceBool"}}'
            ),
            '"name":22',
            '"name":23'
          )
        )
      )
    );
    assert.isFalse(Q.validateLeanExportArtifact(bind(exp("sorryAx"))));
    const quot = exp("Quot.sound");
    const brokenList: ReadonlyArray<readonly [string, string]> = [
      [Str.slice(payload, 0, -2), payload],
      [`${Str.slice(payload, 0, -3)}\n`, payload],
      [
        `${Str.slice(payload, 0, -1)}\n{"thm":{"all":[22],"levelParams":[],"name":22,"type":89,"value":89}}\n`,
        payload,
      ],
      [Str.replace(payload, /\{"axiom".*\n$/u, ""), payload],
      [
        Str.replace(
          quot,
          /("kind":"type","levelParams":\[\d+\],"name":\d+,"type":)\d+/u,
          "$10"
        ),
        quot,
      ],
      ...Arr.map(
        [
          '"bvar":1 ;; "bvar":900',
          "lean4export ;; other",
          "3.1.0 ;; 9.0.0",
          '"ie":0 ;; "ie":1',
          '"pre":0 ;; "pre":999',
          '"type":89 ;; "type":900',
          '"name":22 ;; "name":-1',
          '"body":0 ;; "body":999',
          '"ctor":4 ;; "ctor":9',
          '"sort":0 ;; "sort":0,"sort":0',
          '"sort":0 ;; "sort":0,"unknown":0',
          '"str":"Iff" ;; "str":""',
          '{"axiom":{"isUnsafe":false,"levelParams":[],"name":22,"type":89}} ;; {"bvar":0,"ie":90}\n{"forallE":{"binderInfo":"default","body":90,"name":2,"type":0},"ie":91}\n{"axiom":{"isUnsafe":false,"levelParams":[],"name":22,"type":91}}',
          '"numFields":2 ;; "numFields":0',
          '"k":true ;; "k":false',
        ],
        (r) => {
          const p = Str.split(" ;; ")(r);
          return [Str.replace(payload, p[0], p[1] ?? ""), payload] as const;
        }
      ),
    ];
    for (const [bad, orig] of brokenList) {
      assert.notStrictEqual(bad, orig);
      const br = bind(bad);
      assert.isFalse(Q.validateLeanExportArtifact(br), Str.slice(bad, -140));
      eq(
        Q.evaluateNanodaQuorum({
          artifact: br,
          required,
          reports: [
            { ...a, digest: br.expectedDigest },
            { ...b, digest: br.expectedDigest },
          ],
        }),
        "Rejected"
      );
    }
    assert.isFalse(
      Q.validateLeanExportArtifact({
        ...artifact,
        payload: Str.replace(payload, '"Iff"', '"Diff"'),
      })
    );
    eq(evalQ(a, { ...b, digest: C.sha256Digest("") }), "Rejected");
  });

  it("checks strVal, letE, proj, and quorum error semantics", () => {
    const hdr =
      '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}\n{"in":1,"str":{"pre":0,"str":"s"}}\n';
    const d = (mid: string, v: number) =>
      `${hdr}${mid}{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":${String(v)}}}\n`;
    const s0 = '{"ie":0,"sort":0}\n';
    for (const [ok, raw] of [
      [true, d(`${s0}{"ie":1,"strVal":""}\n`, 1)],
      [
        true,
        d(
          `${s0}{"bvar":0,"ie":1}\n{"ie":2,"letE":{"body":1,"name":1,"nondep":false,"type":0,"value":0}}\n`,
          2
        ),
      ],
      [true, d(`${s0}{"ie":1,"proj":{"idx":0,"struct":0,"typeName":1}}\n`, 1)],
      [false, d(`${s0}{"ie":1,"natVal":"01"}\n`, 1)],
      [
        false,
        d(
          `${s0}{"bvar":1,"ie":1}\n{"ie":2,"letE":{"body":1,"name":1,"nondep":false,"type":0,"value":0}}\n`,
          2
        ),
      ],
      [
        false,
        d(
          `{"in":2,"str":{"pre":0,"str":"Missing"}}\n${s0}{"ie":1,"proj":{"idx":0,"struct":0,"typeName":2}}\n`,
          1
        ),
      ],
    ] as const)
      strictEqual(Q.validateLeanExportArtifact(bind(raw)), ok);
    const { a, b } = mkReps(artifact.expectedDigest);
    for (const [rs, want] of [
      [[{ ...a, verdict: "reject" }], "Rejected"],
      [[a, { ...b, verdict: "reject" }], "Disagreement"],
      [[a], "Inconclusive"],
      [[a, b, { ...b, verdict: "timeout" }], "Inconclusive"],
      [[a, { ...b, verdict: "error" }], "Inconclusive"],
    ] as const)
      strictEqual(evalQ(...rs), want);
  });

  it.effect(
    "invalidates failed acquisition, drops unavailable warm instances, and handles defects",
    () =>
      Effect.gen(function* () {
        const events: string[] = [];
        let n = 0;
        const replay = yield* Q.makeWasmKernelReplayPool(
          Effect.gen(function* () {
            const id = ++n;
            if (id === 1) return yield* Q.CheckerUnavailable.make({});
            let warm = false;
            return {
              replay: () =>
                Effect.gen(function* () {
                  events.push(`run ${id}`);
                  if (warm) return yield* Q.CheckerUnavailable.make({});
                  warm = true;
                  return "accept" as const;
                }),
              drop: Effect.sync(() => {
                events.push(`drop ${id}`);
              }),
            };
          })
        );
        eq(yield* replay(bind("")), "reject");
        eq(n, 0);
        eq((yield* Effect.flip(replay(artifact)))._tag, "CheckerUnavailable");
        eq(yield* replay(artifact), "accept");
        eq((yield* Effect.flip(replay(artifact)))._tag, "CheckerUnavailable");
        assert.deepStrictEqual(events, ["run 2", "run 2", "drop 2"]);
        eq(yield* replay(artifact), "accept");
        eq(n, 3);
        let da = 0;
        const dp = yield* Q.makeWasmKernelReplayPool(
          Effect.gen(function* () {
            if (++da === 1) return yield* Effect.die("boom");
            return {
              replay: () => Effect.succeed("accept" as const),
              drop: Effect.void,
            };
          })
        );
        eq((yield* Effect.exit(dp(artifact)))._tag, "Failure");
        eq(yield* dp(artifact), "accept");
        eq(da, 2);
      })
  );
});
