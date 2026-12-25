import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/test/exhaustive.ts";
import * as K from "../src/cache.ts";
import { runCli } from "../src/index.ts";
import { putFile, withConsumer } from "./consumer-harness.ts";

const TIMEOUT = 60_000;
const BINDING = {
  moduleName: "Main",
  target: "emit",
  theorem: "emit_spec",
  entry: "vectors",
  seed: 1,
  artifactPath: "golden.txt",
};
const onOff = [false, true] as const;
const settled = <A, E>(result: Result.Result<A, E>): A =>
  Result.isFailure(result)
    ? assert.fail(`unexpected failure: ${String(result.failure)}`)
    : result.success;

it.effect(
  "runs one verify mode at a time and refuses every mixture before touching the module",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        putFile(dir)("binding.json", JSON.stringify(BINDING));
        putFile(dir)("base.json", "[]");
        const outcomes = { usage: 0, refused: 0 };
        const verdict = yield* exhaustive({
          axes: {
            show: onOff,
            assay: onOff,
            emitters: onOff,
            base: onOff,
            mint: onOff,
          },
          prop: ({ show, assay, emitters, base, mint }) =>
            Effect.gen(function* () {
              const modes = [show, assay || emitters, base, mint];
              const active = Arr.filter(modes, (on) => on).length;
              const label = JSON.stringify(modes);
              const result = yield* Effect.result(
                runCli([
                  "verify",
                  "Main",
                  "--cwd",
                  dir,
                  ...(show ? ["--show"] : []),
                  ...(assay ? ["--assay", "emit"] : []),
                  ...(emitters ? ["--check-emitters"] : []),
                  ...(base
                    ? ["--base-receipt", path.join(dir, "base.json")]
                    : []),
                  ...(mint ? ["--anti-theater", "binding.json"] : []),
                ])
              );
              if (active > 1) {
                outcomes.usage += 1;
                assert.isTrue(Result.isFailure(result), label);
                if (Result.isFailure(result))
                  assert.strictEqual(result.failure.code, "usage", label);
                return;
              }
              outcomes.refused += 1;
              const ran = yield* Effect.fromResult(result);
              assert.strictEqual(ran.exitCode, 2, label);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.isAbove(outcomes.usage, 0);
        assert.isAbove(outcomes.refused, 0);
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

const FIXED_POLICY = {
  "--allow-empty": ["--allow-empty"],
  "--source": ["--source", "lean/Main.lean"],
  "--sandbox": ["--sandbox", "auto"],
  "--forbid-decl": ["--forbid-decl", "Seam.a"],
  "--lean-path": ["--lean-path", "ext"],
  "--lean-dep": ["--lean-dep", "Dep"],
  "--lean-meta-dep": ["--lean-meta-dep", "Dep"],
  "--olean-dir": ["--olean-dir", "out"],
  "--reuse-oleans": ["--reuse-oleans"],
  "--max-tcb-loc": ["--max-tcb-loc", "9000"],
} as const;
const FIXED_FLAGS = [
  "--allow-empty",
  "--source",
  "--sandbox",
  "--forbid-decl",
  "--lean-path",
  "--lean-dep",
  "--lean-meta-dep",
  "--olean-dir",
  "--reuse-oleans",
  "--max-tcb-loc",
] as const satisfies ReadonlyArray<keyof typeof FIXED_POLICY>;
const BINDINGS = {
  "names Other": { ...BINDING, moduleName: "Other" },
  "Invalid anti-theater binding": { ...BINDING, minPct: 0 },
  "path escapes repo root": { ...BINDING, artifactPath: "../golden.txt" },
  "committed artifact not found": BINDING,
} as const;
const BINDING_FAULTS = [
  "names Other",
  "Invalid anti-theater binding",
  "path escapes repo root",
  "committed artifact not found",
] as const satisfies ReadonlyArray<keyof typeof BINDINGS>;

it.effect(
  "never lets a caller change the policy or evidence that a mint fixes",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const put = putFile(dir);
        const mint = (file: string, extra: ReadonlyArray<string>) =>
          runCli([
            "verify",
            "Main",
            "--cwd",
            dir,
            "--anti-theater",
            file,
            ...extra,
          ]);
        put("binding.json", JSON.stringify(BINDING));
        const flags = yield* exhaustive({
          axes: { flag: FIXED_FLAGS },
          prop: ({ flag }) =>
            Effect.gen(function* () {
              const result = yield* Effect.result(
                mint("binding.json", FIXED_POLICY[flag])
              );
              assert.isTrue(Result.isFailure(result), flag);
              if (Result.isSuccess(result)) return;
              assert.strictEqual(result.failure.code, "usage");
              assert.include(
                result.failure.message,
                `--anti-theater cannot be combined with ${flag}`
              );
            }),
        });
        assert.strictEqual(flags._tag, "Passed", JSON.stringify(flags));
        const files = yield* exhaustive({
          axes: { fault: BINDING_FAULTS },
          prop: ({ fault }) =>
            Effect.gen(function* () {
              put("faulty.json", JSON.stringify(BINDINGS[fault]));
              const result = yield* mint("faulty.json", []);
              assert.strictEqual(result.exitCode, 2, fault);
              assert.include(result.output, fault);
            }),
        });
        assert.strictEqual(files._tag, "Passed", JSON.stringify(files));
        for (const [file, says] of [
          ["absent.json", "not found"],
          ["../binding.json", "escapes --cwd"],
        ] as const) {
          const result = yield* mint(file, []);
          assert.strictEqual(result.exitCode, 2, file);
          assert.include(result.output, says);
        }
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

const SUITES = ["test/a.test.ts", "test/b.test.ts"] as const;
const COVERAGE_FAULTS = [
  "none",
  "oneSuite",
  "lastSuite",
  "lastBreak",
  "editedSymbol",
  "duplicateKey",
  "unknownKey",
  "missingFile",
] as const;
type CoverageFault = (typeof COVERAGE_FAULTS)[number];
const LIVE = "src/live.ts";
const OTHER = "src/other.ts";
const DROPS: Readonly<
  Partial<
    Record<
      CoverageFault,
      {
        readonly kept: ReadonlyArray<number>;
        readonly dropped: ReadonlyArray<number>;
      }
    >
  >
> = {
  oneSuite: { kept: [0], dropped: [1] },
  lastSuite: { kept: [], dropped: [0, 1] },
  lastBreak: { kept: [0, 1], dropped: [0, 1] },
  editedSymbol: { kept: [], dropped: [0, 1] },
};
const coverageInput = (fault: CoverageFault) => {
  const edit = (file: string, n: number) => ({
    file,
    find: `find ${String(n)}`,
    replace: `replace ${String(n)}`,
  });
  const manifest = (kept: ReadonlyArray<number>, breaks: boolean) => ({
    mbt: Rec.fromEntries([
      ...Arr.map(
        kept,
        (i) =>
          [
            SUITES[i] ?? SUITES[0],
            { covers: [LIVE], breaks: [edit(breaks ? LIVE : OTHER, i)] },
          ] as const
      ),
      [
        "test/z.test.ts",
        { covers: [OTHER], breaks: [edit(OTHER, 9)] },
      ] as const,
    ]),
  });
  const lost = DROPS[fault];
  const side = (file: string, head: boolean) => {
    const symbol = fault === "editedSymbol" && file === LIVE;
    return {
      digest: C.sha256Digest(symbol && head ? "edited" : file),
      exports: symbol
        ? [
            {
              name: "run",
              digest: C.sha256Digest("run"),
              suites: head ? [] : SUITES,
              breaks: Arr.map(head ? [] : [0, 1], (n) => ({
                find: edit(LIVE, n).find,
                replace: edit(LIVE, n).replace,
              })),
            },
          ]
        : [],
    };
  };
  return {
    schemaVersion: "coverage-drop/1",
    baseManifest: manifest([0, 1], true),
    headManifest: manifest(lost?.kept ?? [0, 1], fault !== "lastBreak"),
    files: Arr.map([LIVE, OTHER, ...SUITES, "test/z.test.ts"], (file) => ({
      path: file,
      base: side(file, false),
      head: side(file, true),
    })),
    ...(lost === undefined
      ? {}
      : {
          disclosures: Arr.map(lost.dropped, (n) => ({
            _tag: "mutationBreak",
            ...edit(LIVE, n),
            reason: "suite retired",
          })),
        }),
    ...(fault === "unknownKey" ? { waive: true } : {}),
  };
};
const EXPECTED: Readonly<
  Record<CoverageFault, readonly [number, ReadonlyArray<string>]>
> = {
  none: [0, []],
  oneSuite: [0, []],
  lastSuite: [2, ["mutation-coverage-dropped", "suite-coverage-dropped"]],
  lastBreak: [2, ["mutation-coverage-dropped"]],
  editedSymbol: [
    2,
    ["symbol-mutation-coverage-dropped", "symbol-suite-coverage-dropped"],
  ],
  duplicateKey: [2, ["invalid-input"]],
  unknownKey: [2, ["invalid-input"]],
  missingFile: [1, []],
};

it.effect(
  "gates coverage drops on untouched code and fails closed on unreadable or ambiguous input",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const file = path.join(dir, "coverage.json");
        const verdict = yield* exhaustive({
          axes: { fault: COVERAGE_FAULTS, positional: onOff },
          prop: ({ fault, positional }) =>
            Effect.gen(function* () {
              const json = JSON.stringify(coverageInput(fault));
              putFile(dir)(
                "coverage.json",
                fault === "duplicateKey"
                  ? `{"files":[],${Str.slice(1)(json)}`
                  : json
              );
              const at =
                fault === "missingFile" ? path.join(dir, "absent.json") : file;
              const result = yield* runCli([
                "gate",
                "coverage-drop",
                ...(positional ? [at] : ["--input", at]),
                "--json",
              ]);
              const [exitCode, codes] = EXPECTED[fault];
              assert.strictEqual(result.exitCode, exitCode, result.output);
              assert.strictEqual(result.gate?.gate, "coverage-drop");
              assert.strictEqual(result.gate?.ok, exitCode === 0);
              if (fault === "missingFile") {
                assert.strictEqual(result.gate?.error?.code, "io");
                return;
              }
              const judged = yield* S.decodeUnknownEffect(
                C.CoverageDropVerdict
              )(result.gate?.verdict);
              assert.sameMembers(
                Arr.dedupe(Arr.map(judged.violations, (v) => v.code)),
                [...codes],
                fault
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        for (const extra of [
          ["--input", file],
          ["--cwd", dir],
          ["--known-violations", file],
        ]) {
          const result = yield* Effect.result(
            runCli(["gate", "coverage-drop", file, ...extra])
          );
          assert.isTrue(Result.isFailure(result), extra[0]);
          if (Result.isFailure(result))
            assert.strictEqual(result.failure.code, "usage");
        }
        for (const [gate, flags] of [
          ["immutability", ["--base-receipt", file]],
          ["contract-lock", ["--manifest", file]],
        ] as const) {
          const result = yield* Effect.result(
            runCli(["gate", gate, file, ...flags])
          );
          assert.isTrue(Result.isFailure(result), gate);
        }
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

const POLICIES = ["absent", "strict", "auto"] as const;
const policyOf = (sandboxMode: "strict" | "auto") =>
  C.makeVerificationPolicy({
    maxTcbLoc: 2_200,
    leanDeps: [],
    sandboxMode,
    allowAxioms: [],
    vacuityMode: "refute-vacuous",
  });

it.effect(
  "never serves a receipt cached under one policy for another",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const at = (kind: (typeof POLICIES)[number]) => {
          const policy = kind === "absent" ? undefined : policyOf(kind);
          const key = settled(
            K.computeKey(
              S.decodeSync(K.MerkleCacheKeyInput)({
                nodes: [
                  {
                    id: "Main",
                    kind: "module",
                    contentHash: C.sha256Digest("content"),
                    deps: [],
                  },
                ],
                targetId: "Main",
                pin: { toolchain: "tc", backend: "lean4", kernelVersion: "k" },
                ...(policy === undefined
                  ? {}
                  : { policyDigest: policy.policyDigest }),
              })
            )
          );
          const receipt: C.VerificationReceipt = {
            moduleName: "Main",
            specHash: key.closureHash,
            backend: "lean4",
            toolchain: "tc",
            tcbLoc: 1,
            deBruijnBudgetLoc: 2_200,
            theoremCount: 1,
            claims: [{ name: "Main.t", status: "proven", evidence: "kernel" }],
            mode: "strict",
            ...(policy === undefined ? {} : { policy }),
          };
          return { key, receipt };
        };
        const verdict = yield* exhaustive({
          axes: { stored: POLICIES, asked: POLICIES },
          prop: ({ stored, asked }) =>
            Effect.sync(() => {
              const label = `${stored} ${asked}`;
              const cacheDir = path.join(dir, `${stored}-${asked}`);
              const [was, now] = [at(stored), at(asked)];
              const mixed = K.putCachedReceipt({
                cacheDir,
                key: now.key,
                receipt: was.receipt,
              });
              assert.strictEqual(
                Result.isSuccess(mixed),
                stored === asked,
                label
              );
              settled(K.putCachedReceipt({ cacheDir, ...was }));
              const found = settled(
                K.getCachedReceipt({ cacheDir, key: now.key })
              );
              assert.strictEqual(
                found._tag,
                stored === asked ? "Hit" : "Miss",
                label
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  TIMEOUT
);
