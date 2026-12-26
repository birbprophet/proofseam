import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";

const SUITE = "src/pool.mbt.test.ts";
const FILE = "src/pool.ts";
const CAP: C.PlantedFault = {
  file: FILE,
  find: "amount <= cap",
  replace: "amount < cap",
};
const GUARD: C.PlantedFault = {
  file: FILE,
  find: "if (open && funded) return pay();",
  replace: "if (open) return pay();",
};
const FEE: C.PlantedFault = {
  file: FILE,
  find: "return quote(amount, fee);",
  replace: "return quote(amount, bid);",
};
const specs = (
  breaks: ReadonlyArray<C.PlantedFault>
): C.FaultStrengthSpecsManifest => ({
  mbt: { [SUITE]: { covers: [FILE], breaks } },
});
const BASE = specs([CAP, GUARD]);
const REMOVAL = {
  suite: SUITE,
  file: FILE,
  baseFind: GUARD.find,
  baseReplace: GUARD.replace,
  headFind: null,
  headReplace: null,
};
const WAIVER: C.FaultStrengthWaiver = {
  ...REMOVAL,
  reason: "The guard moved behind a kernel-checked theorem",
  signedOffBy: "@security-reviewer",
  faultPinDigest: C.computeFaultWaiverPin(REMOVAL),
};
const encode = (
  headSpecs: C.FaultStrengthSpecsManifest,
  extra: Partial<C.FaultStrengthDiffInput> = {}
) =>
  JSON.stringify({
    schemaVersion: C.FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
    baseSpecs: BASE,
    headSpecs,
    ...extra,
  });

type Case = readonly [
  raw: string | undefined,
  exitCode: number,
  codes: ReadonlyArray<C.FaultStrengthViolationCode>,
];
const CASES = {
  same: [encode(BASE), 0, []],
  added: [encode(specs([CAP, GUARD, FEE])), 0, []],
  waived: [encode(specs([CAP]), { waivers: [WAIVER] }), 0, []],
  removed: [encode(specs([CAP])), 2, ["fault-removed"]],
  weakened: [
    encode(specs([CAP, { ...GUARD, replace: "" }])),
    2,
    ["fault-weakened"],
  ],
  forged: [
    encode(specs([CAP]), {
      waivers: [{ ...WAIVER, faultPinDigest: C.sha256Digest("forged") }],
    }),
    2,
    ["fault-removed", "forged-waiver"],
  ],
  suiteRemoved: [
    encode({ mbt: {} }),
    2,
    ["fault-removed", "suite-removed", "vacuous-head"],
  ],
  vacuous: [encode(BASE, { baseSpecs: { mbt: {} } }), 2, ["vacuous-baseline"]],
  duplicateKey: [
    `{"headSpecs":{},${Str.slice(1)(encode(BASE))}`,
    2,
    ["invalid-input"],
  ],
  unknownKey: [
    `{"accepted":true,${Str.slice(1)(encode(BASE))}`,
    2,
    ["invalid-input"],
  ],
  notJson: ["{", 2, ["invalid-input"]],
  unreadable: [undefined, 1, []],
} satisfies Readonly<Record<string, Case>>;
const NAMES = [
  "same",
  "added",
  "waived",
  "removed",
  "weakened",
  "forged",
  "suiteRemoved",
  "vacuous",
  "duplicateKey",
  "unknownKey",
  "notJson",
  "unreadable",
] as const satisfies ReadonlyArray<keyof typeof CASES>;

it.effect(
  "gates planted faults on the exact strength verdict and never on malformed input",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            name: NAMES,
            form: ["positional", "--input"],
            json: [false, true],
          } as const,
          prop: ({ name, form, json }) =>
            Effect.gen(function* () {
              const [raw, exitCode, codes]: Case = CASES[name];
              const input = path.join(dir, `${name}.json`);
              if (raw !== undefined) putFile(dir)(`${name}.json`, raw);
              const result = yield* runCli([
                "gate",
                "planted-fault",
                ...(form === "positional" ? [input] : [form, input]),
                ...(json ? ["--json"] : []),
              ]);
              assert.strictEqual(result.exitCode, exitCode, result.output);
              const report = yield* S.decodeEffect(
                S.fromJsonString(
                  S.Struct({
                    gate: S.Literal("planted-fault"),
                    ok: S.Boolean,
                    verdict: S.NullOr(C.FaultStrengthDiffVerdict),
                    error: S.NullOr(S.Struct({ code: S.String })),
                  })
                )
              )(result.output);
              assert.strictEqual(report.ok, exitCode === 0);
              assert.strictEqual(
                report.error?.code,
                raw === undefined ? "io" : undefined
              );
              if (raw === undefined) {
                assert.isNull(report.verdict);
                return;
              }
              assert.deepStrictEqual(
                report.verdict,
                C.evaluateFaultStrengthDiffJson(raw)
              );
              assert.sameMembers(
                Arr.dedupe(
                  Arr.map(report.verdict?.findings ?? [], (f) => f.code)
                ),
                [...codes],
                name
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const same = path.join(dir, "same.json");
        const refused = yield* exhaustive({
          axes: {
            flag: [
              "--input",
              "--manifest",
              "--base-manifest",
              "--observed",
              "--known-violations",
              "--base-receipt",
              "--cwd",
            ],
          } as const,
          prop: ({ flag }) =>
            Effect.gen(function* () {
              const result = yield* Effect.result(
                runCli(["gate", "planted-fault", same, flag, same])
              );
              assert.isTrue(Result.isFailure(result), flag);
              if (Result.isFailure(result))
                assert.strictEqual(result.failure.code, "usage");
            }),
        });
        assert.strictEqual(refused._tag, "Passed", JSON.stringify(refused));
        const bare = yield* Effect.result(
          runCli(["gate", "planted-fault", "--manifest", same])
        );
        assert.isTrue(Result.isFailure(bare));
        const help = yield* runCli(["gate", "--help"]);
        assert.include(help.output, "proofseam gate planted-fault [INPUT]");
        const usage = yield* runCli(["help"]);
        assert.include(usage.output, "|planted-fault|");
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

const SEAMS: C.SeamManifest = {
  schemaVersion: C.SEAM_MANIFEST_RATCHET_SCHEMA_VERSION,
  seams: [
    {
      id: "pool",
      guarantees: [{ kind: "invariant", name: "Solvent" }],
      entrypoints: [
        { file: FILE, symbol: "reserve", exercisedBy: ["src/app.ts"] },
      ],
      controls: [
        {
          _tag: "mutation",
          id: "uncapped",
          targetFile: FILE,
          find: "Math.min(n, 10)",
          replace: "n",
          testFile: SUITE,
          expectedFailure: "caps every reservation",
        },
      ],
      parity: [],
      openObligations: [],
    },
  ],
};
const SOURCES: ReadonlyArray<C.SeamSource> = [
  {
    path: FILE,
    content: "export const reserve = (n: number) => Math.min(n, 10);\n",
  },
  {
    path: "src/app.ts",
    content:
      'import { reserve } from "./pool.ts";\nexport const run = () => reserve(3);\n',
  },
  {
    path: SUITE,
    content: 'it("caps every reservation", () => undefined);\n',
  },
];
const seamRequest = (outcome: "killed" | "survived") =>
  JSON.stringify({
    schemaVersion: C.SEAM_MANIFEST_RATCHET_SCHEMA_VERSION,
    manifest: SEAMS,
    anchor: { _tag: "baseManifest", manifest: SEAMS },
    evidence: {
      manifestDigest: C.computeSeamManifestDigest(SEAMS),
      sourcesDigest: C.computeSeamSourcesDigest(SOURCES),
      guarantees: [
        { seam: "pool", kind: "invariant", name: "Solvent", outcome: "proved" },
      ],
      mutations: [{ seam: "pool", id: "uncapped", outcome }],
      runs: [],
      paired: [],
    },
  });

it.effect(
  "reads a seam request from --manifest exactly as from INPUT and never from both",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        for (const source of SOURCES)
          putFile(dir)(source.path, source.content ?? "");
        putFile(dir)("killed.json", seamRequest("killed"));
        putFile(dir)("survived.json", seamRequest("survived"));
        putFile(dir)("bare.json", JSON.stringify(SEAMS));
        const base = path.join(dir, "bare.json");
        const expected = {
          killed: 0,
          survived: 2,
          bare: 2,
          absent: 1,
        } as const;
        const verdict = yield* exhaustive({
          axes: {
            name: ["killed", "survived", "bare", "absent"],
            anchored: [false, true],
          } as const,
          prop: ({ name, anchored }) =>
            Effect.gen(function* () {
              const input = path.join(dir, `${name}.json`);
              assert.strictEqual(fs.existsSync(input), name !== "absent");
              const rest = [
                "--cwd",
                dir,
                "--json",
                ...(anchored ? ["--base-manifest", base] : []),
              ];
              const gate = ["gate", "seam-manifest"];
              const flagged = yield* runCli([
                ...gate,
                "--manifest",
                input,
                ...rest,
              ]);
              const positional = yield* runCli([...gate, input, ...rest]);
              assert.strictEqual(flagged.exitCode, expected[name]);
              assert.strictEqual(flagged.output, positional.output);
              for (const given of [[input], ["--input", input]]) {
                const both = yield* Effect.result(
                  runCli([...gate, ...given, "--manifest", input, ...rest])
                );
                assert.isTrue(Result.isFailure(both), name);
                if (Result.isFailure(both)) {
                  assert.strictEqual(both.failure.code, "usage");
                  assert.include(both.failure.message, "--manifest");
                }
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
