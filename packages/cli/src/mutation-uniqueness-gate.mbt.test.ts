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
import * as CliContract from "./contract.ts";
import { runCli } from "./index.ts";

const REF_FILE = "src/ref.ts";
const CAND_FILE = "src/cand.py";
const LEAN_FILE = "lean/Seam.lean";
const MBT_ORACLE = "tests/seam.mbt.test.ts";

const REF_SRC = "export const step = (x: number) => x + 1;\n";
const CAND_SRC = "def step(x):\n    return x + 1\n";
const LEAN_SRC = "theorem step_gt (x : Nat) : x + 1 > x := by omega\n";
const MBT_SRC =
  'import { it } from "@effect/vitest";\nit.live("seam step agrees", () => {});\n';

const makeInput = (
  extra: Partial<C.MutationUniquenessInput> = {},
  includeSources = true
): C.MutationUniquenessInput => ({
  schemaVersion: C.MUTATION_UNIQUENESS_SCHEMA_VERSION,
  requireUniversal: true,
  ...(includeSources
    ? {
        sources: [
          { path: REF_FILE, content: REF_SRC },
          { path: CAND_FILE, content: CAND_SRC },
          { path: LEAN_FILE, content: LEAN_SRC },
          { path: MBT_ORACLE, content: MBT_SRC },
        ],
      }
    : {}),
  faults: [
    {
      id: "ref-bump",
      file: REF_FILE,
      find: "x + 1",
      replace: "x + 2",
    },
  ],
  proofs: [
    {
      id: "step-gt",
      file: LEAN_FILE,
      theorem: "step_gt",
      claimedScope: "universal",
    },
  ],
  seamMutations: [
    {
      id: "cand-bump",
      seam: "step_seam",
      side: "candidate",
      file: CAND_FILE,
      referenceFile: REF_FILE,
      candidateFile: CAND_FILE,
      find: "return x + 1",
      replace: "return x + 3",
      oracle: {
        kind: "mbt",
        target: MBT_ORACLE,
        check: "seam step agrees",
      },
      observation: {
        killed: true,
        exitCode: 1,
        killedBy: "seam step agrees",
      },
    },
  ],
  ...extra,
});

const VALID = JSON.stringify(makeInput());
const ON_DISK = JSON.stringify(makeInput({}, false));
const DUP_OUTPUT = JSON.stringify(
  makeInput({
    faults: [
      { id: "a", file: REF_FILE, find: "x + 1", replace: "x + 2" },
      { id: "b", file: REF_FILE, find: "=> x + 1;", replace: "=> x + 2;" },
    ],
  })
);
const VACUOUS = JSON.stringify(
  makeInput({
    sources: [
      { path: REF_FILE, content: REF_SRC },
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: LEAN_FILE,
        content: "theorem step_gt (x : Nat) : x + 1 > x := by sorry\n",
      },
      { path: MBT_ORACLE, content: MBT_SRC },
    ],
  })
);

const CASES = {
  valid: [VALID, 0, []],
  dupOutput: [DUP_OUTPUT, 2, ["duplicate-mutated-output"]],
  vacuous: [VACUOUS, 2, ["vacuous-proof"]],
  proto: [
    `{"__proto__":{"polluted":true},${Str.slice(1)(VALID)}`,
    2,
    ["prototype-pollution"],
  ],
  duplicateKey: [`{"faults":[],${Str.slice(1)(VALID)}`, 2, ["invalid-input"]],
  unknownKey: [`{"accepted":true,${Str.slice(1)(VALID)}`, 2, ["invalid-input"]],
  notJson: ["{", 2, ["invalid-input"]],
  unreadable: [undefined, 1, []],
} as const;

const NAMES = [
  "valid",
  "dupOutput",
  "vacuous",
  "proto",
  "duplicateKey",
  "unknownKey",
  "notJson",
  "unreadable",
] as const;

const DECLARATIVE_TOML = `[[trace-diff]]
name = "step_seam"
reference = ["node", "src/ref.ts"]
candidate = ["python3", "src/cand.py"]
rows = 1
timeout_ms = 1000
max_bytes = 4096
fields = [{ name = "ok", type = "boolean" }]
must_hit = [{ name = "hit", field = "ok", value = true }]

[[seam-mutation]]
name = "cand-bump"
seam = "step_seam"
side = "candidate"
file = "src/cand.py"
reference_file = "src/ref.ts"
candidate_file = "src/cand.py"
find = "return x + 1"
replace = "return x + 3"
oracle = { kind = "mbt", target = "tests/seam.mbt.test.ts", check = "seam step agrees" }
observation = { killed = true, exit_code = 1, killed_by = "seam step agrees" }

[[proof-claim]]
name = "step-gt"
file = "lean/Seam.lean"
theorem = "step_gt"
claimed_scope = "universal"
`;

it.effect(
  "gates mutation-uniqueness JSON and proofseam.toml requests with exact parity and fail-closed on-disk checks",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        assert.strictEqual(
          CliContract.evaluateMutationUniquenessJson,
          C.evaluateMutationUniquenessJson
        );
        putFile(dir)(REF_FILE, REF_SRC);
        putFile(dir)(CAND_FILE, CAND_SRC);
        putFile(dir)(LEAN_FILE, LEAN_SRC);
        putFile(dir)(MBT_ORACLE, MBT_SRC);

        const verdict = yield* exhaustive({
          axes: {
            name: NAMES,
            form: ["positional", "--input"],
            json: [false, true],
          } as const,
          prop: ({ name, form, json }) =>
            Effect.gen(function* () {
              const [raw, exitCode, codes] = CASES[name];
              const input = path.join(dir, `${name}.json`);
              if (raw !== undefined) putFile(dir)(`${name}.json`, raw);
              const result = yield* runCli([
                "gate",
                "mutation-uniqueness",
                ...(form === "positional" ? [input] : [form, input]),
                ...(json ? ["--json"] : []),
              ]);
              assert.strictEqual(result.exitCode, exitCode, result.output);
              const report = yield* S.decodeEffect(
                S.fromJsonString(
                  S.Struct({
                    gate: S.Literal("mutation-uniqueness"),
                    ok: S.Boolean,
                    verdict: S.NullOr(C.MutationUniquenessVerdict),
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
                C.evaluateMutationUniquenessJson(raw)
              );
              assert.sameMembers(
                Arr.dedupe(
                  Arr.map(report.verdict?.violations ?? [], (f) => f.code)
                ),
                [...codes],
                name
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        putFile(dir)("disk.json", ON_DISK);
        const diskPath = path.join(dir, "disk.json");
        const diskRes = yield* runCli([
          "gate",
          "mutation-uniqueness",
          diskPath,
          "--cwd",
          dir,
          "--json",
        ]);
        assert.strictEqual(diskRes.exitCode, 0, diskRes.output);

        putFile(dir)("proofseam.toml", DECLARATIVE_TOML);
        const tomlPath = path.join(dir, "proofseam.toml");
        const tomlRes = yield* runCli([
          "gate",
          "mutation-uniqueness",
          tomlPath,
          "--cwd",
          dir,
          "--json",
        ]);
        assert.strictEqual(tomlRes.exitCode, 0, tomlRes.output);

        const tomlNoCwd = yield* runCli([
          "gate",
          "mutation-uniqueness",
          tomlPath,
          "--json",
        ]);
        assert.strictEqual(tomlNoCwd.exitCode, 2, tomlNoCwd.output);

        putFile(dir)(
          "malformed-trace.toml",
          `trace-diff = [{}]
[[seam-mutation]]
name = "cand-bump"
seam = "undeclared_seam"
side = "candidate"
file = "src/cand.py"
find = "return x + 1"
replace = "return x + 3"
oracle = { kind = "mbt", target = "tests/seam.mbt.test.ts", check = "seam step agrees" }
observation = { killed = true, exit_code = 1, killed_by = "seam step agrees" }
`
        );
        const malformedTomlRes = yield* runCli([
          "gate",
          "mutation-uniqueness",
          path.join(dir, "malformed-trace.toml"),
          "--cwd",
          dir,
          "--json",
        ]);
        assert.strictEqual(
          malformedTomlRes.exitCode,
          2,
          malformedTomlRes.output
        );

        putFile(dir)(
          "forged-inline.json",
          JSON.stringify(
            makeInput(
              {
                proofs: [
                  {
                    id: "forged-missing",
                    file: LEAN_FILE,
                    theorem: "does_not_exist",
                    claimedScope: "universal",
                    statement: "∀ (x : Nat), x + 1 > x",
                  },
                ],
              },
              false
            )
          )
        );
        const forgedInlineCwd = yield* runCli([
          "gate",
          "mutation-uniqueness",
          path.join(dir, "forged-inline.json"),
          "--cwd",
          dir,
          "--json",
        ]);
        assert.strictEqual(forgedInlineCwd.exitCode, 2, forgedInlineCwd.output);
        assert.include(forgedInlineCwd.output, "theorem-missing");

        putFile(dir)(
          "omitted-oracle-evidence.json",
          JSON.stringify({
            schemaVersion: C.MUTATION_UNIQUENESS_SCHEMA_VERSION,
            sources: [{ path: CAND_FILE, content: CAND_SRC }],
            seamMutations: [
              {
                id: "cand-bump",
                seam: "step_seam",
                side: "candidate",
                file: CAND_FILE,
                find: "return x + 1",
                replace: "return x + 3",
                oracle: {
                  kind: "mbt",
                  target: MBT_ORACLE,
                  check: "seam step agrees",
                },
              },
            ],
          })
        );
        const omittedEvidenceRes = yield* runCli([
          "gate",
          "mutation-uniqueness",
          path.join(dir, "omitted-oracle-evidence.json"),
          "--json",
        ]);
        assert.strictEqual(
          omittedEvidenceRes.exitCode,
          2,
          omittedEvidenceRes.output
        );
        assert.include(omittedEvidenceRes.output, "oracle-missing");
        assert.include(omittedEvidenceRes.output, "observation-missing");

        fs.unlinkSync(path.join(dir, CAND_FILE));
        const outside = path.join(dir, "..", `escape-${path.basename(dir)}.py`);
        fs.writeFileSync(outside, CAND_SRC);
        fs.symlinkSync(outside, path.join(dir, CAND_FILE));
        const symlinkRes = yield* runCli([
          "gate",
          "mutation-uniqueness",
          diskPath,
          "--cwd",
          dir,
          "--json",
        ]);
        fs.rmSync(outside, { force: true });
        assert.strictEqual(symlinkRes.exitCode, 2, symlinkRes.output);
        assert.include(symlinkRes.output, "source-missing");

        fs.unlinkSync(path.join(dir, CAND_FILE));
        putFile(dir)(
          CAND_FILE,
          Str.repeat(C.MAX_MUTATION_UNIQUENESS_SOURCE_CHARS * 4 + 10)("x")
        );
        const oversizedRes = yield* runCli([
          "gate",
          "mutation-uniqueness",
          diskPath,
          "--cwd",
          dir,
          "--json",
        ]);
        assert.strictEqual(oversizedRes.exitCode, 2, oversizedRes.output);
        assert.include(oversizedRes.output, "oversized-input");

        for (const flag of ["--manifest", "--observed", "--base-manifest"]) {
          const rejected = yield* Effect.result(
            runCli(["gate", "mutation-uniqueness", diskPath, flag, diskPath])
          );
          assert.isTrue(Result.isFailure(rejected), flag);
        }

        const help = yield* runCli(["gate", "--help"]);
        assert.include(
          help.output,
          "proofseam gate mutation-uniqueness [INPUT]"
        );
        const usage = yield* runCli(["help"]);
        assert.include(usage.output, "|mutation-uniqueness");
      })
    ).pipe(Effect.provide(NodeServices.layer))
);
