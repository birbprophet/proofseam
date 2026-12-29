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

const FILE = "src/pool.ts";
const SOURCE = `export function reserve(amount: number, cap: number): boolean {
  const tag = "10";
  if (amount < cap) {
    return tag.length > 0 && amount >= 10;
  }
  return false;
}
`;

const makeInput = (
  extra: Partial<C.TargetedMutationInput> = {},
  includeSources = true
): C.TargetedMutationInput => ({
  schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
  ...(includeSources ? { sources: [{ path: FILE, content: SOURCE }] } : {}),
  mutants: [
    {
      id: "flip-cap",
      file: FILE,
      kind: "flipGuard",
      symbol: "reserve",
      occurrence: 0,
      expectedInvariantId: "INV_CAP",
      expectedErrorCode: "ERR_CAP",
    },
    {
      id: "lit-min",
      file: FILE,
      kind: "replaceNumericLiteral",
      symbol: "reserve",
      from: 10,
      to: 11,
      expectedInvariantId: "INV_MIN",
    },
  ],
  observations: [
    {
      id: "flip-cap",
      exitCode: 1,
      output: '{"invariantId":"INV_CAP","errorCode":"ERR_CAP"}',
    },
    {
      id: "lit-min",
      exitCode: 1,
      output: "invariantId=INV_MIN",
    },
  ],
  ...extra,
});

const MASKED = JSON.stringify(
  makeInput({
    observations: [
      {
        id: "flip-cap",
        exitCode: 1,
        output: '{"invariantId":"INV_OTHER","errorCode":"ERR_CAP"}',
      },
      {
        id: "lit-min",
        exitCode: 1,
        output: "invariantId=INV_MIN",
      },
    ],
  })
);

const VALID = JSON.stringify(makeInput());
const ON_DISK = JSON.stringify(makeInput({}, false));

const CASES = {
  valid: [VALID, 0, []],
  masked: [MASKED, 2, ["masked-kill"]],
  proto: [
    `{"__proto__":{"polluted":true},${Str.slice(1)(VALID)}`,
    2,
    ["prototype-pollution"],
  ],
  duplicateKey: [`{"mutants":[],${Str.slice(1)(VALID)}`, 2, ["invalid-input"]],
  unknownKey: [`{"accepted":true,${Str.slice(1)(VALID)}`, 2, ["invalid-input"]],
  notJson: ["{", 2, ["invalid-input"]],
  unreadable: [undefined, 1, []],
} as const;

const NAMES = [
  "valid",
  "masked",
  "proto",
  "duplicateKey",
  "unknownKey",
  "notJson",
  "unreadable",
] as const;

it.effect(
  "gates targeted-mutation requests with exact verdict parity and fail-closed symlink/size checks",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        assert.strictEqual(
          CliContract.evaluateTargetedMutationJson,
          C.evaluateTargetedMutationJson
        );
        putFile(dir)(FILE, SOURCE);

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
                "targeted-mutation",
                ...(form === "positional" ? [input] : [form, input]),
                ...(json ? ["--json"] : []),
              ]);
              assert.strictEqual(result.exitCode, exitCode, result.output);
              const report = yield* S.decodeEffect(
                S.fromJsonString(
                  S.Struct({
                    gate: S.Literal("targeted-mutation"),
                    ok: S.Boolean,
                    verdict: S.NullOr(C.TargetedMutationVerdict),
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
                C.evaluateTargetedMutationJson(raw)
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
          "targeted-mutation",
          diskPath,
          "--cwd",
          dir,
          "--json",
        ]);
        assert.strictEqual(diskRes.exitCode, 0, diskRes.output);

        const outsideDir = fs.mkdtempSync(
          path.join(path.dirname(dir), "proofseam-sym-")
        );
        try {
          const secret = path.join(outsideDir, "secret.ts");
          fs.writeFileSync(secret, SOURCE);
          const symDir = path.join(dir, "sym-escape");
          fs.mkdirSync(path.join(symDir, path.dirname(FILE)), {
            recursive: true,
          });
          fs.symlinkSync(secret, path.join(symDir, FILE));
          const symRes = yield* runCli([
            "gate",
            "targeted-mutation",
            diskPath,
            "--cwd",
            symDir,
            "--json",
          ]);
          assert.strictEqual(symRes.exitCode, 2, symRes.output);
          assert.include(symRes.output, "unresolved-source");
        } finally {
          fs.rmSync(outsideDir, { recursive: true, force: true });
        }

        const bigDir = path.join(dir, "big-case");
        const bigFile = path.join(bigDir, FILE);
        fs.mkdirSync(path.dirname(bigFile), { recursive: true });
        fs.writeFileSync(bigFile, "");
        fs.truncateSync(bigFile, C.MAX_TARGETED_MUTATION_SOURCE_CHARS * 4 + 1);
        const bigRes = yield* runCli([
          "gate",
          "targeted-mutation",
          diskPath,
          "--cwd",
          bigDir,
          "--json",
        ]);
        assert.strictEqual(bigRes.exitCode, 2, bigRes.output);
        assert.include(bigRes.output, "oversized-input");

        const refused = yield* exhaustive({
          axes: {
            flag: [
              "--manifest",
              "--base-manifest",
              "--observed",
              "--known-violations",
              "--base-receipt",
            ],
          } as const,
          prop: ({ flag }) =>
            Effect.gen(function* () {
              const res = yield* Effect.result(
                runCli(["gate", "targeted-mutation", diskPath, flag, diskPath])
              );
              assert.isTrue(Result.isFailure(res), flag);
              if (Result.isFailure(res))
                assert.strictEqual(res.failure.code, "usage");
            }),
        });
        assert.strictEqual(refused._tag, "Passed", JSON.stringify(refused));

        const help = yield* runCli(["gate", "--help"]);
        assert.include(help.output, "proofseam gate targeted-mutation [INPUT]");
        const usage = yield* runCli(["help"]);
        assert.include(usage.output, "|targeted-mutation");
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
