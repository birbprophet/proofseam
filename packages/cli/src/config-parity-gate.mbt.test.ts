import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import * as PublicContract from "./contract.ts";
import { runCli } from "./index.ts";

const TABLE: ReadonlyArray<C.ConfigParitySymbol> = [
  {
    symbolId: "upgradeChoicesOffered",
    expected: { kind: "int", value: "2" },
    bindings: [
      {
        extractor: "lean:Const",
        sourcePath: "lean/Game.lean",
        selector: "Game.upgradeChoicesOffered",
      },
      {
        extractor: "rust:const",
        sourcePath: "rust/constants.rs",
        selector: "UPGRADE_CHOICES_OFFERED",
      },
      {
        extractor: "ts:export",
        sourcePath: "src/constants.ts",
        selector: "upgradeChoicesOffered",
      },
      {
        extractor: "json:jsonpath",
        sourcePath: "config/game.json",
        selector: "$.game.upgradeChoicesOffered",
      },
    ],
  },
  {
    symbolId: "matchOutcome",
    bindings: [
      {
        extractor: "rust:enum",
        sourcePath: "rust/constants.rs",
        selector: "MatchOutcome",
      },
      {
        extractor: "ts:export",
        sourcePath: "src/constants.ts",
        selector: "MatchOutcome",
      },
    ],
  },
];

const DISK_INPUT: C.ConfigParityInput = {
  schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
  seamId: "config-parity-cli-test",
  parityTable: TABLE,
};

const LEAN_SRC =
  "namespace Game\ndef upgradeChoicesOffered : Nat := 2\nend Game\n";
const RUST_SRC =
  "pub const UPGRADE_CHOICES_OFFERED: u32 = 2;\npub enum MatchOutcome { Loss = 0, Win = 1 }\n";
const TS_SRC =
  "export const upgradeChoicesOffered = 2 as const;\nexport enum MatchOutcome { Loss = 0, Win = 1 }\n";
const JSON_SRC = '{"game": {"upgradeChoicesOffered": 2}}';

const INLINE_INPUT: C.ConfigParityInput = {
  ...DISK_INPUT,
  sources: [
    { path: "lean/Game.lean", content: LEAN_SRC },
    { path: "rust/constants.rs", content: RUST_SRC },
    { path: "src/constants.ts", content: TS_SRC },
    { path: "config/game.json", content: JSON_SRC },
  ],
};

const GateOutput = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("gate"),
  gate: S.Literal("config-parity"),
  ok: S.Boolean,
  verdict: C.ConfigParityVerdict,
  error: S.Null,
});

const decodeGateOutput = S.decodeUnknownSync(S.fromJsonString(GateOutput));

const write = (dir: string, rel: string, content: string): string => {
  putFile(dir)(rel, content);
  return path.join(dir, rel);
};

const runConfigParityCli = (args: ReadonlyArray<string>) =>
  runCli(["gate", "config-parity", ...args]).pipe(
    Effect.provide(NodeServices.layer)
  );

it.effect(
  "evaluates config-parity in inline mode for passing and drifting manifests",
  () =>
    Effect.gen(function* () {
      const result = yield* withConsumer((dir) =>
        Effect.gen(function* () {
          const passPath = write(
            dir,
            "pass.json",
            JSON.stringify(INLINE_INPUT)
          );
          const inline = yield* Effect.result(
            runConfigParityCli(["--input", passPath, "--json"])
          );
          assert(Result.isSuccess(inline), JSON.stringify(inline));
          const passRes = inline.success;
          assert.strictEqual(passRes.exitCode, 0, passRes.output);
          const passRep = decodeGateOutput(passRes.output);
          assert.isTrue(passRep.ok);
          assert.isTrue(passRep.verdict.accepted);
          assert.strictEqual(passRep.verdict.totals.symbols, 2);

          const posRes = yield* runConfigParityCli([passPath, "--json"]);
          assert.strictEqual(posRes.exitCode, 0, posRes.output);

          const driftInput: C.ConfigParityInput = {
            ...INLINE_INPUT,
            sources: [
              { path: "lean/Game.lean", content: LEAN_SRC },
              { path: "rust/constants.rs", content: RUST_SRC },
              {
                path: "src/constants.ts",
                content:
                  "export const upgradeChoicesOffered = 3 as const;\nexport enum MatchOutcome { Loss = 0, Win = 1 }\n",
              },
              { path: "config/game.json", content: JSON_SRC },
            ],
          };
          const driftPath = write(
            dir,
            "drift.json",
            JSON.stringify(driftInput)
          );
          const driftRes = yield* runConfigParityCli([
            "--input",
            driftPath,
            "--json",
          ]);
          assert.strictEqual(driftRes.exitCode, 2, driftRes.output);
          const driftRep = decodeGateOutput(driftRes.output);
          assert.isFalse(driftRep.ok);
          assert.isFalse(driftRep.verdict.accepted);
          assert.strictEqual(
            driftRep.verdict.violations[0]?.code,
            "value-mismatch"
          );

          const disallowed = yield* Effect.result(
            runConfigParityCli(["--input", passPath, "--manifest", passPath])
          );
          assert.isTrue(Result.isFailure(disallowed));

          const both = yield* Effect.result(
            runConfigParityCli([passPath, "--input", passPath])
          );
          assert.isTrue(Result.isFailure(both));
          return true;
        })
      );
      assert.isTrue(result);
    })
);

it.effect(
  "reads source files on disk under --cwd with strict UTF-8, oversized, inline-mix, and symlink checks",
  () =>
    Effect.gen(function* () {
      const ok = yield* withConsumer((dir) =>
        Effect.gen(function* () {
          const manifestPath = write(
            dir,
            "parity-table.json",
            JSON.stringify(DISK_INPUT)
          );
          putFile(dir)("lean/Game.lean", LEAN_SRC);
          putFile(dir)("rust/constants.rs", RUST_SRC);
          putFile(dir)("src/constants.ts", TS_SRC);
          putFile(dir)("config/game.json", JSON_SRC);

          const passRes = yield* runConfigParityCli([
            "--input",
            manifestPath,
            "--cwd",
            dir,
            "--json",
          ]);
          assert.strictEqual(passRes.exitCode, 0, passRes.output);
          const passRep = decodeGateOutput(passRes.output);
          assert.isTrue(passRep.verdict.accepted);

          const inlineMixPath = write(
            dir,
            "inline-mix.json",
            JSON.stringify(INLINE_INPUT)
          );
          const mixRes = yield* runConfigParityCli([
            "--input",
            inlineMixPath,
            "--cwd",
            dir,
            "--json",
          ]);
          assert.strictEqual(mixRes.exitCode, 2, mixRes.output);
          assert.strictEqual(
            decodeGateOutput(mixRes.output).verdict.violations[0]?.code,
            "invalid-input"
          );

          const outsideDir = path.join(
            dir,
            "..",
            `outside-${path.basename(dir)}`
          );
          fs.mkdirSync(outsideDir, { recursive: true });
          const outsideFile = path.join(outsideDir, "Game.lean");
          fs.writeFileSync(outsideFile, LEAN_SRC);
          const leanFile = path.join(dir, "lean/Game.lean");
          fs.unlinkSync(leanFile);
          fs.symlinkSync(outsideFile, leanFile);

          const linkedCwd = path.join(outsideDir, "linked-cwd");
          fs.symlinkSync(dir, linkedCwd);
          const malformed = write(dir, "malformed.json", "{}");
          const refused = yield* runConfigParityCli([
            "--input",
            malformed,
            "--cwd",
            linkedCwd,
            "--json",
          ]);
          assert.strictEqual(refused.exitCode, 2, refused.output);
          assert.include(
            decodeGateOutput(refused.output).verdict.violations[0]?.message ??
              "",
            "Working directory"
          );
          const linkedCwdRes = yield* runConfigParityCli([
            "--input",
            manifestPath,
            "--cwd",
            linkedCwd,
            "--json",
          ]);
          assert.strictEqual(linkedCwdRes.exitCode, 2, linkedCwdRes.output);
          const linkedCwdRep = decodeGateOutput(linkedCwdRes.output);
          assert.isFalse(linkedCwdRep.verdict.accepted);
          assert.strictEqual(
            linkedCwdRep.verdict.violations[0]?.code,
            "invalid-input"
          );

          const symRes = yield* runConfigParityCli([
            "--input",
            manifestPath,
            "--cwd",
            dir,
            "--json",
          ]);
          assert.strictEqual(symRes.exitCode, 2, symRes.output);
          const symRep = decodeGateOutput(symRes.output);
          assert.isFalse(symRep.verdict.accepted);
          assert.strictEqual(
            symRep.verdict.violations[0]?.code,
            "unresolved-source"
          );

          fs.unlinkSync(leanFile);
          fs.writeFileSync(leanFile, Buffer.from([0xff, 0xfe, 0xfd]));
          const utf8Res = yield* runConfigParityCli([
            "--input",
            manifestPath,
            "--cwd",
            dir,
            "--json",
          ]);
          assert.strictEqual(utf8Res.exitCode, 2, utf8Res.output);
          assert.strictEqual(
            decodeGateOutput(utf8Res.output).verdict.violations[0]?.code,
            "unresolved-source"
          );

          fs.writeFileSync(
            leanFile,
            Str.repeat(C.MAX_CONFIG_PARITY_SOURCE_CHARS * 4 + 1)("a")
          );
          const bigRes = yield* runConfigParityCli([
            "--input",
            manifestPath,
            "--cwd",
            dir,
            "--json",
          ]);
          assert.strictEqual(bigRes.exitCode, 2, bigRes.output);
          assert.strictEqual(
            decodeGateOutput(bigRes.output).verdict.violations[0]?.code,
            "invalid-input"
          );

          fs.rmSync(outsideDir, { recursive: true, force: true });
          return true;
        })
      );
      assert.isTrue(ok);
    })
);

it.effect(
  "re-exports config-parity contract surface from @proofseam/cli/contract",
  () =>
    Effect.sync(() => {
      assert.strictEqual(
        PublicContract.evaluateConfigParitySeamJson,
        C.evaluateConfigParitySeamJson
      );
      assert.strictEqual(
        PublicContract.CONFIG_PARITY_SCHEMA_VERSION,
        C.CONFIG_PARITY_SCHEMA_VERSION
      );
      assert.strictEqual(
        PublicContract.refuseConfigParitySeam,
        C.refuseConfigParitySeam
      );
    })
);

it.effect(
  "refuses disk-mode manifests referencing more than MAX_CONFIG_PARITY_SOURCES files before reading disk",
  () =>
    Effect.gen(function* () {
      const ok = yield* withConsumer((dir) =>
        Effect.gen(function* () {
          const symbols: Array<C.ConfigParitySymbol> = [];
          for (let i = 0; i < 129; i += 1) {
            symbols.push({
              symbolId: `s${String(i)}`,
              bindings: [
                {
                  extractor: "json:jsonpath",
                  sourcePath: `f${String(i * 2)}.json`,
                  selector: "$.x",
                },
                {
                  extractor: "json:jsonpath",
                  sourcePath: `f${String(i * 2 + 1)}.json`,
                  selector: "$.x",
                },
              ],
            });
          }
          const overCapPath = write(
            dir,
            "over-cap.json",
            JSON.stringify({
              schemaVersion: C.CONFIG_PARITY_SCHEMA_VERSION,
              seamId: "over-cap-cli",
              parityTable: symbols,
            })
          );
          const res = yield* runConfigParityCli([
            "--input",
            overCapPath,
            "--cwd",
            dir,
            "--json",
          ]);
          assert.strictEqual(res.exitCode, 2, res.output);
          const rep = decodeGateOutput(res.output);
          assert.isFalse(rep.ok);
          assert.isFalse(rep.verdict.accepted);
          assert.strictEqual(rep.verdict.violations[0]?.code, "invalid-input");
          assert.include(
            rep.verdict.violations[0]?.message ?? "",
            "exceeds limit"
          );
          return true;
        })
      );
      assert.isTrue(ok);
    })
);
