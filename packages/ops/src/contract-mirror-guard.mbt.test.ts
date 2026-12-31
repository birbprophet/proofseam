import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import {
  ALLOWED_EXTRA_EXPORTS,
  CLI_BARREL,
  CORE_BARREL,
  auditContractMirror,
  checkContractMirror,
  type ExportKind,
} from "./contract-mirror-guard/check.ts";

const TIMEOUT = 60_000;
const ROOT = path.resolve(import.meta.dirname, "../../..");
const SCRIPT = "packages/ops/src/contract-mirror-guard.ts";

const nextSeed = (state: { value: number }): number => {
  state.value = (Math.imul(state.value, 1664525) + 1013904223) >>> 0;
  return state.value;
};

interface GeneratedEntry {
  readonly name: string;
  readonly kind: ExportKind;
  readonly modulePath: string;
  readonly statementType: boolean;
}

const generateEntries = (seed: number): ReadonlyArray<GeneratedEntry> => {
  const state = { value: seed };
  const count = 4 + (nextSeed(state) % 4);
  const modules = ["./alpha.ts", "./beta.ts", "./gamma.ts"];
  const entries: Array<GeneratedEntry> = [];
  for (let i = 0; i < count; i += 1) {
    const kind: ExportKind = i % 2 === 0 ? "value" : "type";
    const modIndex = nextSeed(state) % modules.length;
    const modulePath = modules[modIndex] ?? "./alpha.ts";
    const statementType = kind === "type" && nextSeed(state) % 2 === 0;
    entries.push({
      name: `sym_${String(seed)}_${String(i)}`,
      kind,
      modulePath,
      statementType,
    });
  }
  return entries;
};

const renderCoreBarrel = (entries: ReadonlyArray<GeneratedEntry>): string =>
  Arr.join(
    Arr.map(entries, (entry) => {
      if (entry.statementType) {
        return `export type { ${entry.name} } from "${entry.modulePath}";\n`;
      }
      const spec = entry.kind === "type" ? `type ${entry.name}` : entry.name;
      return `export { ${spec} } from "${entry.modulePath}";\n`;
    }),
    ""
  );

const renderCliSpec = (entry: {
  readonly name: string;
  readonly kind: ExportKind;
  readonly local?: string;
}): string => {
  const body =
    entry.local !== undefined && entry.local !== entry.name
      ? `${entry.local} as ${entry.name}`
      : entry.name;
  return entry.kind === "type" ? `type ${body}` : body;
};

const renderCliBarrel = (
  entries: ReadonlyArray<{
    readonly name: string;
    readonly kind: ExportKind;
    readonly source: string;
    readonly local?: string;
  }>
): string => {
  const bySource = new Map<string, Array<string>>();
  for (const entry of entries) {
    const list = bySource.get(entry.source) ?? [];
    list.push(renderCliSpec(entry));
    bySource.set(entry.source, list);
  }
  const blocks: Array<string> = [];
  for (const [source, specs] of bySource) {
    blocks.push(`export {\n  ${Arr.join(specs, ",\n  ")},\n} from "${source}";\n`);
  }
  return Arr.join(blocks, "");
};

const flipKind = (kind: ExportKind): ExportKind =>
  kind === "type" ? "value" : "type";

const helperEntries = (): ReadonlyArray<{
  readonly name: string;
  readonly kind: ExportKind;
  readonly source: string;
}> =>
  Arr.map([...ALLOWED_EXTRA_EXPORTS.entries()], ([name, meta]) => ({
    name,
    kind: meta.kind,
    source: meta.source,
  }));

const MIRROR_FAULTS = [
  "clean",
  "withHelpers",
  "missing",
  "extra",
  "wrongKind",
  "renamed",
  "aliasedSameName",
  "aliasedNewName",
  "helperWrongKind",
  "coreWrongSource",
  "helperWrongSource",
] as const;

it.effect(
  "accepts generated mirrored barrels and allowed WASM ABI helpers and rejects missing, extra, wrong-kind, renamed, and wrong-source exports",
  () =>
    Effect.gen(function* () {
      assert.strictEqual(ALLOWED_EXTRA_EXPORTS.size, 4);
      const verdict = yield* exhaustive({
        axes: { seed: [1, 2, 3, 4, 5, 6], fault: MIRROR_FAULTS },
        prop: ({ seed, fault }) =>
          Effect.sync(() => {
            const coreEntries = generateEntries(seed);
            const coreSource = renderCoreBarrel(coreEntries);
            const baseCli = Arr.map(coreEntries, (entry) => ({
              name: entry.name,
              kind: entry.kind,
              source: "@proofseam/core/contract",
            }));
            const [first, second] = coreEntries;
            assert.isDefined(first);
            assert.isDefined(second);

            if (fault === "clean") {
              const res = auditContractMirror({
                coreSource,
                cliSource: renderCliBarrel(baseCli),
              });
              assert.isTrue(Result.isSuccess(res));
              if (Result.isSuccess(res)) {
                assert.strictEqual(res.success, coreEntries.length);
              }
              return;
            }

            if (fault === "withHelpers") {
              const res = auditContractMirror({
                coreSource,
                cliSource: renderCliBarrel([...baseCli, ...helperEntries()]),
              });
              assert.isTrue(Result.isSuccess(res));
              if (Result.isSuccess(res)) {
                assert.strictEqual(res.success, coreEntries.length);
              }
              return;
            }

            if (fault === "missing") {
              const dropped = Arr.drop(baseCli, 1);
              const res = auditContractMirror({
                coreSource,
                cliSource: renderCliBarrel(dropped),
              });
              assert.isTrue(Result.isFailure(res));
              if (Result.isFailure(res)) {
                assert.isTrue(
                  Arr.some(
                    res.failure,
                    (line) =>
                      Str.includes(line, "missing") &&
                      Str.includes(line, first.name) &&
                      Str.includes(line, CLI_BARREL)
                  ),
                  Arr.join(res.failure, "\n")
                );
              }
              return;
            }

            if (fault === "extra") {
              const extraName = `extra_${String(seed)}`;
              const res = auditContractMirror({
                coreSource,
                cliSource: renderCliBarrel([
                  ...baseCli,
                  {
                    name: extraName,
                    kind: seed % 2 === 0 ? "type" : "value",
                    source: "@proofseam/core/contract",
                  },
                ]),
              });
              assert.isTrue(Result.isFailure(res));
              if (Result.isFailure(res)) {
                assert.isTrue(
                  Arr.some(
                    res.failure,
                    (line) =>
                      Str.includes(line, "extra") &&
                      Str.includes(line, extraName) &&
                      Str.includes(line, CLI_BARREL)
                  ),
                  Arr.join(res.failure, "\n")
                );
              }
              return;
            }

            if (fault === "wrongKind") {
              const targetIdx = seed % baseCli.length;
              const target = baseCli[targetIdx];
              assert.isDefined(target);
              const mutated = Arr.map(baseCli, (entry, idx) =>
                idx === targetIdx
                  ? { ...entry, kind: flipKind(entry.kind) }
                  : entry
              );
              const res = auditContractMirror({
                coreSource,
                cliSource: renderCliBarrel(mutated),
              });
              assert.isTrue(Result.isFailure(res));
              if (Result.isFailure(res)) {
                assert.isTrue(
                  Arr.some(
                    res.failure,
                    (line) =>
                      Str.includes(line, "wrong export kind") &&
                      Str.includes(line, target.name) &&
                      Str.includes(line, CLI_BARREL)
                  ),
                  Arr.join(res.failure, "\n")
                );
              }
              return;
            }

            if (fault === "renamed") {
              const renamedName = `${first.name}_renamed`;
              const mutated = Arr.map(baseCli, (entry, idx) =>
                idx === 0 ? { ...entry, name: renamedName } : entry
              );
              const res = auditContractMirror({
                coreSource,
                cliSource: renderCliBarrel(mutated),
              });
              assert.isTrue(Result.isFailure(res));
              if (Result.isFailure(res)) {
                assert.isTrue(
                  Arr.some(
                    res.failure,
                    (line) =>
                      Str.includes(line, "missing") &&
                      Str.includes(line, first.name) &&
                      Str.includes(line, CLI_BARREL)
                  ) &&
                    Arr.some(
                      res.failure,
                      (line) =>
                        Str.includes(line, "extra") &&
                        Str.includes(line, renamedName) &&
                        Str.includes(line, CLI_BARREL)
                    ),
                  Arr.join(res.failure, "\n")
                );
              }
              return;
            }

            if (fault === "aliasedSameName") {
              const mutated = Arr.map(baseCli, (entry, idx) =>
                idx === 0 ? { ...entry, local: second.name } : entry
              );
              const res = auditContractMirror({
                coreSource,
                cliSource: renderCliBarrel(mutated),
              });
              assert.isTrue(Result.isFailure(res));
              if (Result.isFailure(res)) {
                assert.isTrue(
                  Arr.some(
                    res.failure,
                    (line) =>
                      Str.includes(line, "aliased re-export") &&
                      Str.includes(line, second.name) &&
                      Str.includes(line, first.name) &&
                      Str.includes(line, CLI_BARREL)
                  ),
                  Arr.join(res.failure, "\n")
                );
              }
              return;
            }

            if (fault === "aliasedNewName") {
              const aliasName = `${first.name}_alias`;
              const mutated = Arr.map(baseCli, (entry, idx) =>
                idx === 0
                  ? { ...entry, name: aliasName, local: first.name }
                  : entry
              );
              const res = auditContractMirror({
                coreSource,
                cliSource: renderCliBarrel(mutated),
              });
              assert.isTrue(Result.isFailure(res));
              if (Result.isFailure(res)) {
                assert.isTrue(
                  Arr.some(
                    res.failure,
                    (line) =>
                      Str.includes(line, "aliased re-export") &&
                      Str.includes(line, aliasName) &&
                      Str.includes(line, CLI_BARREL)
                  ),
                  Arr.join(res.failure, "\n")
                );
              }
              return;
            }

            if (fault === "helperWrongKind") {
              const helpers = helperEntries();
              const targetIdx = seed % helpers.length;
              const target = helpers[targetIdx];
              assert.isDefined(target);
              const mutatedHelpers = Arr.map(helpers, (helper, idx) =>
                idx === targetIdx
                  ? { ...helper, kind: flipKind(helper.kind) }
                  : helper
              );
              const res = auditContractMirror({
                coreSource,
                cliSource: renderCliBarrel([...baseCli, ...mutatedHelpers]),
              });
              assert.isTrue(Result.isFailure(res));
              if (Result.isFailure(res)) {
                assert.isTrue(
                  Arr.some(
                    res.failure,
                    (line) =>
                      Str.includes(line, "wrong export kind") &&
                      Str.includes(line, target.name) &&
                      Str.includes(line, CLI_BARREL)
                  ),
                  Arr.join(res.failure, "\n")
                );
              }
              return;
            }

            if (fault === "coreWrongSource") {
              const mutated = Arr.map(baseCli, (entry, idx) =>
                idx === 0
                  ? { ...entry, source: "@proofseam/core/realize" }
                  : entry
              );
              const res = auditContractMirror({
                coreSource,
                cliSource: renderCliBarrel(mutated),
              });
              assert.isTrue(Result.isFailure(res));
              if (Result.isFailure(res)) {
                assert.isTrue(
                  Arr.some(
                    res.failure,
                    (line) =>
                      Str.includes(line, "unexpected re-export source") &&
                      Str.includes(line, first.name) &&
                      Str.includes(line, CLI_BARREL)
                  ),
                  Arr.join(res.failure, "\n")
                );
              }
              return;
            }

            const helpers = helperEntries();
            const targetIdx = seed % helpers.length;
            const target = helpers[targetIdx];
            assert.isDefined(target);
            const mutatedHelpers = Arr.map(helpers, (helper, idx) =>
              idx === targetIdx
                ? { ...helper, source: "@proofseam/core/contract" }
                : helper
            );
            const res = auditContractMirror({
              coreSource,
              cliSource: renderCliBarrel([...baseCli, ...mutatedHelpers]),
            });
            assert.isTrue(Result.isFailure(res));
            if (Result.isFailure(res)) {
              assert.isTrue(
                Arr.some(
                  res.failure,
                  (line) =>
                    Str.includes(line, "unexpected re-export source") &&
                    Str.includes(line, target.name) &&
                    Str.includes(line, CLI_BARREL)
                ),
                Arr.join(res.failure, "\n")
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const MALFORMED_KINDS = [
  "duplicateSameBlock",
  "duplicateAcrossBlocks",
  "duplicateMixedKind",
  "unparsable",
  "empty",
  "directive",
  "starExport",
  "defaultExport",
  "localDecl",
  "noSource",
  "emptySpecifiers",
  "stringLiteralName",
  "importAttribute",
] as const;

const malformedSource = (
  kind: (typeof MALFORMED_KINDS)[number],
  fromSpecifier: string
): { readonly source: string; readonly expectedFragment: string } => {
  if (kind === "duplicateSameBlock") {
    return {
      source: `export { alpha, alpha } from "${fromSpecifier}";\n`,
      expectedFragment: "duplicate export 'alpha'",
    };
  }
  if (kind === "duplicateAcrossBlocks") {
    return {
      source: `export { alpha } from "${fromSpecifier}";\nexport { alpha } from "${fromSpecifier}";\n`,
      expectedFragment: "duplicate export 'alpha'",
    };
  }
  if (kind === "duplicateMixedKind") {
    return {
      source: `export { alpha } from "${fromSpecifier}";\nexport type { alpha } from "${fromSpecifier}";\n`,
      expectedFragment: "duplicate export 'alpha'",
    };
  }
  if (kind === "unparsable") {
    return {
      source: `export { alpha from "${fromSpecifier}";\n`,
      expectedFragment: "cannot parse barrel",
    };
  }
  if (kind === "empty") {
    return {
      source: "   \n\n",
      expectedFragment: "barrel exports nothing",
    };
  }
  if (kind === "directive") {
    return {
      source: `"use strict";\nexport { alpha } from "${fromSpecifier}";\n`,
      expectedFragment: "unexpected directive",
    };
  }
  if (kind === "starExport") {
    return {
      source: `export * from "${fromSpecifier}";\n`,
      expectedFragment: "unexpected statement 'ExportAllDeclaration'",
    };
  }
  if (kind === "defaultExport") {
    return {
      source: "export default 1;\n",
      expectedFragment: "unexpected statement 'ExportDefaultDeclaration'",
    };
  }
  if (kind === "localDecl") {
    return {
      source: "export const alpha = 1;\n",
      expectedFragment: "local export declaration is not allowed",
    };
  }
  if (kind === "noSource") {
    return {
      source: "const alpha = 1;\nexport { alpha };\n",
      expectedFragment: "named export without 'from' source is not allowed",
    };
  }
  if (kind === "emptySpecifiers") {
    return {
      source: `export {} from "${fromSpecifier}";\n`,
      expectedFragment: "empty export list",
    };
  }
  if (kind === "stringLiteralName") {
    return {
      source: `export { alpha as "alpha" } from "${fromSpecifier}";\n`,
      expectedFragment: "string literal export name 'alpha' is not allowed",
    };
  }
  return {
    source: `export { alpha } from "${fromSpecifier}" with { type: "json" };\n`,
    expectedFragment: "import attributes on export",
  };
};

it.effect(
  "rejects duplicate, unparsable, empty, and non-re-export barrel constructs in either barrel",
  () =>
    Effect.gen(function* () {
      const validCore = 'export { alpha } from "./alpha.ts";\n';
      const validCli = 'export { alpha } from "@proofseam/core/contract";\n';
      const verdict = yield* exhaustive({
        axes: { side: ["core", "cli"] as const, kind: MALFORMED_KINDS },
        prop: ({ side, kind }) =>
          Effect.sync(() => {
            const targetFile = side === "core" ? CORE_BARREL : CLI_BARREL;
            const fromSpecifier =
              side === "core" ? "./alpha.ts" : "@proofseam/core/contract";
            const bad = malformedSource(kind, fromSpecifier);
            const res = auditContractMirror({
              coreSource: side === "core" ? bad.source : validCore,
              cliSource: side === "cli" ? bad.source : validCli,
            });
            assert.isTrue(Result.isFailure(res), `${side}:${kind}`);
            if (Result.isFailure(res)) {
              assert.isTrue(
                Arr.some(
                  res.failure,
                  (line) =>
                    Str.includes(line, targetFile) &&
                    Str.includes(line, bad.expectedFragment)
                ),
                `${side}:${kind} -> ${Arr.join(res.failure, "\n")}`
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const Manifest = Schema.fromJsonString(
  Schema.Struct({
    guard: Schema.Struct({ steps: Schema.Array(Schema.Json) }),
  })
);

const FS_CASES = [
  "clean",
  "missingCore",
  "missingCli",
  "symlinkCore",
  "symlinkCli",
  "dirCli",
  "badUtf8Core",
  "badUtf8Cli",
  "drift",
] as const;

const runGuard = (args: ReadonlyArray<string>) =>
  spawnSync("bun", ["run", SCRIPT, ...args], { cwd: ROOT, encoding: "utf8" });

it.effect(
  "runs in the guard lane on the live repository and fails closed on missing, symlinked, directory, or non-UTF-8 barrels",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() =>
        fs.mkdtempSync(
          path.join(fs.realpathSync(os.tmpdir()), "contract-mirror-")
        )
      ),
      (dir) =>
        Effect.gen(function* () {
          const manifest = yield* Schema.decodeEffect(Manifest)(
            new TextDecoder("utf-8", { fatal: true }).decode(
              fs.readFileSync(path.join(ROOT, "toolchain.manifest.json"))
            )
          );
          assert.deepInclude(manifest.guard.steps, {
            name: "contract-mirror",
            cmd: "bun",
            args: ["run", SCRIPT],
          });

          const live = checkContractMirror(ROOT);
          assert.strictEqual(live.exitCode, 0, live.text);
          assert.isTrue(Str.includes(live.text, CLI_BARREL));
          assert.isTrue(Str.includes(live.text, CORE_BARREL));

          const cliOk = runGuard([]);
          assert.strictEqual(cliOk.status, 0, cliOk.stdout + cliOk.stderr);
          assert.strictEqual(cliOk.stdout, live.text);

          const corePath = path.join(dir, CORE_BARREL);
          const cliPath = path.join(dir, CLI_BARREL);
          const decoyPath = path.join(dir, "decoy.ts");

          const verdict = yield* exhaustive({
            axes: { fsCase: FS_CASES },
            prop: ({ fsCase }) =>
              Effect.sync(() => {
                fs.rmSync(path.join(dir, "packages"), {
                  recursive: true,
                  force: true,
                });
                fs.rmSync(decoyPath, { force: true });
                fs.mkdirSync(path.dirname(corePath), { recursive: true });
                fs.mkdirSync(path.dirname(cliPath), { recursive: true });
                const validCore =
                  'export { alpha, type Beta } from "./alpha.ts";\n';
                const validCli =
                  'export { alpha, type Beta } from "@proofseam/core/contract";\n';
                fs.writeFileSync(decoyPath, validCore);

                if (fsCase === "clean") {
                  fs.writeFileSync(corePath, validCore);
                  fs.writeFileSync(cliPath, validCli);
                  const res = checkContractMirror(dir);
                  assert.strictEqual(res.exitCode, 0, res.text);
                  return;
                }

                if (fsCase === "missingCore") {
                  fs.writeFileSync(cliPath, validCli);
                  const res = checkContractMirror(dir);
                  assert.strictEqual(res.exitCode, 1);
                  assert.isTrue(Str.includes(res.text, CORE_BARREL), res.text);
                  return;
                }

                if (fsCase === "missingCli") {
                  fs.writeFileSync(corePath, validCore);
                  const res = checkContractMirror(dir);
                  assert.strictEqual(res.exitCode, 1);
                  assert.isTrue(Str.includes(res.text, CLI_BARREL), res.text);
                  return;
                }

                if (fsCase === "symlinkCore") {
                  fs.symlinkSync(decoyPath, corePath);
                  fs.writeFileSync(cliPath, validCli);
                  const res = checkContractMirror(dir);
                  assert.strictEqual(res.exitCode, 1);
                  assert.isTrue(
                    Str.includes(res.text, "symbolic link is not allowed"),
                    res.text
                  );
                  return;
                }

                if (fsCase === "symlinkCli") {
                  fs.writeFileSync(corePath, validCore);
                  fs.symlinkSync(decoyPath, cliPath);
                  const res = checkContractMirror(dir);
                  assert.strictEqual(res.exitCode, 1);
                  assert.isTrue(
                    Str.includes(res.text, "symbolic link is not allowed"),
                    res.text
                  );
                  return;
                }

                if (fsCase === "dirCli") {
                  fs.writeFileSync(corePath, validCore);
                  fs.mkdirSync(cliPath, { recursive: true });
                  const res = checkContractMirror(dir);
                  assert.strictEqual(res.exitCode, 1);
                  assert.isTrue(
                    Str.includes(res.text, "not a regular file"),
                    res.text
                  );
                  return;
                }

                if (fsCase === "badUtf8Core") {
                  fs.writeFileSync(corePath, Buffer.from([0xff, 0xfe]));
                  fs.writeFileSync(cliPath, validCli);
                  const res = checkContractMirror(dir);
                  assert.strictEqual(res.exitCode, 1);
                  assert.isTrue(
                    Str.includes(res.text, "invalid UTF-8 bytes"),
                    res.text
                  );
                  return;
                }

                if (fsCase === "badUtf8Cli") {
                  fs.writeFileSync(corePath, validCore);
                  fs.writeFileSync(cliPath, Buffer.from([0xff, 0xfe]));
                  const res = checkContractMirror(dir);
                  assert.strictEqual(res.exitCode, 1);
                  assert.isTrue(
                    Str.includes(res.text, "invalid UTF-8 bytes"),
                    res.text
                  );
                  return;
                }

                fs.writeFileSync(corePath, validCore);
                fs.writeFileSync(
                  cliPath,
                  'export { alpha } from "@proofseam/core/contract";\n'
                );
                const res = checkContractMirror(dir);
                assert.strictEqual(res.exitCode, 1);
                assert.isTrue(
                  Str.includes(res.text, "missing type export 'Beta'") &&
                    Str.includes(res.text, CLI_BARREL),
                  res.text
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

          const cliFail = runGuard([dir]);
          assert.strictEqual(cliFail.status, 1);
          assert.isTrue(
            Str.includes(cliFail.stdout, "Beta") &&
              Str.includes(cliFail.stdout, CLI_BARREL),
            cliFail.stdout
          );

          const missingRoot = runGuard([path.join(dir, "nonexistent-root")]);
          assert.strictEqual(missingRoot.status, 1);
          assert.isTrue(
            Str.includes(missingRoot.stdout, "contract mirror guard:"),
            missingRoot.stdout
          );
        }),
      (dir) =>
        Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
    ),
  TIMEOUT
);
