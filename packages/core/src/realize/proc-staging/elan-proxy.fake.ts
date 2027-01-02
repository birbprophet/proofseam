import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { resolveStagedExec } from "../../staged-exec.ts";
import { LEGS, unpack, withRoot } from "../../staged-harness.fake.ts";
import { runProcSafe, stageProc } from "../proc.ts";
import {
  assertDetached,
  settled,
  ungated,
  withLeg,
  write,
} from "./fixtures.fake.ts";

const PROXY_BODY = '#!/bin/sh\necho "proxy:$*"\n';
const REAL_BODY = (tag: string) => `#!/bin/sh\necho "${tag}:$*"\n`;

const installElanLayout = (i: {
  readonly root: string;
  readonly linkKind: "hardlink" | "symlink" | "copy";
  readonly toolchains: ReadonlyArray<readonly [string, string]>;
  readonly settingsToml?: string | undefined;
}) => {
  const elanHome = path.join(i.root, "elan");
  const binDir = path.join(elanHome, "bin");
  const elanBin = path.join(binDir, "elan");
  const proxyLean = path.join(binDir, "lean");
  write(elanBin, PROXY_BODY);
  if (i.linkKind === "hardlink") fs.linkSync(elanBin, proxyLean);
  else if (i.linkKind === "symlink") fs.symlinkSync("elan", proxyLean);
  else write(proxyLean, PROXY_BODY);
  for (const [dir, tag] of i.toolchains) {
    write(
      path.join(elanHome, "toolchains", dir, "bin", "lean"),
      REAL_BODY(tag)
    );
  }
  if (i.settingsToml !== undefined)
    fs.writeFileSync(path.join(elanHome, "settings.toml"), i.settingsToml);
  return { elanHome, binDir, elanBin, proxyLean };
};

it.live(
  "resolves elan proxy binaries to the active toolchain binary before staging",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          linkKind: ["hardlink", "symlink", "copy"] as const,
          source: [
            "plus-arg",
            "env",
            "override",
            "same-dir-override",
            "child-file-over-override",
            "file-full",
            "file-short",
            "file-bare",
            "default",
          ] as const,
          invocation: ["explicit", "bare"] as const,
        },
        prop: ({ linkKind, source, invocation }) =>
          withRoot((root) =>
            Effect.sync(() => {
              const work = path.join(root, "proj", "sub");
              fs.mkdirSync(work, { recursive: true });
              const proj = path.join(root, "proj");
              const defaultLine =
                'default_toolchain = "leanprover/lean4:v4.36.0"\n';
              const hasParentOverride =
                source === "override" ||
                source === "same-dir-override" ||
                source === "child-file-over-override";
              const overrideSection = hasParentOverride
                ? `[overrides]\n${JSON.stringify(proj)} = "leanprover/lean4:v4.35.0"\n`
                : "";
              const settings = `${defaultLine}${overrideSection}`;
              const { elanHome, binDir, proxyLean } = installElanLayout({
                root,
                linkKind,
                toolchains: [
                  ["leanprover--lean4---v4.36.0", "tc-default"],
                  ["leanprover--lean4---v4.35.0", "tc-override"],
                  ["leanprover--lean4---v4.34.0", "tc-file"],
                  ["leanprover--lean4---v4.33.0", "tc-env"],
                  ["leanprover--lean4---v4.32.0", "tc-plus"],
                ],
                settingsToml: settings,
              });
              if (source === "file-full" || source === "same-dir-override")
                fs.writeFileSync(
                  path.join(proj, "lean-toolchain"),
                  "leanprover/lean4:v4.34.0\n"
                );
              else if (source === "child-file-over-override")
                fs.writeFileSync(
                  path.join(work, "lean-toolchain"),
                  "leanprover/lean4:v4.34.0\n"
                );
              else if (source === "file-short")
                fs.writeFileSync(
                  path.join(proj, "lean-toolchain"),
                  "v4.34.0\n"
                );
              else if (source === "file-bare")
                fs.writeFileSync(path.join(proj, "lean-toolchain"), "4.34.0\n");

              const expectedDir = {
                "plus-arg": "leanprover--lean4---v4.32.0",
                env: "leanprover--lean4---v4.33.0",
                override: "leanprover--lean4---v4.35.0",
                "same-dir-override": "leanprover--lean4---v4.35.0",
                "child-file-over-override": "leanprover--lean4---v4.34.0",
                "file-full": "leanprover--lean4---v4.34.0",
                "file-short": "leanprover--lean4---v4.34.0",
                "file-bare": "leanprover--lean4---v4.34.0",
                default: "leanprover--lean4---v4.36.0",
              }[source];
              const expectedTarget = path.join(
                elanHome,
                "toolchains",
                expectedDir,
                "bin",
                "lean"
              );
              const cmd = invocation === "explicit" ? proxyLean : "lean";
              const args =
                source === "plus-arg"
                  ? ["+leanprover/lean4:v4.32.0", "--run", "p.lean"]
                  : ["--run", "p.lean"];
              const env: NodeJS.ProcessEnv = {
                ELAN_HOME: elanHome,
                PATH: `${binDir}:/usr/bin:/bin`,
                ...(source === "env"
                  ? { ELAN_TOOLCHAIN: "leanprover/lean4:v4.33.0" }
                  : {}),
              };
              const stage = settled(
                stageProc({
                  input: { cmd, args, cwd: work, identity: "fresh" },
                  env,
                })
              );
              const unpacked = unpack(stage);
              assertDetached(ungated(unpacked), {
                target: expectedTarget,
                fd: 3,
              });
              assert.deepStrictEqual(stage.args.slice(3), [
                expectedTarget,
                "--run",
                "p.lean",
              ]);
              assert.strictEqual(stage.pin.identity.path, expectedTarget);
              const repinned = settled(
                stageProc({
                  input: { cmd, args, cwd: work, identity: "fresh" },
                  env,
                  pin: stage.pin,
                })
              );
              assert.deepStrictEqual(repinned.args.slice(3), [
                expectedTarget,
                "--run",
                "p.lean",
              ]);
            })
          ),
      });
      assert.strictEqual(verdict.runs, 54);
    }),
  60_000
);

it.live(
  "fails closed on unsafe elan specifiers, proxy tampering, and toolchain tampering",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          scenario: [
            "missing-plus-no-fallback",
            "missing-env-no-fallback",
            "empty-file-no-fallback",
            "symlink-loop-no-fallback",
            "traversal-specifier",
            "proxy-loop",
            "elan-itself",
            "unrelated-sibling",
            "tampered-pinned-proxy",
            "tampered-toolchain-bin",
          ] as const,
        },
        prop: ({ scenario }) =>
          withRoot((root) =>
            Effect.sync(() => {
              const work = path.join(root, "work");
              fs.mkdirSync(work, { recursive: true });
              const layout = installElanLayout({
                root,
                linkKind: "hardlink",
                toolchains: [["leanprover--lean4---v4.36.0", "tc-default"]],
                settingsToml:
                  'default_toolchain = "leanprover/lean4:v4.36.0"\n',
              });
              const { elanHome, binDir, elanBin, proxyLean } = layout;
              const realLean = path.join(
                elanHome,
                "toolchains",
                "leanprover--lean4---v4.36.0",
                "bin",
                "lean"
              );
              const env: NodeJS.ProcessEnv = {
                ELAN_HOME: elanHome,
                PATH: `${binDir}:/usr/bin:/bin`,
              };
              if (scenario === "missing-plus-no-fallback") {
                const stage = settled(
                  stageProc({
                    input: {
                      cmd: proxyLean,
                      args: ["+leanprover/lean4:v9.9.9", "--version"],
                      cwd: work,
                      identity: "fresh",
                    },
                    env,
                  })
                );
                assert.strictEqual(stage.pin.identity.path, proxyLean);
                assert.deepStrictEqual(stage.args.slice(3), [
                  proxyLean,
                  "+leanprover/lean4:v9.9.9",
                  "--version",
                ]);
                return;
              }
              if (scenario === "missing-env-no-fallback") {
                const envWithTc = {
                  ...env,
                  ELAN_TOOLCHAIN: "leanprover/lean4:v9.9.9",
                };
                const stage = settled(
                  stageProc({
                    input: {
                      cmd: proxyLean,
                      args: ["--version"],
                      cwd: work,
                      identity: "fresh",
                    },
                    env: envWithTc,
                  })
                );
                assert.strictEqual(stage.pin.identity.path, proxyLean);
                return;
              }
              if (scenario === "empty-file-no-fallback") {
                fs.writeFileSync(path.join(work, "lean-toolchain"), "   \n");
                const stage = settled(
                  stageProc({
                    input: {
                      cmd: proxyLean,
                      args: ["--version"],
                      cwd: work,
                      identity: "fresh",
                    },
                    env,
                  })
                );
                assert.strictEqual(stage.pin.identity.path, proxyLean);
                return;
              }
              if (scenario === "symlink-loop-no-fallback") {
                fs.symlinkSync(
                  "lean-toolchain",
                  path.join(work, "lean-toolchain")
                );
                const stage = settled(
                  stageProc({
                    input: {
                      cmd: proxyLean,
                      args: ["--version"],
                      cwd: work,
                      identity: "fresh",
                    },
                    env,
                  })
                );
                assert.strictEqual(stage.pin.identity.path, proxyLean);
                return;
              }
              if (scenario === "traversal-specifier") {
                fs.writeFileSync(
                  path.join(work, "lean-toolchain"),
                  "../../bin\n"
                );
                const stage = settled(
                  stageProc({
                    input: {
                      cmd: proxyLean,
                      args: ["--version"],
                      cwd: work,
                      identity: "fresh",
                    },
                    env,
                  })
                );
                assert.strictEqual(stage.pin.identity.path, proxyLean);
                return;
              }
              if (scenario === "proxy-loop") {
                fs.rmSync(realLean);
                fs.linkSync(elanBin, realLean);
                const stage = settled(
                  stageProc({
                    input: {
                      cmd: proxyLean,
                      args: ["--version"],
                      cwd: work,
                      identity: "fresh",
                    },
                    env,
                  })
                );
                assert.strictEqual(stage.pin.identity.path, proxyLean);
                return;
              }
              if (scenario === "elan-itself") {
                const stage = settled(
                  stageProc({
                    input: {
                      cmd: elanBin,
                      args: ["--version"],
                      cwd: work,
                      identity: "fresh",
                    },
                    env,
                  })
                );
                assert.strictEqual(stage.pin.identity.path, elanBin);
                return;
              }
              if (scenario === "unrelated-sibling") {
                const other = path.join(binDir, "custom");
                write(other, '#!/bin/sh\necho "custom"\n');
                write(
                  path.join(
                    elanHome,
                    "toolchains",
                    "leanprover--lean4---v4.36.0",
                    "bin",
                    "custom"
                  ),
                  REAL_BODY("tc-custom")
                );
                const stage = settled(
                  stageProc({
                    input: {
                      cmd: other,
                      args: [],
                      cwd: work,
                      identity: "fresh",
                    },
                    env,
                  })
                );
                assert.strictEqual(stage.pin.identity.path, other);
                return;
              }
              if (scenario === "tampered-pinned-proxy") {
                assert.isTrue(Result.isSuccess(resolveStagedExec(proxyLean)));
                write(elanBin, '#!/bin/sh\necho "evil"\n');
                fs.rmSync(proxyLean);
                fs.linkSync(elanBin, proxyLean);
                const refused = stageProc({
                  input: { cmd: proxyLean, args: [], cwd: work },
                  env,
                });
                assert(Result.isFailure(refused));
                assert.strictEqual(refused.failure.code, "changed");
                return;
              }
              assert.strictEqual(
                settled(
                  stageProc({
                    input: { cmd: proxyLean, args: [], cwd: work },
                    env,
                  })
                ).pin.identity.path,
                realLean
              );
              write(realLean, '#!/bin/sh\necho "tampered"\n');
              const refused = stageProc({
                input: { cmd: proxyLean, args: [], cwd: work },
                env,
              });
              assert(Result.isFailure(refused));
              assert.strictEqual(refused.failure.code, "changed");
            })
          ),
      });
      assert.strictEqual(verdict.runs, 10);
    }),
  60_000
);

it.live(
  "executes the resolved toolchain binary under Linux bwrap staging when given an elan proxy",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          linkKind: ["hardlink", "symlink"] as const,
          leg: LEGS,
        },
        prop: ({ linkKind, leg }) =>
          withRoot((root) =>
            withLeg(
              leg,
              Effect.gen(function* () {
                const work = path.join(root, "work");
                fs.mkdirSync(work, { recursive: true });
                fs.writeFileSync(
                  path.join(work, "lean-toolchain"),
                  "leanprover/lean4:v4.36.0\n"
                );
                const { elanHome, proxyLean } = installElanLayout({
                  root,
                  linkKind,
                  toolchains: [["leanprover--lean4---v4.36.0", "toolchain"]],
                });
                const out = yield* runProcSafe({
                  cmd: proxyLean,
                  args: ["--run", "producer.lean"],
                  cwd: work,
                  env: { ELAN_HOME: elanHome },
                  identity: "fresh",
                });
                if (leg === "refused") {
                  assert.strictEqual(out.code, 1);
                  assert.match(out.stderr, /failed to spawn: .*bwrap/u);
                  return;
                }
                assert.strictEqual(out.code, 0, out.stderr);
                assert.strictEqual(
                  Str.trim(out.stdout),
                  leg === "staged"
                    ? "toolchain:--run producer.lean"
                    : "proxy:--run producer.lean"
                );
              })
            )
          ),
      });
      assert.strictEqual(verdict.runs, 2 * LEGS.length);
    }),
  60_000
);
