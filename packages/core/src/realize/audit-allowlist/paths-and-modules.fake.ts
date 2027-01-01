import { assert } from "@effect/vitest";
import { auditRustCrate, type CrateAllowlist } from "@proofseam/core/realize";
import { runCli } from "@proofseam/core/realize/cli";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { HEADER } from "../crate-fixture.fake.ts";
import {
  auditAllowlistOps,
  BARE_LIBM,
  DECOYS,
  files,
  firstRefusal,
  flag,
  FULL,
  LIBM,
  LISTED,
  MENTIONS,
  MODULES,
  ROOTS,
  SHAPE,
  SHELLS,
  withReusableFixture,
} from "./fixtures.fake.ts";

const { refuses } = auditAllowlistOps;

export const runDevCrateLikeNames = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        at: SHELLS,
        mention: MENTIONS,
        bound: ["", "fn h() -> impl X + use<> {}\n"] as const,
        listed: LISTED,
      },
      prop: ({ at, mention, bound, listed }) =>
        Effect.sync(() => {
          const code = `${bound}${Str.replaceAll("@", mention)(at.shell)}`;
          assert.strictEqual(
            refuses(code, listed),
            at.opaque && listed === "dev",
            JSON.stringify([code, listed])
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const runUnlistedCratePaths = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        root: ROOTS,
        lead: ["", "::"] as const,
        raw: ["", "r#"] as const,
        gap: ["", " ", "/* gap */"] as const,
        module: MODULES,
        listed: LISTED,
      },
      prop: ({ root, lead, raw, gap, module, listed }) =>
        Effect.sync(() => {
          const path = `${gap}${lead}${gap}${raw}libm${gap}`;
          const code = `${module.text}${Str.replaceAll("@", path)(root)}`;
          const imported = Str.includes("use")(root) && !module.declares;
          assert.strictEqual(
            refuses(code, listed),
            listed === "dev" ||
              (listed === "none" && (lead === "::" || imported)),
            JSON.stringify([code, listed])
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const runUnlistedDepsAndDigests = () =>
  withReusableFixture({
    prefix: "proofseam-fixture-",
    baseFiles: files({
      ...SHAPE,
      deps: `${BARE_LIBM}\nb = { path = "../b", features = ["bar"] }`,
    }),
    use: (fixture) =>
      Effect.gen(function* () {
        const digests = new Map<string, string>();
        const verdict = yield* exhaustive({
          axes: {
            dep: flag,
            defaults: flag,
            own: flag,
            path: flag,
            type: flag,
            via: ["flags", "config", "both"] as const,
          },
          prop: (c) => {
            const allowlist: CrateAllowlist = {
              allowedNoStdDeps: c.dep ? [LIBM] : [],
              allowedFeatures: [
                ...(c.path ? ["bar"] : []),
                ...(c.own ? ["default"] : []),
                ...(c.defaults ? ["libm/default"] : []),
              ],
              allowedCrateTypes: c.type ? ["cdylib"] : [],
            };
            const flags = [
              ...(c.dep ? ["--allow-dep", "libm@=0.2.16"] : []),
              ...Arr.flatMap(allowlist.allowedFeatures, (f) => [
                "--allow-feature",
                f,
              ]),
              ...(c.type ? ["--allow-crate-type", "cdylib"] : []),
            ];
            const config = JSON.stringify({
              version: 1,
              mode: "gate",
              realize: {
                crates: [
                  {
                    path: "a",
                    trimWorkspace: true,
                    ...(c.via === "flags" ? {} : allowlist),
                  },
                ],
              },
            });
            fixture.writeFile("proofseam.json", config);
            return Effect.gen(function* () {
              const result = yield* runCli([
                "audit",
                "--cwd",
                fixture.root,
                ...(c.via === "config" ? [] : flags),
              ]);
              const report = result.audit?.crates[0];
              assert.deepStrictEqual(report?.options.allowlist, allowlist);
              const key = JSON.stringify(allowlist);
              const digest = report?.allowlistDigest ?? "";
              assert.strictEqual(digests.get(key) ?? digest, digest);
              digests.set(key, digest);
              assert.include(result.output, digest);
              const refusal = firstRefusal(c);
              assert.strictEqual(result.exitCode, refusal ? 2 : 0);
              assert.strictEqual(
                report?.verdict,
                refusal ? "rejected" : "pass"
              );
              const hit = Arr.findFirst(
                report?.diagnostics ?? [],
                (d) => d.severity === "error"
              );
              assert.deepStrictEqual(
                hit._tag === "Some"
                  ? [hit.value.code, hit.value.symbol]
                  : undefined,
                refusal
              );
            });
          },
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(new Set(digests.values()).size, 32);
      }),
  });

export const runProductionModuleFiles = () =>
  withReusableFixture({
    prefix: "proofseam-fixture-",
    baseFiles: files(SHAPE),
    use: (fixture) =>
      Effect.gen(function* () {
        const names = ["part", "r#part"] as const;
        const layouts = ["part.rs", "part/mod.rs", "part/inner.rs"] as const;
        for (const layout of layouts) {
          fixture.removePath("a/src/part.rs");
          fixture.removePath("a/src/part");
          const verdict = yield* exhaustive({
            axes: {
              production: ["", ...names] as const,
              test: ["", ...names] as const,
              safe: flag,
              decoy: DECOYS,
            },
            prop: ({ production, test, safe, decoy }) => {
              const use = `${decoy.text}${production === "" ? "" : `#[cfg(not(test))]\npub mod ${production}${layout === "part/inner.rs" ? " { pub mod inner; }" : ";"}\n`}${test === "" ? "" : `#[cfg(test)]\nmod ${test};\n`}`;
              fixture.writeFile(
                "a/src/lib.rs",
                `${HEADER}${use}pub fn f(raw: u32) -> u32 { let r = (&raw, 1u32); *r.0 }\n`
              );
              fixture.writeFile(
                `a/src/${layout}`,
                safe ? "pub fn h() {}\n" : "pub fn h() { unsafe {} }\n"
              );
              return Effect.gen(function* () {
                const report = yield* auditRustCrate({
                  cwd: fixture.root,
                  crateDir: "a",
                  trimWorkspace: true,
                  excludeCfgTest: true,
                  allowlist: FULL,
                });
                const clash =
                  test !== "" && (production !== "" || decoy.expands);
                const testOnly = production === "" && test !== "";
                assert.strictEqual(
                  report.verdict,
                  clash || !(safe || testOnly) ? "rejected" : "pass",
                  JSON.stringify([use, layout, report.issues])
                );
              });
            },
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }
      }),
  });
