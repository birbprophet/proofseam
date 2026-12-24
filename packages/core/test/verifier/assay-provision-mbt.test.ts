import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  DEFAULT_LEAN_DIR,
  HOST_PLATFORM,
  readAssayLibraries,
  readAssayLibrariesFor,
  verifierLeanDirs,
} from "../../src/verifier/assay-libs.ts";
import {
  ASSAY_BUNDLE_FILES,
  assayCacheRoot,
  buildEnv,
  provisionAssayLibraries,
} from "../../src/verifier/assay-provision.ts";

const TIMEOUT = 120_000;
const NAMES = ["assay", "plausible"] as const;
const libDir = (base: string, name: string) =>
  path.join(base, ".lake/packages", name, ".lake/build/lib/lean");
const rootOlean = (base: string) =>
  path.join(libDir(base, "assay"), "Assay.olean");

const withTemp = <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "assay-npm-")))
    ),
    use,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const BUILDS = [
  "honest",
  "honest",
  "honest",
  "forged",
  "partial",
  "failing",
] as const;
const DAMAGE = ["none", "none", "none", "flip", "drop", "add", "wipe"] as const;

it.live(
  "serves only pinned library bytes across builds, cache damage, and platforms",
  () =>
    withTemp((dir) =>
      Effect.gen(function* () {
        const source =
          Arr.filter(verifierLeanDirs(), (d) =>
            fs.existsSync(rootOlean(d))
          )[0] ?? DEFAULT_LEAN_DIR;
        const expected = readAssayLibraries([source]);
        assert.isTrue(Result.isSuccess(expected));
        const install = (into: string) => {
          for (const name of NAMES)
            fs.cpSync(libDir(source, name), libDir(into, name), {
              recursive: true,
            });
        };
        const forge = (base: string) => {
          fs.chmodSync(rootOlean(base), 0o644);
          fs.appendFileSync(rootOlean(base), "x");
        };
        const verdict = yield* checkTape({
          seed: 0x257_0001,
          runs: 16,
          gen: (t) => ({
            damage: Arr.makeBy(3, () => t.pick(DAMAGE) ?? "none"),
            builds: Arr.makeBy(3, () => t.pick(BUILDS) ?? "honest"),
            alien: t.int(0, 7) === 0,
          }),
          prop: ({ damage, builds, alien }) =>
            Effect.gen(function* () {
              const cacheRoot = fs.mkdtempSync(path.join(dir, "cache-"));
              const platform = alien ? "linux-riscv64" : HOST_PLATFORM;
              const entries = () =>
                Arr.map(fs.readdirSync(cacheRoot), (e) =>
                  path.join(cacheRoot, e)
                );
              let cached = false;
              yield* Effect.forEach(
                Arr.zip(damage, builds),
                ([hurt, kind]) =>
                  Effect.gen(function* () {
                    const [entry] = entries();
                    if (cached && entry !== undefined && hurt !== "none") {
                      cached = false;
                      if (hurt === "flip") forge(entry);
                      if (hurt === "drop") fs.rmSync(rootOlean(entry));
                      if (hurt === "add")
                        fs.writeFileSync(
                          path.join(libDir(entry, "assay"), "Extra.olean"),
                          "x"
                        );
                      if (hurt === "wipe")
                        fs.rmSync(entry, { recursive: true, force: true });
                    }
                    let builtIn: string | undefined;
                    const result = yield* provisionAssayLibraries({
                      bundleDir: DEFAULT_LEAN_DIR,
                      cacheRoot,
                      platform,
                      build: (project) =>
                        Effect.suspend(() => {
                          builtIn = project;
                          assert.deepStrictEqual(
                            Arr.map(ASSAY_BUNDLE_FILES, (f) =>
                              fs.readFileSync(path.join(project, f), "utf8")
                            ),
                            Arr.map(ASSAY_BUNDLE_FILES, (f) =>
                              fs.readFileSync(
                                path.join(DEFAULT_LEAN_DIR, f),
                                "utf8"
                              )
                            )
                          );
                          if (kind === "failing")
                            return Effect.fail("build failed");
                          install(project);
                          if (kind === "forged") forge(project);
                          if (kind === "partial")
                            fs.rmSync(libDir(project, "plausible"), {
                              recursive: true,
                            });
                          return Effect.void;
                        }),
                    }).pipe(Effect.result);
                    const honest = kind === "honest";
                    const label = `${hurt} ${kind} ${platform}`;
                    assert.strictEqual(
                      Result.isSuccess(result),
                      !alien && (cached || honest),
                      label
                    );
                    assert.strictEqual(
                      builtIn !== undefined,
                      !alien && !cached,
                      label
                    );
                    if (alien) {
                      assert.deepStrictEqual(entries(), [], label);
                      return;
                    }
                    if (
                      Result.isSuccess(result) &&
                      Result.isSuccess(expected)
                    ) {
                      assert.deepStrictEqual(
                        Arr.map(result.success, ([f]) => f),
                        Arr.map(expected.success, ([f]) => f),
                        label
                      );
                      cached = true;
                      assert.strictEqual(entries().length, 1, label);
                      assert.isTrue(
                        Result.isSuccess(
                          readAssayLibrariesFor(platform)(entries())
                        ),
                        label
                      );
                    }
                    assert.isFalse(
                      Arr.some(fs.readdirSync(cacheRoot), (e) =>
                        Str.startsWith("build-")(e)
                      ),
                      label
                    );
                  }),
                { concurrency: 1, discard: true }
              );
              fs.rmSync(cacheRoot, { recursive: true, force: true });
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "never lets a missing bundle or the caller's Lean environment reach the build",
  () =>
    withTemp((dir) =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x257_0002,
          runs: 40,
          gen: (t) => ({
            absent: t.pick(ASSAY_BUNDLE_FILES) ?? "lakefile.toml",
            hostile:
              t.pick([
                "LEAN_PATH",
                "LEAN_SRC_PATH",
                "LEAN_SYSROOT",
                "LAKE",
                "LAKE_HOME",
                "LAKE_PKG_URL_MAP",
                "LAKE_ARTIFACT_CACHE",
                "GIT_DIR",
                "GIT_CONFIG_GLOBAL",
                "LD_PRELOAD",
              ] as const) ?? "LEAN_PATH",
            xdg: t.pick(["", "relative", "./x", "/abs/cache"] as const) ?? "",
          }),
          prop: ({ absent, hostile, xdg }) =>
            Effect.gen(function* () {
              const bundleDir = fs.mkdtempSync(path.join(dir, "bundle-"));
              for (const f of ASSAY_BUNDLE_FILES)
                if (f !== absent)
                  fs.copyFileSync(
                    path.join(DEFAULT_LEAN_DIR, f),
                    path.join(bundleDir, f)
                  );
              let built = false;
              const result = yield* provisionAssayLibraries({
                bundleDir,
                cacheRoot: path.join(dir, "cache"),
                platform: HOST_PLATFORM,
                build: () =>
                  Effect.sync(() => {
                    built = true;
                  }),
              }).pipe(Effect.result);
              assert.isTrue(Result.isFailure(result));
              assert.isFalse(built);
              const [env] = buildEnv({
                PATH: "/usr/bin",
                HTTPS_PROXY: "http://proxy",
                [hostile]: "/evil",
              });
              assert.isUndefined(env[hostile]);
              assert.strictEqual(env["HTTPS_PROXY"], "http://proxy");
              const root = assayCacheRoot({ XDG_CACHE_HOME: xdg });
              assert.isTrue(path.isAbsolute(root));
              assert.strictEqual(
                root,
                path.join(
                  xdg === "/abs/cache"
                    ? xdg
                    : path.join(os.homedir(), ".cache"),
                  "proofseam/assay"
                )
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);
