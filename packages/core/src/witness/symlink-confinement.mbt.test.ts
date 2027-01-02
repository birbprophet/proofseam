import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { readNoFollowBytes } from "../strict-utf8.ts";
import { scanDir } from "./core.ts";
import { readSourceNoFollow, runAnalyze } from "./dx.ts";

const write = (file: string, text: string) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text, "utf8");
};

const withTemp = <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync.native(
        fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-sym-"))
      )
    ),
    use,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

it.live(
  "refuses any symlinked source file whose resolved target leaves the root",
  () =>
    withTemp((dir) =>
      Effect.gen(function* () {
        const TARGETS = [
          "inside",
          "above",
          "sibling",
          "chained",
          "device",
        ] as const;
        const EXTS = ["ts", "lean"] as const;
        const FLAGS = [false, true] as const;
        const completedScanDir = new Set<string>();
        const completedScanDirEscapes = new Set<string>();
        const completedScanDirInside = new Set<string>();
        const completedScanDirSkipped = new Set<string>();
        const completedAnalyze = new Set<string>();
        const completedAnalyzeEscapes = new Set<string>();
        const completedAnalyzeInside = new Set<string>();
        const verdict = yield* exhaustive({
          axes: {
            walker: ["analyze", "scanDir"] as const,
            target: TARGETS,
            ext: EXTS,
            excluded: FLAGS,
          },
          prop: ({ walker, target, ext, excluded }) =>
            Effect.gen(function* () {
              const key = `${target}:${ext}:${String(excluded)}`;
              if (walker === "scanDir" && (ext !== "lean" || excluded)) {
                completedScanDirSkipped.add(key);
                return;
              }
              const cwd = fs.mkdtempSync(path.join(dir, "case-"));
              const targets = {
                inside: path.join(cwd, `shared/mod.${ext}`),
                above: path.join(dir, `above.${ext}`),
                sibling: path.join(`${cwd}-other`, `mod.${ext}`),
                chained: path.join(dir, `above.${ext}`),
                device: "/dev/null",
              };
              const source =
                ext === "lean"
                  ? "theorem ok : True := trivial\n"
                  : "export const now = () => Date.now();\n";
              const real = targets[target];
              if (target !== "device") write(real, source);
              const via = path.join(cwd, "shared/hop");
              fs.mkdirSync(path.join(cwd, "shared"), { recursive: true });
              if (target === "chained") fs.symlinkSync(real, via);
              const rel = `src/mod.${ext}`;
              fs.mkdirSync(path.join(cwd, "src"), { recursive: true });
              if (walker === "analyze")
                write(path.join(cwd, "src/keep.ts"), "export const ok = 1;\n");
              fs.symlinkSync(
                target === "chained" ? via : real,
                path.join(cwd, rel)
              );
              const escapes = target !== "inside";
              const refusedMsg = (text: string) =>
                Str.includes(`Symlinked file escapes root: ${rel}`)(text) ||
                (target === "chained" &&
                  Str.includes("Symlinked file escapes root: shared/hop")(
                    text
                  ));
              if (walker === "scanDir") {
                const outcome = yield* Effect.exit(
                  Effect.try(() => scanDir(cwd))
                );
                if (escapes) {
                  assert.isTrue(Exit.isFailure(outcome));
                  if (Exit.isFailure(outcome)) {
                    const text = String(outcome.cause);
                    assert.isTrue(refusedMsg(text), text);
                    completedScanDirEscapes.add(target);
                    completedScanDir.add(target);
                  }
                } else {
                  assert.isTrue(Exit.isSuccess(outcome));
                  if (Exit.isSuccess(outcome)) {
                    assert.isTrue(outcome.value.has("src.mod"));
                    completedScanDirInside.add(target);
                    completedScanDir.add(target);
                  }
                }
              } else {
                const outcome = yield* Effect.exit(
                  runAnalyze({
                    cwd,
                    operation: "check",
                    ...(excluded
                      ? { exclude: [rel, `shared/mod.${ext}`] }
                      : {}),
                  })
                );
                if (escapes) {
                  assert.isTrue(Exit.isFailure(outcome));
                  if (Exit.isFailure(outcome)) {
                    const text = String(outcome.cause);
                    assert.isTrue(refusedMsg(text), text);
                    completedAnalyzeEscapes.add(key);
                    completedAnalyze.add(key);
                  }
                } else {
                  assert.isTrue(Exit.isSuccess(outcome));
                  if (Exit.isSuccess(outcome)) {
                    if (excluded) assert.strictEqual(outcome.value.exitCode, 0);
                    else if (ext === "ts")
                      assert.strictEqual(outcome.value.exitCode, 2);
                    else assert.strictEqual(outcome.value.exitCode, 0);
                    completedAnalyzeInside.add(key);
                    completedAnalyze.add(key);
                  }
                }
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers(
          [...completedScanDir],
          [...TARGETS],
          "scanDir must check every Lean target"
        );
        assert.sameMembers(
          [...completedScanDirEscapes],
          ["above", "sibling", "chained", "device"]
        );
        assert.sameMembers([...completedScanDirInside], ["inside"]);
        assert.sameMembers(
          [...completedScanDirSkipped],
          Arr.flatMap(TARGETS, (target) =>
            Arr.flatMap(EXTS, (ext) =>
              Arr.map(
                Arr.filter(FLAGS, (excluded) => ext !== "lean" || excluded),
                (excluded) => `${target}:${ext}:${String(excluded)}`
              )
            )
          )
        );
        const analyzeFor = (pick: ReadonlyArray<(typeof TARGETS)[number]>) =>
          Arr.flatMap(pick, (target) =>
            Arr.flatMap(EXTS, (ext) =>
              Arr.map(
                FLAGS,
                (excluded) => `${target}:${ext}:${String(excluded)}`
              )
            )
          );
        assert.sameMembers(
          [...completedAnalyzeEscapes],
          analyzeFor(["above", "sibling", "chained", "device"])
        );
        assert.sameMembers([...completedAnalyzeInside], analyzeFor(["inside"]));
        assert.sameMembers([...completedAnalyze], analyzeFor(TARGETS));
      })
    ),
  60_000
);

it.live(
  "refuses symlinked and non-regular source files via O_NOFOLLOW and fstat regular-file checks",
  () =>
    withTemp((dir) =>
      Effect.gen(function* () {
        const skippedStrictUtf8Parent = new Set<string>();
        const completedRegular = new Set<string>();
        const completedSymlink = new Set<string>();
        const completedDirectory = new Set<string>();
        const completedSymlinkParent = new Set<string>();
        const verdict = yield* exhaustive({
          axes: {
            reader: ["dx", "strictUtf8"] as const,
            kind: ["regular", "symlink", "symlinkParent", "directory"] as const,
          },
          prop: ({ reader, kind }) =>
            Effect.gen(function* () {
              if (kind === "symlinkParent" && reader === "strictUtf8") {
                skippedStrictUtf8Parent.add(reader);
                return;
              }
              const box = fs.mkdtempSync(path.join(dir, "nf-"));
              const content = "export const ok = 1;\n";
              const regular = path.join(box, "ok.ts");
              write(regular, content);
              let target = regular;
              if (kind === "symlink") {
                target = path.join(box, "link.ts");
                fs.symlinkSync(regular, target);
              } else if (kind === "symlinkParent") {
                const realParent = path.join(box, "real-dir");
                const linkedParent = path.join(box, "link-dir");
                write(path.join(realParent, "ok.ts"), content);
                fs.symlinkSync(realParent, linkedParent);
                target = path.join(linkedParent, "ok.ts");
              } else if (kind === "directory") {
                target = path.join(box, "subdir.ts");
                fs.mkdirSync(target, { recursive: true });
              }
              const outcome = yield* Effect.exit(
                Effect.try(() =>
                  reader === "dx"
                    ? readSourceNoFollow(target)
                    : new TextDecoder("utf-8", { fatal: true }).decode(
                        readNoFollowBytes(target)
                      )
                )
              );
              if (kind === "regular") {
                assert.isTrue(Exit.isSuccess(outcome));
                if (Exit.isSuccess(outcome)) {
                  assert.strictEqual(outcome.value, content);
                  completedRegular.add(reader);
                }
                return;
              }
              assert.isTrue(Exit.isFailure(outcome));
              if (Exit.isFailure(outcome)) {
                if (kind === "symlink") {
                  completedSymlink.add(reader);
                } else if (kind === "directory") {
                  assert.include(String(outcome.cause), "Not a regular file:");
                  completedDirectory.add(reader);
                } else {
                  assert.include(
                    String(outcome.cause),
                    "Path traverses a symlink:"
                  );
                  completedSymlinkParent.add(reader);
                }
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...skippedStrictUtf8Parent], ["strictUtf8"]);
        assert.sameMembers([...completedRegular], ["dx", "strictUtf8"]);
        assert.sameMembers([...completedSymlink], ["dx", "strictUtf8"]);
        assert.sameMembers([...completedDirectory], ["dx", "strictUtf8"]);
        assert.sameMembers([...completedSymlinkParent], ["dx"]);
      })
    ),
  60_000
);
