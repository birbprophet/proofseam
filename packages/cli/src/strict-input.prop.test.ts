import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { walkLocalActions } from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { runAnalyzeReport } from "./analyze.ts";
import { readBinding } from "./anti-theater.ts";
import { evaluateBoundaryGate } from "./boundary-gate.ts";
import { readGateInput } from "./cli-shared.ts";
import { readConfig } from "./config.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import {
  loadLocalFiles,
  readConfinedFile,
  readUnlinkedFile,
} from "./contract-gates.ts";
import { inspectEnv } from "./env.ts";
import { runCli } from "./index.ts";
import { loadKnownViolations } from "./known-violations.ts";

const write = (file: string, text: string, malformed: boolean) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  const [before, after] = Str.split("@")(text);
  assert.isDefined(after);
  fs.writeFileSync(
    file,
    Buffer.concat([
      Buffer.from(before),
      malformed ? Buffer.from([0xff]) : Buffer.from("\ufffd"),
      Buffer.from(after),
    ])
  );
};

it.live(
  "accepts encoded replacement characters and refuses malformed bytes and linked ancestors across input readers",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { malformed: [false, true], linked: [false, true] } as const,
          prop: ({ malformed, linked }) =>
            Effect.gen(function* () {
              const root = fs.mkdtempSync(path.join(dir, "case-"));
              const real = path.join(root, "real");
              const link = path.join(root, "link");
              const sub = path.join(real, "sub");
              fs.mkdirSync(sub, { recursive: true });
              fs.symlinkSync(real, link);
              const cwd = path.join(linked ? link : real, "sub");
              const file = path.join(cwd, "input.json");
              const expected = !malformed && !linked;
              const put = (name: string, text: string) =>
                write(path.join(sub, name), text, malformed);
              put("input.json", '{"version":1,"witness":{"theorems":["@"]}}');
              assert.strictEqual(
                Result.isSuccess(yield* Effect.result(readConfig(root, file))),
                expected,
                "config"
              );
              assert.strictEqual(
                Result.isSuccess(yield* readGateInput(file)),
                expected,
                "gate"
              );
              assert.strictEqual(
                Result.isSuccess(readUnlinkedFile(file)),
                expected,
                "manifest"
              );
              assert.strictEqual(
                Result.isSuccess(readConfinedFile({ cwd: root, file })),
                expected,
                "workflow"
              );
              put(
                "input.json",
                '{"moduleName":"A","theorem":"@","entry":"x","target":"x","artifactPath":"a","seed":1}'
              );
              assert.strictEqual(
                Result.isSuccess(
                  yield* Effect.result(
                    readBinding({ cwd: root, file, moduleName: "A" })
                  )
                ),
                expected,
                "binding"
              );
              put(
                "input.json",
                JSON.stringify({
                  entries: [
                    {
                      theorem: "A",
                      owner: "owner",
                      reason: "@",
                      witnessHash: `sha256:${Str.repeat(64)("0")}`,
                    },
                  ],
                })
              );
              assert.strictEqual(
                Result.isSuccess(loadKnownViolations({ file })),
                expected,
                "known violations"
              );
              put("a.ts", 'export const value = "@";');
              const boundary = evaluateBoundaryGate({
                cwd: root,
                roots: [path.relative(root, path.join(cwd, "a.ts"))],
                seamDependencies: { ["require"]: true },
              });
              assert.strictEqual(
                Result.isSuccess(boundary) && boundary.success.accepted,
                expected,
                "boundary"
              );
              assert.strictEqual(
                Result.isSuccess(
                  yield* Effect.result(runAnalyzeReport({ cwd }))
                ),
                expected,
                "analyze"
              );
              put("rust-toolchain.toml", '[toolchain]\nchannel = "@"\n');
              const env = yield* Effect.result(inspectEnv(cwd));
              assert.strictEqual(
                Result.isSuccess(env) && env.success.rustToolchain === "\ufffd",
                expected,
                "env"
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

it.live(
  "lock creation, checking, update and gate refuse a linked manifest ancestor without writing through it",
  () =>
    withConsumer((cwd) =>
      Effect.gen(function* () {
        putFile(cwd)(
          ".github/workflows/ci.yml",
          "name: ci\non: [pull_request, push]\npermissions: { contents: read }\nconcurrency: { group: ci, cancel-in-progress: true }\njobs:\n  gate:\n    runs-on: ubuntu-latest\n    steps:\n      - run: npm test\n"
        );
        const real = path.join(cwd, "real");
        const link = path.join(cwd, "link");
        fs.mkdirSync(real);
        fs.symlinkSync(real, link);
        const manifest = (dir: string) => path.join(dir, "sub", "lock.json");
        const invoke = (dir: string, args: readonly string[]) =>
          Effect.result(
            runCli([
              ...args,
              "--manifest",
              manifest(dir),
              "--cwd",
              cwd,
              "--json",
            ])
          );
        const accepted = (result: Effect.Success<ReturnType<typeof invoke>>) =>
          Result.isSuccess(result) && result.success.exitCode === 0;
        const create = ["lock"];
        assert.isFalse(accepted(yield* invoke(link, create)));
        assert.isFalse(fs.existsSync(path.join(real, "sub")));
        const created = yield* invoke(real, create);
        assert.isTrue(accepted(created), JSON.stringify(created));
        const verdict = yield* exhaustive({
          axes: {
            linked: [false, true],
            action: ["check", "update", "gate"],
          } as const,
          prop: ({ linked, action }) =>
            Effect.gen(function* () {
              const args =
                action === "gate"
                  ? ["gate", "contract-lock"]
                  : ["lock", `--${action}`];
              const result = yield* invoke(linked ? link : real, args);
              assert.strictEqual(
                accepted(result),
                !linked,
                JSON.stringify(result)
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

it.live("root actions allow a fallback only for an absent definition", () =>
  Effect.gen(function* () {
    const doc = { jobs: { test: { steps: [{ uses: "./" }] } } };
    const verdict = yield* exhaustive({
      axes: {
        primary: ["missing", "valid", "malformed", "linked", "directory"],
        alternate: ["missing", "valid", "malformed", "linked"],
      } as const,
      prop: ({ primary, alternate }) =>
        withConsumer((cwd) =>
          Effect.sync(() => {
            const file = path.join(cwd, "action.yml");
            const definition =
              'name: "@"\nruns: { using: composite, steps: [] }\n';
            if (alternate === "linked")
              fs.symlinkSync("absent", path.join(cwd, "action.yaml"));
            if (alternate === "valid" || alternate === "malformed")
              write(
                path.join(cwd, "action.yaml"),
                definition,
                alternate === "malformed"
              );
            if (primary === "linked") fs.symlinkSync("action.yaml", file);
            if (primary === "directory") fs.mkdirSync(file);
            if (primary === "malformed" || primary === "valid")
              write(file, definition, primary === "malformed");
            const files = loadLocalFiles({
              cwd,
              workflows: [JSON.stringify(doc)],
            });
            const walk = walkLocalActions({ doc, files });
            const accepted =
              primary === "valid" ||
              (primary === "missing" && alternate === "valid");
            if (primary === "valid") assert.isUndefined(files["action.yaml"]);
            assert.strictEqual(walk.actions.length, accepted ? 1 : 0);
            assert.strictEqual(walk.missing.length, accepted ? 0 : 1);
          })
        ),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);

it.live(
  "directory actions pin byte-faithful assets and strictly decode selected manifests",
  () =>
    Effect.gen(function* () {
      const doc = { jobs: { test: { steps: [{ uses: "./setup" }] } } };
      const definition = "name: setup\nruns: { using: composite, steps: [] }\n";
      const verdict = yield* exhaustive({
        axes: {
          manifest: ["action.yml", "action.yaml", "Dockerfile"],
          malformed: [false, true],
          last: [0xfe, 0xff],
        } as const,
        prop: ({ manifest, malformed, last }) =>
          withConsumer((cwd) =>
            Effect.sync(() => {
              const png = Buffer.from([
                0x89,
                0x50,
                0x4e,
                0x47,
                13,
                10,
                26,
                10,
                last,
              ]);
              const primary =
                manifest === "action.yaml" ? "action.yaml" : "action.yml";
              const put = putFile(cwd);
              put(`setup/${primary}`, definition);
              put("setup/Dockerfile", "FROM scratch\n");
              if (manifest === "Dockerfile")
                fs.writeFileSync(
                  path.join(cwd, "setup/action.yaml"),
                  Buffer.from([0xff])
                );
              put("setup/notes", "\0base64:literal");
              const icon = path.join(cwd, "setup/icon.png");
              fs.writeFileSync(icon, png);
              if (malformed)
                fs.appendFileSync(
                  path.join(cwd, "setup", manifest),
                  Buffer.from([0xff])
                );
              const files = loadLocalFiles({
                cwd,
                workflows: [JSON.stringify(doc)],
              });
              const walk = walkLocalActions({ doc, files });
              if (malformed) {
                assert.strictEqual(walk.missing.length, 1);
                assert.isEmpty(walk.actions);
                return;
              }
              const expected = {
                [`setup/${primary}`]: definition,
                "setup/Dockerfile": "FROM scratch\n",
                ...(manifest === "Dockerfile"
                  ? { "setup/action.yaml": "\0base64:/w==" }
                  : {}),
                "setup/notes": "\0base64:AGJhc2U2NDpsaXRlcmFs",
                "setup/icon.png": `\0base64:${png.toString("base64")}`,
              };
              assert.strictEqual(walk.actions.length, 1);
              assert.deepStrictEqual(files, expected);
              assert.deepStrictEqual(
                walk.actions,
                walkLocalActions({ doc, files: expected }).actions
              );
              fs.appendFileSync(icon, Buffer.from([0xff]));
              const changed = loadLocalFiles({
                cwd,
                workflows: [JSON.stringify(doc)],
              });
              const changedWalk = walkLocalActions({ doc, files: changed });
              assert.strictEqual(changedWalk.actions.length, 1);
              assert.notDeepEqual(walk.actions, changedWalk.actions);
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
