import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { auditWorkflow } from "../workflow-hygiene-guard/audit.ts";
import { checkWorkflowHygiene } from "../workflow-hygiene-guard/check.ts";
import { makeWorkflow } from "./support.fake.ts";

export const TIMEOUT = 60_000;
const SCRIPT = "packages/ops/src/workflow-hygiene-guard.ts";

const Manifest = Schema.fromJsonString(
  Schema.Struct({
    guard: Schema.Struct({ steps: Schema.Array(Schema.Json) }),
  })
);

const DEBRIS = [
  "clean",
  "empty",
  "link",
  "bytes",
  "invalidYaml",
  "dirYaml",
  "missing",
] as const;

const decodeUtf8 = (bytes: Buffer): string =>
  new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);

export const testGuardIntegration = (root: string) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "wf-hygiene-"))
    ),
    (dir) =>
      Effect.gen(function* () {
        const manifest = yield* Schema.decodeEffect(Manifest)(
          decodeUtf8(
            fs.readFileSync(path.join(root, "toolchain.manifest.json"))
          )
        );
        assert.deepInclude(manifest.guard.steps, {
          name: "workflow-hygiene",
          cmd: "bun",
          args: ["run", SCRIPT],
        });

        const cliRun = spawnSync("bun", ["run", SCRIPT], {
          cwd: root,
          encoding: "utf8",
        });
        assert.strictEqual(cliRun.status, 0, cliRun.stdout + cliRun.stderr);

        const kcheck = decodeUtf8(
          fs.readFileSync(
            path.join(root, ".github/workflows/kcheck-release.yml")
          )
        );
        assert.deepStrictEqual(
          auditWorkflow({
            file: ".github/workflows/kcheck-release.yml",
            content: kcheck,
          }),
          []
        );

        const ready = decodeUtf8(
          fs.readFileSync(path.join(root, ".github/workflows/ready.yml"))
        );
        assert.deepStrictEqual(
          auditWorkflow({
            file: ".github/workflows/ready.yml",
            content: ready,
          }),
          []
        );

        const mutations = {
          gnuGrep: {
            source: kcheck,
            find: "grep -m1 -E '^[[:space:]]*channel[[:space:]]*='",
            replace: "grep -m1 -E '^\\s*channel\\s*='",
            rule: "portable-grep",
          },
          retiredRunner: {
            source: kcheck,
            find: "os: macos-15",
            replace: "os: macos-14",
            rule: "non-retired-macos-runner",
          },
          wildcardSha: {
            source: kcheck,
            find: "proofseam-kcheck-aarch64-apple-darwin.tar.gz",
            replace: "*.tar.gz",
            rule: "explicit-sha256sum",
          },
          failOpenReleaseView: {
            source: kcheck,
            find: 'release_meta="$(gh release view "$TAG" --repo "$REPO" --json isDraft,assets 2>"$err_file")" || view_rc=$?',
            replace:
              'release_meta="$(gh release view "$TAG" --repo "$REPO" --json isDraft,assets 2>"$err_file")" || true',
            rule: "fail-closed-gh-release-view",
          },
          kcheckStatus500: {
            source: kcheck,
            find: "grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'",
            replace: "grep -Eq '^HTTP/[0-9.]+ 500([[:space:]]|$)'",
            rule: "fail-closed-gh-release-view",
          },
          kcheckStatus404Or500: {
            source: kcheck,
            find: "grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'",
            replace: "grep -Eq '^HTTP/[0-9.]+ (404|500)([[:space:]]|$)'",
            rule: "fail-closed-gh-release-view",
          },
          kcheckStatus400Or404: {
            source: kcheck,
            find: "grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'",
            replace: "grep -Eq '^HTTP/[0-9.]+ 40[04]([[:space:]]|$)'",
            rule: "fail-closed-gh-release-view",
          },
          kcheckStatus40Dot: {
            source: kcheck,
            find: "grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'",
            replace: "grep -Eq '^HTTP/[0-9.]+ 40.([[:space:]]|$)'",
            rule: "fail-closed-gh-release-view",
          },
          kcheckWarnInsteadOfExit: {
            source: kcheck,
            find: 'echo "::error::Failed to confirm HTTP 404 for release ${TAG} (view_err=$(cat "$err_file"), api_rc=${api_rc}, status=${status_line}, api_err=$(cat "$api_err"))" >&2\n            exit 1',
            replace:
              'echo "::error::Failed to confirm HTTP 404 for release ${TAG} (view_err=$(cat "$err_file"), api_rc=${api_rc}, status=${status_line}, api_err=$(cat "$api_err"))" >&2\n            echo warning',
            rule: "fail-closed-gh-release-view",
          },
          kcheckDrop404Negation: {
            source: kcheck,
            find: `if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then`,
            replace: `if [ "$api_rc" -eq 0 ] || printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then`,
            rule: "fail-closed-gh-release-view",
          },
          readyHeredocGrepP: {
            source: ready,
            find: `if ! grep -Fxq "$tc" <<< "$("$elan_home/bin/elan" toolchain list)"; then`,
            replace: `if ! grep -Pq "$tc" <<< "$("$elan_home/bin/elan" toolchain list)"; then`,
            rule: "portable-grep",
          },
          readyHeredocWildcardSha: {
            source: ready,
            find: `echo "\${sha}  $tmp/elan.tar.gz" | sha256sum -c -`,
            replace: `sha256sum $tmp/*.tar.gz`,
            rule: "explicit-sha256sum",
          },
          kcheckMatrixHetzner: {
            source: kcheck,
            find: "os: ubuntu-latest",
            replace: "os: hetzner",
            rule: "allowed-runner",
          },
          kcheckPublishMacos15: {
            source: kcheck,
            find: "runs-on: ubuntu-latest",
            replace: "runs-on: macos-15",
            rule: "allowed-runner",
          },
          kcheckAddPullRequest: {
            source: kcheck,
            find: "  workflow_dispatch: {}",
            replace: "  workflow_dispatch: {}\n  pull_request: {}",
            rule: "allowed-runner",
          },
          kcheckAddBranchPush: {
            source: kcheck,
            find: '    tags: ["kcheck-v*"]',
            replace: '    tags: ["kcheck-v*"]\n    branches: [main]',
            rule: "allowed-runner",
          },
          kcheckOtherTargetMacos: {
            source: kcheck,
            find: "          - target: x86_64-unknown-linux-gnu\n            os: ubuntu-latest",
            replace:
              "          - target: x86_64-unknown-linux-gnu\n            os: macos-15",
            rule: "allowed-runner",
          },
          readyHetzner: {
            source: ready,
            find: "    runs-on: ubuntu-latest",
            replace: "    runs-on: hetzner",
            rule: "allowed-runner",
          },
          readyBoat: {
            source: ready,
            find: "    runs-on: ubuntu-latest",
            replace: "    runs-on: boat-x64",
            rule: "allowed-runner",
          },
          readySelfHostedList: {
            source: ready,
            find: "    runs-on: ubuntu-latest",
            replace: "    runs-on: [self-hosted, linux]",
            rule: "allowed-runner",
          },
          readyRunnerGroup: {
            source: ready,
            find: "    runs-on: ubuntu-latest",
            replace:
              "    runs-on:\n      group: boat-pool\n      labels: ubuntu-latest",
            rule: "allowed-runner",
          },
          readyLabelObject: {
            source: ready,
            find: "    runs-on: ubuntu-latest",
            replace: "    runs-on:\n      labels: hetzner",
            rule: "allowed-runner",
          },
        } as const;

        const mutVerdict = yield* exhaustive({
          axes: { key: Rec.keys(mutations) },
          prop: ({ key }) =>
            Effect.sync(() => {
              const m = mutations[key];
              assert.isTrue(
                Str.includes(m.find)(m.source),
                `missing anchor for ${key}`
              );
              const mutated = Str.replace(m.find, m.replace)(m.source);
              const file =
                m.source === kcheck
                  ? ".github/workflows/kcheck-release.yml"
                  : ".github/workflows/ready.yml";
              const found = Arr.map(
                auditWorkflow({ file, content: mutated }),
                (finding) => finding.rule
              );
              assert.isTrue(
                Arr.contains(found, m.rule),
                `mutation=${key} expected=${m.rule} got=${Arr.join(found, ",")}`
              );
            }),
        });
        assert.strictEqual(
          mutVerdict._tag,
          "Passed",
          JSON.stringify(mutVerdict)
        );

        const fsVerdict = yield* exhaustive({
          axes: { debris: DEBRIS },
          prop: ({ debris }) =>
            Effect.sync(() => {
              const ghDir = path.join(dir, ".github");
              const wfDir = path.join(ghDir, "workflows");
              fs.rmSync(ghDir, { recursive: true, force: true });
              if (debris !== "missing") {
                fs.mkdirSync(wfDir, { recursive: true });
              }
              const cleanYaml = makeWorkflow({
                jobYaml: "runs-on: ubuntu-latest",
                script: "echo ok",
              });
              if (debris === "clean") {
                fs.writeFileSync(path.join(wfDir, "ok.yml"), cleanYaml);
              } else if (debris === "link") {
                const target = path.join(dir, "target.yml");
                fs.writeFileSync(target, cleanYaml);
                fs.symlinkSync(target, path.join(wfDir, "link.yml"));
              } else if (debris === "bytes") {
                fs.writeFileSync(
                  path.join(wfDir, "bad.yml"),
                  Buffer.from([0xff])
                );
              } else if (debris === "invalidYaml") {
                fs.writeFileSync(
                  path.join(wfDir, "bad.yml"),
                  "jobs: [unclosed"
                );
              } else if (debris === "dirYaml") {
                fs.mkdirSync(path.join(wfDir, "dir.yml"));
              }
              const { exitCode } = checkWorkflowHygiene(dir);
              assert.strictEqual(
                exitCode,
                debris === "clean" ? 0 : 1,
                `debris=${debris}`
              );
            }),
        });
        assert.strictEqual(fsVerdict._tag, "Passed", JSON.stringify(fsVerdict));
      }),
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );
