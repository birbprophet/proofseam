import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { auditWorkflow } from "../workflow-hygiene-guard/audit.ts";
import { makeWorkflow, rulesOf, workflowHygieneOps } from "./support.fake.ts";

const { indentBlock } = workflowHygieneOps;

const KCHECK_EXCEPTION_FILES = {
  kcheckRelease: {
    file: ".github/workflows/kcheck-release.yml",
    isKcheck: true,
  },
  readyWorkflow: { file: ".github/workflows/ready.yml", isKcheck: false },
  yamlExt: { file: ".github/workflows/kcheck-release.yaml", isKcheck: false },
} as const;

const KCHECK_EXCEPTION_JOBS = {
  build: { jobId: "build", isBuild: true },
  publish: { jobId: "publish", isBuild: false },
} as const;

const KCHECK_EXCEPTION_TRIGGERS = {
  tagAndDispatch: {
    yaml: `on:
  push:
    tags: ["kcheck-v*"]
  workflow_dispatch: {}`,
    tagOnly: true,
  },
  tagOnly: {
    yaml: `on:
  push:
    tags: ["kcheck-v*"]`,
    tagOnly: true,
  },
  withPullRequest: {
    yaml: `on:
  push:
    tags: ["kcheck-v*"]
  pull_request: {}`,
    tagOnly: false,
  },
  withPullRequestNull: {
    yaml: `on:
  push:
    tags: ["kcheck-v*"]
  pull_request:`,
    tagOnly: false,
  },
  withPullRequestTarget: {
    yaml: `on:
  push:
    tags: ["kcheck-v*"]
  pull_request_target: {}`,
    tagOnly: false,
  },
  withBranches: {
    yaml: `on:
  push:
    tags: ["kcheck-v*"]
    branches: [main]`,
    tagOnly: false,
  },
  withBranchesIgnore: {
    yaml: `on:
  push:
    tags: ["kcheck-v*"]
    branches-ignore: [wip]`,
    tagOnly: false,
  },
  withTagsIgnore: {
    yaml: `on:
  push:
    tags-ignore: ["v0"]`,
    tagOnly: false,
  },
  barePushObject: {
    yaml: `on:
  push: {}`,
    tagOnly: false,
  },
  barePushNull: {
    yaml: `on:
  push:`,
    tagOnly: false,
  },
  pushString: {
    yaml: "on: push",
    tagOnly: false,
  },
  pushArray: {
    yaml: "on: [push, workflow_dispatch]",
    tagOnly: false,
  },
  pullRequestArray: {
    yaml: "on: [pull_request]",
    tagOnly: false,
  },
  emptyTags: {
    yaml: `on:
  push:
    tags: []`,
    tagOnly: false,
  },
  blankTag: {
    yaml: `on:
  push:
    tags: ["   "]`,
    tagOnly: false,
  },
  dispatchOnly: {
    yaml: `on:
  workflow_dispatch: {}`,
    tagOnly: false,
  },
  withSchedule: {
    yaml: `on:
  push:
    tags: ["kcheck-v*"]
  schedule:
    - cron: "0 5 * * *"`,
    tagOnly: false,
  },
  withMergeGroup: {
    yaml: `on:
  push:
    tags: ["kcheck-v*"]
  merge_group: {}`,
    tagOnly: false,
  },
  missingOn: {
    yaml: "",
    tagOnly: false,
  },
} as const;

const KCHECK_EXCEPTION_JOB_SHAPES = {
  darwinMacos15Include: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: x86_64-unknown-linux-gnu
        os: ubuntu-latest
      - target: aarch64-apple-darwin
        os: macos-15`,
    eligible: true,
  },
  darwinMacos15AxisAndInclude: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: [ubuntu-latest]
    include:
      - target: aarch64-apple-darwin
        os: macos-15`,
    eligible: true,
  },
  otherTargetMacos15Include: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: x86_64-apple-darwin
        os: macos-15`,
    eligible: false,
  },
  darwinMacos26Include: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: aarch64-apple-darwin
        os: macos-26`,
    eligible: false,
  },
  darwinMacos14Include: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: aarch64-apple-darwin
        os: macos-14`,
    eligible: false,
  },
  darwinHetznerInclude: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: aarch64-apple-darwin
        os: hetzner`,
    eligible: false,
  },
  darwinBoatInclude: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: aarch64-apple-darwin
        os: boat-arm64`,
    eligible: false,
  },
  directMacos15String: {
    yaml: "runs-on: macos-15",
    eligible: false,
  },
  flatMatrixMacos15: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: [ubuntu-latest, macos-15]`,
    eligible: false,
  },
  darwinMacos15ListValue: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: aarch64-apple-darwin
        os: [macos-15]`,
    eligible: false,
  },
  darwinMacos15ObjValue: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: aarch64-apple-darwin
        os:
          labels: macos-15`,
    eligible: false,
  },
} as const;

export const testKcheckException = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        fileKey: Rec.keys(KCHECK_EXCEPTION_FILES),
        jobKey: Rec.keys(KCHECK_EXCEPTION_JOBS),
        triggerKey: Rec.keys(KCHECK_EXCEPTION_TRIGGERS),
        shapeKey: Rec.keys(KCHECK_EXCEPTION_JOB_SHAPES),
      },
      prop: ({ fileKey, jobKey, triggerKey, shapeKey }) =>
        Effect.sync(() => {
          const fileEntry = KCHECK_EXCEPTION_FILES[fileKey];
          const jobEntry = KCHECK_EXCEPTION_JOBS[jobKey];
          const trigger = KCHECK_EXCEPTION_TRIGGERS[triggerKey];
          const shape = KCHECK_EXCEPTION_JOB_SHAPES[shapeKey];
          const yaml = `name: test
${trigger.yaml === "" ? "" : `${trigger.yaml}\n`}permissions:
  contents: read
jobs:
  ${jobEntry.jobId}:
${indentBlock(shape.yaml, "    ")}
    steps:
      - name: Run check
        run: echo ok
`;
          const rules = Arr.map(
            auditWorkflow({ file: fileEntry.file, content: yaml }),
            (finding) => finding.rule
          );
          const expectedAllowed =
            fileEntry.isKcheck &&
            jobEntry.isBuild &&
            trigger.tagOnly &&
            shape.eligible;
          assert.strictEqual(
            Arr.contains(rules, "allowed-runner"),
            !expectedAllowed,
            `file=${fileKey} job=${jobKey} trigger=${triggerKey} shape=${shapeKey} rules=${Arr.join(rules, ",")}`
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

const SHA_CASES = {
  explicit: {
    script: `sha256sum a.tar.gz b.tar.gz > SHA256SUMS.txt`,
    bad: false,
  },
  explicitVar: {
    script: `sha256sum "dist/app-\${TARGET}.tar.gz" > SHA256SUMS.txt`,
    bad: false,
  },
  checkFile: {
    script: `sha256sum -c SHA256SUMS.txt`,
    bad: false,
  },
  checkStdin: {
    script: `echo "\${sha}  $tmp/elan.tar.gz" | sha256sum -c -`,
    bad: false,
  },
  starExt: {
    script: `sha256sum *.tar.gz > SHA256SUMS.txt`,
    bad: true,
  },
  dirStar: {
    script: `sha256sum dist/* > SHA256SUMS.txt`,
    bad: true,
  },
  absPathGlob: {
    script: `/usr/bin/sha256sum dist/pkg-*.tar.gz > SHA256SUMS.txt`,
    bad: true,
  },
  quotedGlob: {
    script: `sha256sum "dist/*.tar.gz" > SHA256SUMS.txt`,
    bad: true,
  },
  questionGlob: {
    script: `sha256sum dist/pkg-?.tar.gz > SHA256SUMS.txt`,
    bad: true,
  },
  bracketGlob: {
    script: `sha256sum dist/pkg-[ab].tar.gz > SHA256SUMS.txt`,
    bad: true,
  },
  doubleDashGlob: {
    script: `sha256sum -- *.tar.gz > SHA256SUMS.txt`,
    bad: true,
  },
  shasumGlob: {
    script: `shasum -a 256 *.tar.gz > SHA256SUMS.txt`,
    bad: true,
  },
  subLsGlob: {
    script: `sha256sum $(ls *.tar.gz) > SHA256SUMS.txt`,
    bad: true,
  },
  subLsBracketGlob: {
    script: `sha256sum $(ls pkg-[ab].zip) > SHA256SUMS.txt`,
    bad: true,
  },
  quotedSubLsBracketGlob: {
    script: `sha256sum "$(ls pkg-[ab].zip)" > SHA256SUMS.txt`,
    bad: true,
  },
  paramRequired: {
    script: `sha256sum "\${artifact:?}" > SHA256SUMS.txt`,
    bad: false,
  },
  paramRequiredUnquoted: {
    script: `sha256sum \${artifact:?} > SHA256SUMS.txt`,
    bad: false,
  },
  paramDefault: {
    script: `sha256sum "\${artifact:-default}" > SHA256SUMS.txt`,
    bad: false,
  },
  paramDefaultGlob: {
    script: `sha256sum "\${artifact:-*.tar.gz}" > SHA256SUMS.txt`,
    bad: true,
  },
  execBashHeredocGlob: {
    script: `bash <<'EOF'
sha256sum *.tar.gz > SHA256SUMS.txt
EOF`,
    bad: true,
  },
  execWrittenScriptHeredocGlob: {
    script: `cat > "$dir/install.sh" <<'EOF'
sha256sum dist/*.tar.gz > SHA256SUMS.txt
EOF
bash "$dir/install.sh"`,
    bad: true,
  },
  shebangHeredocGlob: {
    script: `cat > "$dir/hash.sh" <<'EOF'
#!/bin/sh
sha256sum dist/*.tar.gz > SHA256SUMS.txt
EOF`,
    bad: true,
  },
  unquotedHeredocSubGlob: {
    script: `cat <<EOF
$(sha256sum *.tar.gz)
EOF`,
    bad: true,
  },
  checkGlob: {
    script: `sha256sum -c *.sha256`,
    bad: true,
  },
  heredocDoc: {
    script: `cat <<'EOF'
sha256sum *.tar.gz
EOF`,
    bad: false,
  },
  shellComment: {
    script: `# sha256sum dist/*
echo ok`,
    bad: false,
  },
} as const;

export const testShaWildcards = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: { caseKey: Rec.keys(SHA_CASES) },
      prop: ({ caseKey }) =>
        Effect.sync(() => {
          const sample = SHA_CASES[caseKey];
          const rules = rulesOf(
            makeWorkflow({
              jobYaml: "runs-on: ubuntu-latest",
              script: sample.script,
            })
          );
          assert.strictEqual(
            Arr.contains(rules, "explicit-sha256sum"),
            sample.bad,
            `case=${caseKey} rules=${Arr.join(rules, ",")}`
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });
