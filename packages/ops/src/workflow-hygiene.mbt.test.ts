import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { auditWorkflow } from "./workflow-hygiene-guard/audit.ts";
import { checkWorkflowHygiene } from "./workflow-hygiene-guard/check.ts";

const TIMEOUT = 60_000;
const ROOT = path.resolve(import.meta.dirname, "../../..");
const SCRIPT = "packages/ops/src/workflow-hygiene-guard.ts";

const Manifest = Schema.fromJsonString(
  Schema.Struct({
    guard: Schema.Struct({ steps: Schema.Array(Schema.Json) }),
  })
);

const indentBlock = (text: string, spaces: string): string =>
  Arr.join(
    Arr.map(Str.split("\n")(text), (line) =>
      line === "" ? "" : `${spaces}${line}`
    ),
    "\n"
  );

const makeWorkflow = (input: {
  readonly jobYaml: string;
  readonly script: string;
}): string => `name: test
on:
  workflow_dispatch: {}
permissions:
  contents: read
jobs:
  check:
${indentBlock(input.jobYaml, "    ")}
    steps:
      - name: Run check
        run: |
${indentBlock(input.script, "          ")}
`;

const rulesOf = (content: string) =>
  Arr.map(
    auditWorkflow({ file: ".github/workflows/test.yml", content }),
    (finding) => finding.rule
  );

const RUNNERS = {
  ubuntu: { yaml: "runs-on: ubuntu-latest", macos: false },
  macos15: { yaml: "runs-on: macos-15", macos: true },
  macosLatest: { yaml: "runs-on: macos-latest", macos: true },
  matrixUbuntu: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: [ubuntu-latest, ubuntu-24.04]`,
    macos: false,
  },
  matrixMacos: {
    yaml: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: x86_64-unknown-linux-gnu
        os: ubuntu-latest
      - target: aarch64-apple-darwin
        os: macos-15`,
    macos: true,
  },
  matrixDynamic: {
    yaml: "runs-on: ${{ matrix.target.os }}",
    macos: true,
  },
  arrayMacos: {
    yaml: "runs-on: [self-hosted, macOS, ARM64]",
    macos: true,
  },
  missingRunsOn: {
    yaml: "timeout-minutes: 5",
    macos: true,
  },
} as const;

const GREP_FORMS = {
  posixSpace: {
    script: `grep -m1 -E '^[[:space:]]*channel[[:space:]]*=' rust-toolchain.toml`,
    alwaysBad: false,
    macosBad: false,
  },
  gnuSpace: {
    script: `grep -m1 -E '^\\s*channel\\s*=' rust-toolchain.toml`,
    alwaysBad: false,
    macosBad: true,
  },
  gnuDigit: {
    script: `grep -E '^\\d+$' version.txt`,
    alwaysBad: false,
    macosBad: true,
  },
  gnuWord: {
    script: `grep -E '\\w+' names.txt`,
    alwaysBad: false,
    macosBad: true,
  },
  perlFlag: {
    script: `grep -P 'foo' file.txt`,
    alwaysBad: true,
    macosBad: true,
  },
  perlCluster: {
    script: `grep -Pq '\\d+' file.txt`,
    alwaysBad: true,
    macosBad: true,
  },
  perlLong: {
    script: `grep --perl-regexp 'foo' file.txt`,
    alwaysBad: true,
    macosBad: true,
  },
  fixedStrings: {
    script: `grep -F '\\s' file.txt`,
    alwaysBad: false,
    macosBad: false,
  },
  explicitOptE: {
    script: `grep -e '\\s+' file.txt`,
    alwaysBad: false,
    macosBad: true,
  },
  longRegexp: {
    script: `grep --regexp='\\d+' file.txt`,
    alwaysBad: false,
    macosBad: true,
  },
  escapedBackslash: {
    script: `grep -E '\\\\s' file.txt`,
    alwaysBad: false,
    macosBad: false,
  },
  subShell: {
    script: `val="$(grep -m1 -E '^\\s*channel=' rust-toolchain.toml)"`,
    alwaysBad: false,
    macosBad: true,
  },
  backtickShell: {
    script: "val=`grep -E '^\\s*channel=' rust-toolchain.toml`",
    alwaysBad: false,
    macosBad: true,
  },
  envWrapped: {
    script: `env LC_ALL=C grep -E '^\\s*channel=' rust-toolchain.toml`,
    alwaysBad: false,
    macosBad: true,
  },
  absPath: {
    script: `/usr/bin/grep -E '^\\s*channel=' rust-toolchain.toml`,
    alwaysBad: false,
    macosBad: true,
  },
  heredocDoc: {
    script: `cat <<'EOF'
grep -P 'example' file.txt
EOF`,
    alwaysBad: false,
    macosBad: false,
  },
  quotedJsonHeredoc: {
    script: `cat <<'EOF'
{"cmd": "grep -P 'example' file.txt"}
EOF`,
    alwaysBad: false,
    macosBad: false,
  },
  execBashHeredoc: {
    script: `bash <<'EOF'
grep -Pq '\\d+' file.txt
EOF`,
    alwaysBad: true,
    macosBad: true,
  },
  execWrittenScriptHeredoc: {
    script: `cat > "$dir/install.sh" <<'EOF'
set -euo pipefail
grep -Pq '\\d+' file.txt
EOF
bash "$dir/install.sh"`,
    alwaysBad: true,
    macosBad: true,
  },
  shebangHeredoc: {
    script: `cat > "$dir/helper.sh" <<'EOF'
#!/usr/bin/env bash
grep -Pq '\\d+' file.txt
EOF`,
    alwaysBad: true,
    macosBad: true,
  },
  unquotedHeredocSub: {
    script: `cat <<EOF
result=$(grep -P 'foo' file.txt)
EOF`,
    alwaysBad: true,
    macosBad: true,
  },
  unquotedHeredocBacktick: {
    script: "cat <<EOF\nresult=`grep -P 'foo' file.txt`\nEOF",
    alwaysBad: true,
    macosBad: true,
  },
  unquotedHeredocEscaped: {
    script: `cat <<EOF
\\$(grep -P 'foo' file.txt)
EOF`,
    alwaysBad: false,
    macosBad: false,
  },
  colorBeforePerlShort: {
    script: `grep --color -P 'foo' file.txt`,
    alwaysBad: true,
    macosBad: true,
  },
  colourBeforePerlLong: {
    script: `grep --colour --perl-regexp 'foo' file.txt`,
    alwaysBad: true,
    macosBad: true,
  },
  colorBeforeGnuEscape: {
    script: `grep --color '\\s' file.txt`,
    alwaysBad: false,
    macosBad: true,
  },
  perlAfterPositional: {
    script: `grep foo -P file.txt`,
    alwaysBad: true,
    macosBad: true,
  },
  perlLongAfterPositional: {
    script: `grep foo --perl-regexp file.txt`,
    alwaysBad: true,
    macosBad: true,
  },
  dashPAfterDoubleDash: {
    script: `grep foo -- -P`,
    alwaysBad: false,
    macosBad: false,
  },
  shellComment: {
    script: `# grep -P 'example' file.txt
echo ok`,
    alwaysBad: false,
    macosBad: false,
  },
} as const;

it.effect("enforces portable grep across runner and command matrices", () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        runner: Rec.keys(RUNNERS),
        form: Rec.keys(GREP_FORMS),
      },
      prop: ({ runner, form }) =>
        Effect.sync(() => {
          const r = RUNNERS[runner];
          const g = GREP_FORMS[form];
          const rules = rulesOf(
            makeWorkflow({ jobYaml: r.yaml, script: g.script })
          );
          const expectedBad = g.alwaysBad || (r.macos && g.macosBad);
          assert.strictEqual(
            Arr.contains(rules, "portable-grep"),
            expectedBad,
            `runner=${runner} form=${form} rules=${Arr.join(rules, ",")}`
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);

const MACOS_LABELS = {
  macos11: { label: "macos-11", retired: true },
  macos12: { label: "macos-12", retired: true },
  macos13: { label: "macos-13", retired: true },
  macos13Large: { label: "macos-13-large", retired: true },
  macos13Xlarge: { label: "macos-13-xlarge", retired: true },
  macos14: { label: "macos-14", retired: true },
  macos14Large: { label: "macos-14-large", retired: true },
  macos14Xlarge: { label: "macos-14-xlarge", retired: true },
  macOS14Case: { label: "macOS-14", retired: true },
  macos15: { label: "macos-15", retired: false },
  macos15Intel: { label: "macos-15-intel", retired: false },
  macos26: { label: "macos-26", retired: false },
  macosLatest: { label: "macos-latest", retired: false },
  ubuntuLatest: { label: "ubuntu-latest", retired: false },
} as const;

const PLACEMENTS = [
  "runs-on-string",
  "runs-on-array",
  "matrix-list",
  "matrix-include",
] as const;

const jobYamlFor = (
  placement: (typeof PLACEMENTS)[number],
  label: string
): string => {
  if (placement === "runs-on-string") return `runs-on: ${label}`;
  if (placement === "runs-on-array") return `runs-on: [self-hosted, ${label}]`;
  if (placement === "matrix-list") {
    return `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: [ubuntu-latest, ${label}]`;
  }
  return `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: aarch64-apple-darwin
        os: ${label}`;
};

it.effect("rejects retired macOS runner labels in every placement", () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        labelKey: Rec.keys(MACOS_LABELS),
        placement: PLACEMENTS,
      },
      prop: ({ labelKey, placement }) =>
        Effect.sync(() => {
          const { label, retired } = MACOS_LABELS[labelKey];
          const jobYaml = jobYamlFor(placement, label);
          const rules = rulesOf(makeWorkflow({ jobYaml, script: "echo ok" }));
          assert.strictEqual(
            Arr.contains(rules, "non-retired-macos-runner"),
            retired,
            `label=${label} placement=${placement} rules=${Arr.join(rules, ",")}`
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);

const RUNNER_POLICY_LABELS = {
  ubuntuLatest: { label: "ubuntu-latest", allowed: true },
  ubuntu2404: { label: "ubuntu-24.04", allowed: false },
  ubuntuLatestCase: { label: "Ubuntu-Latest", allowed: false },
  hetzner: { label: "hetzner", allowed: false },
  selfHosted: { label: "self-hosted", allowed: false },
  boatBare: { label: "boat", allowed: false },
  boatLinux: { label: "boat-linux-x64", allowed: false },
  boatArm: { label: "boat-arm64", allowed: false },
  macos15: { label: "macos-15", allowed: false },
  macos14: { label: "macos-14", allowed: false },
  macosLatest: { label: "macos-latest", allowed: false },
  windowsLatest: { label: "windows-latest", allowed: false },
} as const;

const RUNNER_POLICY_FORMS = {
  plainString: {
    render: (label: string) => `runs-on: ${label}`,
    alwaysBad: false,
  },
  singleList: {
    render: (label: string) => `runs-on: [${label}]`,
    alwaysBad: true,
  },
  mixedList: {
    render: (label: string) => `runs-on: [ubuntu-latest, ${label}]`,
    alwaysBad: true,
  },
  labelObjectString: {
    render: (label: string) => `runs-on:
  labels: ${label}`,
    alwaysBad: true,
  },
  labelObjectList: {
    render: (label: string) => `runs-on:
  labels: [ubuntu-latest, ${label}]`,
    alwaysBad: true,
  },
  runnerGroupOnly: {
    render: (label: string) => `runs-on:
  group: ${label}`,
    alwaysBad: true,
  },
  runnerGroupWithUbuntu: {
    render: (label: string) => `runs-on:
  group: ${label}
  labels: ubuntu-latest`,
    alwaysBad: true,
  },
  matrixAxis: {
    render: (label: string) => `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: [ubuntu-latest, ${label}]`,
    alwaysBad: false,
  },
  matrixIncludeOnly: {
    render: (label: string) => `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: x86_64-unknown-linux-gnu
        os: ubuntu-latest
      - target: aarch64-apple-darwin
        os: ${label}`,
    alwaysBad: false,
  },
  matrixExtended: {
    render: (label: string) => `runs-on: \${{ matrix.os }}
strategy:
  matrix: {arch: [x64, arm], include: [{os: ${label}}]}`,
    alwaysBad: false,
  },
  matrixMixed: {
    render: (label: string) => `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    arch: [x64, arm]
    include: [{extra: a}, {arch: arm, os: ${label}}, {arch: x64, os: ubuntu-latest}, {extra: b}, {arch: other, os: ubuntu-latest}]`,
    alwaysBad: false,
  },
  matrixInherited: {
    render: (label: string) => `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: [${label}]
    arch: [x64, arm64]
    exclude: [{arch: arm64}]
    include: [{arch: x64, extra: a}, {extra: b}]`,
    alwaysBad: false,
  },
  matrixAxisWithInclude: {
    render: (label: string) => `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: [ubuntu-latest]
    include:
      - target: extra
        os: ${label}`,
    alwaysBad: false,
  },
  matrixValueList: {
    render: (label: string) => `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os:
      - [ubuntu-latest, ${label}]`,
    alwaysBad: true,
  },
  matrixValueGroupObj: {
    render: (label: string) => `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os:
      - group: ${label}
        labels: ubuntu-latest`,
    alwaysBad: true,
  },
  matrixValueLabelObj: {
    render: (label: string) => `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os:
      - labels: ${label}`,
    alwaysBad: true,
  },
} as const;

const UNRESOLVABLE_RUNNERS = {
  missingRunsOn: "timeout-minutes: 5",
  emptyString: 'runs-on: ""',
  paddedUbuntu: 'runs-on: " ubuntu-latest "',
  nullRunsOn: "runs-on: null",
  numberRunsOn: "runs-on: 42",
  emptyList: "runs-on: []",
  emptyObject: "runs-on: {}",
  varsExpr: "runs-on: ${{ vars.RUNNER }}",
  inputsExpr: "runs-on: ${{ inputs.runner }}",
  needsOutputExpr: "runs-on: ${{ needs.pick.outputs.runner }}",
  ternaryExpr:
    "runs-on: \"${{ github.event_name == 'push' && 'ubuntu-latest' || 'hetzner' }}\"",
  interpolatedExpr: `runs-on: "ubuntu-\${{ matrix.ver }}"
strategy:
  matrix:
    ver: [latest]`,
  nestedMatrixProp: `runs-on: \${{ matrix.target.os }}
strategy:
  matrix:
    target:
      - os: ubuntu-latest`,
  paddedMatrixExpr: `runs-on: " \${{ matrix.os }} "
strategy:
  matrix:
    os: [ubuntu-latest]`,
  matrixMissingStrategy: "runs-on: ${{ matrix.os }}",
  matrixDynamicJson: `runs-on: \${{ matrix.os }}
strategy:
  matrix: \${{ fromJSON(needs.select.outputs.matrix) }}`,
  matrixAxisDynamic: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: \${{ fromJSON(needs.select.outputs.os) }}`,
  matrixAxisEmpty: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: []`,
  matrixAxisNumber: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: [42]`,
  matrixIncludeDynamic: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include: \${{ fromJSON(needs.select.outputs.inc) }}`,
  matrixIncludeEmpty: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include: []`,
  matrixIncludeNonRecord: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - ubuntu-latest`,
  matrixIncludeMissingKey: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: x86_64-unknown-linux-gnu`,
  standalone: `runs-on: \${{ matrix.os }}
strategy:
  matrix: {os: [ubuntu-latest], arch: [x64], include: [{arch: arm64}]}`,
  caseCollision: `runs-on: \${{ matrix.os }}
strategy:
  matrix: {os: [ubuntu-latest], include: [{OS: boat}]}`,
  excludedOriginal: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: [ubuntu-latest]
    arch: [x64, arm64]
    exclude: [{arch: arm64}]
    include: [{arch: arm64, os: ubuntu-latest}, {arch: arm64}]`,
  ambiguousAxis: `runs-on: \${{ matrix.os }}
strategy:
  matrix: {os: [ubuntu-latest], arch: [x64], ARCH: [x64]}`,
  dynamicExclude: `runs-on: \${{ matrix.os }}
strategy:
  matrix: {os: [ubuntu-latest], exclude: "\${{ inputs.exclude }}"}`,
  matrixAxisWithDynamicInclude: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: [ubuntu-latest]
    include: \${{ fromJSON(needs.select.outputs.inc) }}`,
  matrixAxisWithNonRecordInclude: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: [ubuntu-latest]
    include:
      - ubuntu-latest`,
  missingAxis: `runs-on: \${{ matrix.os }}
strategy:
  matrix: {arch: [x64, arm]}`,
  missingFinalRunner: `runs-on: \${{ matrix.os }}
strategy:
  matrix: {arch: [x64, arm], include: [{arch: x64, os: ubuntu-latest}, {extra: a}, {arch: other, os: ubuntu-latest}]}`,
  standaloneAfterExtension: `runs-on: \${{ matrix.os }}
strategy:
  matrix: {arch: [x64], include: [{os: ubuntu-latest}, {arch: arm}]}`,
  matrixIncludeWithOtherAxes: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    target: [a, b]
    include:
      - target: a
        os: ubuntu-latest`,
  matrixValueNestedExpr: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    os: ["\${{ vars.OS }}"]`,
  matrixIncludeNestedExpr: `runs-on: \${{ matrix.os }}
strategy:
  matrix:
    include:
      - target: linux
        os: "\${{ inputs.os }}"`,
} as const;

it.effect(
  "refuses non-ubuntu-latest runners across strings, lists, objects, matrices, and unresolvable expressions",
  () =>
    Effect.gen(function* () {
      const matrixVerdict = yield* exhaustive({
        axes: {
          labelKey: Rec.keys(RUNNER_POLICY_LABELS),
          formKey: Rec.keys(RUNNER_POLICY_FORMS),
        },
        prop: ({ labelKey, formKey }) =>
          Effect.sync(() => {
            const { label, allowed } = RUNNER_POLICY_LABELS[labelKey];
            const form = RUNNER_POLICY_FORMS[formKey];
            const rules = rulesOf(
              makeWorkflow({ jobYaml: form.render(label), script: "echo ok" })
            );
            const expectedBad = form.alwaysBad || !allowed;
            assert.strictEqual(
              Arr.contains(rules, "allowed-runner"),
              expectedBad,
              `label=${labelKey} form=${formKey} rules=${Arr.join(rules, ",")}`
            );
          }),
      });
      assert.strictEqual(
        matrixVerdict._tag,
        "Passed",
        JSON.stringify(matrixVerdict)
      );

      const failClosedVerdict = yield* exhaustive({
        axes: { caseKey: Rec.keys(UNRESOLVABLE_RUNNERS) },
        prop: ({ caseKey }) =>
          Effect.sync(() => {
            const rules = rulesOf(
              makeWorkflow({
                jobYaml: UNRESOLVABLE_RUNNERS[caseKey],
                script: "echo ok",
              })
            );
            assert.isTrue(
              Arr.contains(rules, "allowed-runner"),
              `case=${caseKey} rules=${Arr.join(rules, ",")}`
            );
          }),
      });
      assert.strictEqual(
        failClosedVerdict._tag,
        "Passed",
        JSON.stringify(failClosedVerdict)
      );
    })
);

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

it.effect(
  "scopes the macos-15 exception strictly to aarch64-apple-darwin in tag-only kcheck-release.yml",
  () =>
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
    })
);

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

it.effect("rejects wildcard sha256sum inputs and permits explicit lists", () =>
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
  })
);

const GH_CASES = {
  safeKcheckPattern: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO" --json isDraft,assets 2>"$err_file")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  echo "exists"
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
  echo "::error::Failed to confirm HTTP 404" >&2
  exit 1
fi`,
    bad: false,
  },
  safeNeZeroBranch: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -ne 0 ]; then
  api_rc=0
  gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
  if [ "$api_rc" -eq 0 ] || ! grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)' "$api_out"; then
    exit 1
  fi
fi`,
    bad: false,
  },
  safeArithNeZero: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if (( view_rc != 0 )); then
  api_resp="$(gh api -i "repos/\${REPO}/releases/tags/\${TAG}" 2>&1)" || true
  if ! printf '%s\\n' "$api_resp" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
    exit 1
  fi
fi`,
    bad: false,
  },
  safePositive404WithElseExit: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -ne 0 ]; then
  api_resp="$(gh api -i "repos/\${REPO}/releases/tags/\${TAG}" 2>&1)" || true
  if printf '%s\\n' "$api_resp" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
    echo "confirmed missing"
  else
    exit 1
  fi
fi`,
    bad: false,
  },
  safeNonSpaceVersion404: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[^ ]+ 404([[:space:]]|$)'; then
  exit 1
fi`,
    bad: false,
  },
  safeExactStatusEq404: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_code="$(awk 'NR == 1 { print $2 }' "$api_out")"
if [ "$api_rc" -eq 0 ] || [ "$status_code" != "404" ]; then
  exit 1
fi`,
    bad: false,
  },
  safePureAssignWithErrexit: {
    script: `set -euo pipefail
release_meta="$(gh release view "$TAG" --repo "$REPO")"`,
    bad: false,
  },
  safeBareWithErrexit: {
    script: `set -euo pipefail
gh release view "$TAG" --repo "$REPO"`,
    bad: false,
  },
  status500With404Echo: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 500([[:space:]]|$)'; then
  echo "::error::Failed to confirm HTTP 404 status=\${status_line}" >&2
  exit 1
fi`,
    bad: true,
  },
  statusAlternation404Or500: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ (404|500)([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusCharClass400Or404: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 40[04]([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusCharClass4500Or404: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ [45]0[04]([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusWildcardDot: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 40.([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusOptionalDigit: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404?([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusTopLevelAlternation: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)|^HTTP/[0-9.]+ 500([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusMissingTrailingBoundary: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404'; then
  exit 1
fi`,
    bad: true,
  },
  statusMultiPatternGrep: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq -e '^HTTP/[0-9.]+ 404([[:space:]]|$)' -e '^HTTP/[0-9.]+ 500([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusWildcardVersion: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/.* 404([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusMissingStartAnchor: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq 'HTTP/[0-9.]+ 404([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  statusUnanchoredExact404: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '404'; then
  exit 1
fi`,
    bad: true,
  },
  statusBashRegexAlternation: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! [[ "$status_line" =~ ^HTTP/[0-9.]+[[:space:]]+(404|500)([[:space:]]|$) ]]; then
  exit 1
fi`,
    bad: true,
  },
  non404WarnNoExit: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  if [ "$bad" = "1" ]; then
    exit 1
  fi
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || ! printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
  echo warning
fi`,
    bad: true,
  },
  unnegated404Check: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
api_rc=0
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" 2>"$api_err" || api_rc=$?
status_line="$(head -n 1 "$api_out" | tr -d '\\r')"
if [ "$api_rc" -eq 0 ] || printf '%s\\n' "$status_line" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
  exit 1
fi`,
    bad: true,
  },
  positive404WithoutElse: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -ne 0 ]; then
  api_resp="$(gh api -i "repos/\${REPO}/releases/tags/\${TAG}" 2>&1)" || true
  if printf '%s\\n' "$api_resp" | grep -Eq '^HTTP/[0-9.]+ 404([[:space:]]|$)'; then
    echo "missing"
  fi
fi`,
    bad: true,
  },
  missingApiProbe: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
if ! grep -Eq 'HTTP/2 404' "$err_file"; then
  exit 1
fi`,
    bad: true,
  },
  missing404Check: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" || true
exit 1`,
    bad: true,
  },
  missingNonZeroExit: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
if [ "$view_rc" -eq 0 ]; then
  exit 0
fi
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" || true
grep -Eq '^HTTP/[0-9.]+ 404' "$api_out" || echo "warn"`,
    bad: true,
  },
  missingRcVarCheck: {
    script: `set -euo pipefail
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" || true
if ! grep -Eq '^HTTP/[0-9.]+ 404' "$api_out"; then
  exit 1
fi`,
    bad: true,
  },
  decoy404BeforeView: {
    script: `set -euo pipefail
gh api -i "repos/\${REPO}/releases/tags/\${TAG}" >"$api_out" || true
grep -Eq '^HTTP/[0-9.]+ 404' "$api_out" || exit 1
echo "$view_rc"
view_rc=0
release_meta="$(gh release view "$TAG" --repo "$REPO")" || view_rc=$?
echo "continuing"`,
    bad: true,
  },
  pipeCatOrTrue: {
    script: `gh release view v1 | cat || true`,
    bad: true,
  },
  pipefailCatOrTrue: {
    script: `set -euo pipefail
gh release view v1 | cat || true`,
    bad: true,
  },
  pipeNoPipefail: {
    script: `gh release view v1 | cat`,
    bad: true,
  },
  echoSubSuppression: {
    script: `set -euo pipefail
echo "$(gh release view v1)"`,
    bad: true,
  },
  localSubSuppression: {
    script: `set -euo pipefail
local meta="$(gh release view v1)"`,
    bad: true,
  },
  unquotedHeredocReleaseView: {
    script: `cat <<EOF
$(gh release view v1)
EOF`,
    bad: true,
  },
  orTrue: {
    script: `gh release view "$TAG" --repo "$REPO" || true`,
    bad: true,
  },
  orEcho: {
    script: `gh release view "$TAG" --repo "$REPO" || echo "missing"`,
    bad: true,
  },
  orCreate: {
    script: `gh release view "$TAG" --repo "$REPO" || gh release create "$TAG"`,
    bad: true,
  },
  subOrTrue: {
    script: `release_meta="$(gh release view "$TAG" --repo "$REPO")" || true`,
    bad: true,
  },
  innerSubOrTrue: {
    script: `release_meta="$(gh release view "$TAG" --repo "$REPO" || true)"`,
    bad: true,
  },
  ifCheck: {
    script: `if gh release view "$TAG" --repo "$REPO" >/dev/null 2>&1; then
  echo "exists"
else
  gh release create "$TAG"
fi`,
    bad: true,
  },
  ifNegated: {
    script: `if ! gh release view "$TAG" --repo "$REPO"; then
  gh release create "$TAG"
fi`,
    bad: true,
  },
  whileCheck: {
    script: `while gh release view "$TAG" --repo "$REPO"; do
  sleep 1
done`,
    bad: true,
  },
  andChain: {
    script: `gh release view "$TAG" --repo "$REPO" && echo "exists"`,
    bad: true,
  },
  bareWithPlusE: {
    script: `set +e
gh release view "$TAG" --repo "$REPO"
echo "continued"`,
    bad: true,
  },
  bareSubOrAssignOther: {
    script: `release_meta="$(gh release view "$TAG" --repo "$REPO")" || missing=1`,
    bad: true,
  },
  heredocDoc: {
    script: `cat <<'EOF'
gh release view v1.0.0 || true
EOF`,
    bad: false,
  },
} as const;

it.effect("enforces fail-closed gh release view error handling", () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: { caseKey: Rec.keys(GH_CASES) },
      prop: ({ caseKey }) =>
        Effect.sync(() => {
          const sample = GH_CASES[caseKey];
          const rules = rulesOf(
            makeWorkflow({
              jobYaml: "runs-on: ubuntu-latest",
              script: sample.script,
            })
          );
          assert.strictEqual(
            Arr.contains(rules, "fail-closed-gh-release-view"),
            sample.bad,
            `case=${caseKey} rules=${Arr.join(rules, ",")}`
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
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

it.effect(
  "wires into toolchain guard, passes real workflows including kcheck-release.yml, and fails closed on mutant and unreadable inputs",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() =>
        fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "wf-hygiene-"))
      ),
      (dir) =>
        Effect.gen(function* () {
          const manifest = yield* Schema.decodeEffect(Manifest)(
            decodeUtf8(
              fs.readFileSync(path.join(ROOT, "toolchain.manifest.json"))
            )
          );
          assert.deepInclude(manifest.guard.steps, {
            name: "workflow-hygiene",
            cmd: "bun",
            args: ["run", SCRIPT],
          });

          const cliRun = spawnSync("bun", ["run", SCRIPT], {
            cwd: ROOT,
            encoding: "utf8",
          });
          assert.strictEqual(cliRun.status, 0, cliRun.stdout + cliRun.stderr);

          const kcheck = decodeUtf8(
            fs.readFileSync(
              path.join(ROOT, ".github/workflows/kcheck-release.yml")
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
            fs.readFileSync(path.join(ROOT, ".github/workflows/ready.yml"))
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
          assert.strictEqual(
            fsVerdict._tag,
            "Passed",
            JSON.stringify(fsVerdict)
          );
        }),
      (dir) =>
        Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
    ),
  TIMEOUT
);
