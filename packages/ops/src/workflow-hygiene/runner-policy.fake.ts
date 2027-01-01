import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { makeWorkflow, rulesOf } from "./support.fake.ts";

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

export const testRunnerPolicy = () =>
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
  });
