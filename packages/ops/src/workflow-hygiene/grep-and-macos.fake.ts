import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { makeWorkflow, rulesOf } from "./support.fake.ts";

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

export const testPortableGrep = () =>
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
  });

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

export const testRetiredMacos = () =>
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
  });
