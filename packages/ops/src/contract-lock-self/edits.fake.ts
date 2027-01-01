import * as Rec from "effect/Record";
import * as Str from "effect/String";

import type { LOCK_SOURCES } from "../workflow-observer.ts";

export type Raw = Readonly<Record<keyof typeof LOCK_SOURCES, string>>;

export const INVARIANTS = [
  "check:guard/contract-lock",
  "check:guard/semguard",
  "check:guard/standard",
  "check:guard/web-build",
  "check:guard/web-check",
  "check:guard/web-test",
  "check:lint/check",
  "check:lint/knip",
  "check:lint/no-comments",
  "job:packages",
  "job:ready",
  "job:rust",
  "job:rust-check",
  "job:rust-cli",
  "job:select",
  "job:shards",
  "job:static",
  "ready-failure-propagation",
  "ready-step-order",
  "ready-tests-head",
  "ready-unique-steps",
  "script:contract:lock",
  "script:dogfood",
  "script:select:shards",
  "script:semguard:check",
  "script:web:build",
  "script:web:check",
  "script:web:test",
  "step:packages/Check packages",
  "step:ready/Confirm all required checks passed",
  "step:rust-check/Check Rust lint",
  "step:rust-cli/Check Rust CLI",
  "step:rust/Check Rust",
  "step:select/Select affected shards",
  "step:shards/Check Lean",
  "step:shards/Check core MBT",
  "step:shards/Check formal models",
  "step:shards/Dogfood",
  "step:static/Lint and guard",
  "task:kcheck:self-check",
  "task:lean:check",
  "task:rust:check",
  "task:rust:test",
];

interface Mutation {
  readonly file?: keyof Raw;
  readonly find: string;
  readonly replace: string;
  readonly breaks: ReadonlyArray<string>;
}

export const EDITS = {
  timeout: {
    find: "    timeout-minutes: 5\n",
    replace: "    timeout-minutes: 6\n",
    breaks: [],
  },
  toolVersion: {
    find: "CARGO_DENY_VERSION: 0.20.2",
    replace: "CARGO_DENY_VERSION: 0.20.3",
    breaks: [],
  },
  movedPin: {
    find: "uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262",
    replace: `uses: actions/checkout@${Str.repeat(40)("a")}`,
    breaks: [],
  },
  cachePath: {
    find: "            ~/.cargo/git/db\n",
    replace: "            ~/.cargo/git/db\n            ~/.cargo/extra\n",
    breaks: [],
  },
  addedStep: {
    find: "      - name: Check Rust\n",
    replace:
      "      - name: Extra\n        run: vp run extra\n      - name: Check Rust\n",
    breaks: ["job:rust"],
  },
  addedCheck: {
    file: "checks",
    find: '      { "name": "semguard"',
    replace:
      '      { "name": "extra", "cmd": "vp", "args": ["run", "extra"] },\n      { "name": "semguard"',
    breaks: [],
  },
  repeatedSetup: {
    find: "      - name: Cache Cargo and mold\n",
    replace:
      "      - name: Cache Cargo and mold\n        run: echo done\n      - name: Cache Cargo and mold\n",
    breaks: ["job:rust", "ready-unique-steps"],
  },
  clearedDirectory: {
    find: "      - name: Lint and guard\n",
    replace:
      '      - name: Clear\n        run: echo "EXTRA=" >> "$GITHUB_ENV"\n      - name: Lint and guard\n',
    breaks: ["job:static"],
  },
  unnamedStep: {
    find: "      - name: Dogfood\n",
    replace: "      - run: echo done\n      - name: Dogfood\n",
    breaks: ["job:shards"],
  },
  otherAction: {
    find: "uses: actions/cache@",
    replace: "uses: other/cache@",
    breaks: ["job:rust-check"],
  },
  addedTask: {
    file: "tasks",
    find: '      "rust:test": {',
    replace: '      extra: { command: "vp run extra" },\n      "rust:test": {',
    breaks: [],
  },
  weakTask: {
    file: "tasks",
    find: 'command: "cargo test --manifest-path rust/Cargo.toml"',
    replace: 'command: "true"',
    breaks: ["task:rust:test"],
  },
  cachedTask: {
    file: "tasks",
    find: 'lean-check.ts",\n        cache: false',
    replace: 'lean-check.ts",\n        cache: true',
    breaks: ["task:lean:check"],
  },
  droppedTask: {
    file: "tasks",
    find: '"rust:check":',
    replace: '"rust:nothing":',
    breaks: ["task:rust:check"],
  },
  addedScript: {
    file: "scripts",
    find: '    "dogfood":',
    replace: '    "extra": "true",\n    "dogfood":',
    breaks: [],
  },
  unpinned: {
    find: "uses: voidzero-dev/setup-vp@cab1ab9eaff52d4857875f4f2c016e36af8f2c76",
    replace: "uses: voidzero-dev/setup-vp@v1",
    breaks: ["unpinned-action-sha"],
  },
  localAction: {
    find: "uses: actions/cache/restore@55cc8345863c7cc4c66a329aec7e433d2d1c52a9",
    replace: "uses: ./restore",
    breaks: ["unpinned-action-sha", "job:rust"],
  },
  workflowWrite: {
    find: "permissions:\n  contents: read\n",
    replace: "permissions:\n  contents: write\n",
    breaks: ["permission-escalation"],
  },
  jobWrite: {
    find: "    permissions:\n      contents: read\n    timeout-minutes: 15\n",
    replace:
      "    permissions:\n      contents: read\n      id-token: write\n    timeout-minutes: 15\n",
    breaks: ["permission-escalation"],
  },
  jobImplicit: {
    find: "    permissions:\n      contents: read\n    timeout-minutes: 15\n",
    replace: "    timeout-minutes: 15\n",
    breaks: ["missing-job-permissions"],
  },
  cancel: {
    find: "cancel-in-progress: ${{ github.event_name == 'pull_request' }}",
    replace: "cancel-in-progress: true",
    breaks: ["cancel-in-progress-mismatch"],
  },
  group: {
    find: "group: ${{ github.workflow }}-",
    replace: "group: shared-",
    breaks: ["concurrency-group-mismatch"],
  },
  renamedJob: {
    find: "  static:\n    name: static\n",
    replace: "  statics:\n    name: static\n",
    breaks: ["missing-required-job", "job:static", "ready-failure-propagation"],
  },
  droppedNeed: {
    find: "needs: [select, static, packages, rust-check, rust, rust-cli, shards]",
    replace: "needs: [select, static, packages, rust-check, rust, rust-cli]",
    breaks: ["ready-failure-propagation"],
  },
  conditionalReady: {
    find: "    if: always()\n    runs-on",
    replace: "    if: success()\n    runs-on",
    breaks: ["ready-failure-propagation", "job:ready"],
  },
  ignoredStep: {
    find: "      - name: Check Rust\n",
    replace:
      "      - name: Extra\n        run: vp run extra\n        continue-on-error: true\n      - name: Check Rust\n",
    breaks: ["ready-failure-propagation", "job:rust"],
  },
  ignoredJob: {
    find: "    name: static\n",
    replace: "    name: static\n    continue-on-error: true\n",
    breaks: [
      "ready-failure-propagation",
      "job:static",
      "unpinned-continue-on-error",
    ],
  },
  lateFailure: {
    find: "      fail-fast: true\n      matrix:\n        shard: ${{ fromJSON",
    replace:
      "      fail-fast: false\n      matrix:\n        shard: ${{ fromJSON",
    breaks: ["job:shards"],
  },
  skippedJob: {
    find: "if: needs.select.outputs.has_shards == 'true'",
    replace: "if: needs.select.outputs.has_shards == 'never'",
    breaks: ["job:shards"],
  },
  noShards: {
    find: "has_shards: ${{ steps.select.outputs.has_shards }}",
    replace: 'has_shards: "false"',
    breaks: ["job:select"],
  },
  droppedTrigger: {
    find: "  pull_request: {}\n",
    replace: "",
    breaks: ["ready-tests-head"],
  },
  filteredTrigger: {
    find: "  pull_request: {}\n",
    replace: "  pull_request:\n    paths: [docs]\n",
    breaks: ["ready-tests-head"],
  },
  droppedSchedule: {
    find: '  schedule:\n    - cron: "0 5 * * *"\n',
    replace: "",
    breaks: ["ready-tests-head"],
  },
  droppedPush: {
    find: "    branches: [main]\n",
    replace: "    branches: [other]\n",
    breaks: ["ready-tests-head"],
  },
  filteredPush: {
    find: "    branches: [main]\n",
    replace: "    branches: [main]\n    paths: [docs]\n",
    breaks: ["ready-tests-head"],
  },
  shellHook: {
    find: "env:\n  CARGO_DENY_VERSION",
    replace: "env:\n  BASH_ENV: hook.sh\n  CARGO_DENY_VERSION",
    breaks: ["ready-tests-head"],
  },
  defaultShell: {
    find: "\njobs:\n",
    replace: "\ndefaults: { run: { shell: sh } }\njobs:\n",
    breaks: ["ready-tests-head"],
  },
  otherRef: {
    find: "ref: ${{ github.event.pull_request.head.sha || github.sha }}",
    replace: "ref: main",
    breaks: ["ready-tests-head"],
  },
  otherRepository: {
    find: "          fetch-depth: 0\n",
    replace: "          fetch-depth: 0\n          repository: other/copy\n",
    breaks: ["ready-tests-head"],
  },
  otherPath: {
    find: "          fetch-depth: 0\n",
    replace: "          fetch-depth: 0\n          path: other\n",
    breaks: ["ready-tests-head"],
  },
  skippedCheckout: {
    find: "        with:\n          ref: ${{",
    replace: "        if: false\n        with:\n          ref: ${{",
    breaks: ["ready-tests-head"],
  },
  lateCheckout: {
    find: "    steps:\n      - uses: actions/checkout",
    replace:
      "    steps:\n      - name: Early\n        run: true\n      - uses: actions/checkout",
    breaks: ["ready-tests-head", "job:select"],
  },
  swallowed: {
    find: '          vp run dogfood "${args[@]}"\n',
    replace: '          vp run dogfood "${args[@]}" || true\n',
    breaks: ["step:shards/Dogfood", "neutralized-gate-command"],
  },
  ignoredDogfood: {
    find: '          vp run dogfood "${args[@]}"\n',
    replace:
      '          vp run dogfood "${args[@]}"\n        shell: bash {0} || true\n',
    breaks: ["step:shards/Dogfood", "unpinned-shell"],
  },
  droppedDogfood: {
    find: '          vp run dogfood "${args[@]}"\n',
    replace: '          vp run nothing "${args[@]}"\n',
    breaks: ["missing-required-gate", "step:shards/Dogfood"],
  },
  skippedDogfood: {
    find: "if: matrix.shard.dogfood == true\n        env:",
    replace: "if: matrix.shard.dogfood == 'never'\n        env:",
    breaks: ["step:shards/Dogfood"],
  },
  droppedGuard: {
    find: "          vp exec toolchain guard\n",
    replace: "",
    breaks: ["missing-required-gate", "step:static/Lint and guard"],
  },
  earlyExit: {
    find: "          vp exec toolchain lint\n",
    replace: "          exit 0\n          vp exec toolchain lint\n",
    breaks: ["step:static/Lint and guard", "neutralized-gate-command"],
  },
  skippedPackages: {
    find: "if: needs.select.outputs.packages == 'true'",
    replace: "if: needs.select.outputs.packages == 'never'",
    breaks: ["job:packages"],
  },
  weakRust: {
    find: '          [[ "$RUST_PART" =~ ^[12]$ ]]\n',
    replace: '          exit 0\n          [[ "$RUST_PART" =~ ^[12]$ ]]\n',
    breaks: ["step:rust/Check Rust", "neutralized-gate-command"],
  },
  weakRustNoRun: {
    find: "          cargo test --manifest-path rust/Cargo.toml -p proofseam-kcheck-core --lib --no-run\n",
    replace:
      "          cargo test --manifest-path rust/Cargo.toml -p proofseam-kcheck-core --lib --no-run || true\n",
    breaks: ["step:rust/Check Rust", "neutralized-gate-command"],
  },
  weakRustList: {
    find: '          cargo test --manifest-path rust/Cargo.toml -p proofseam-kcheck-core --lib -- --list --format=terse > "$list_file"\n',
    replace:
      '          cargo test --manifest-path rust/Cargo.toml -p proofseam-kcheck-core --lib -- --list --format=terse > "$list_file" || true\n',
    breaks: ["step:rust/Check Rust", "neutralized-gate-command"],
  },
  weakRustExact: {
    find: '          cargo test --manifest-path rust/Cargo.toml -p proofseam-kcheck-core --lib -- --exact "${mine[@]}" | tee "$out"\n',
    replace:
      '          cargo test --manifest-path rust/Cargo.toml -p proofseam-kcheck-core --lib -- --exact "${mine[@]}" | tee "$out" || true\n',
    breaks: ["step:rust/Check Rust", "neutralized-gate-command"],
  },
  weakRustDoc: {
    find: "            cargo test --manifest-path rust/Cargo.toml -p proofseam-kcheck-core --doc\n",
    replace:
      "            cargo test --manifest-path rust/Cargo.toml -p proofseam-kcheck-core --doc || true\n",
    breaks: ["step:rust/Check Rust", "neutralized-gate-command"],
  },
  weakFormal: {
    find: '              exit "$status"\n',
    replace: "              exit 0\n",
    breaks: ["step:shards/Check formal models"],
  },
  weakReady: {
    find: '[ "$STATIC_RESULT" != "success" ]; then',
    replace: '[ "$STATIC_RESULT" = "failure" ]; then',
    breaks: ["step:ready/Confirm all required checks passed"],
  },
  resultSource: {
    find: "STATIC_RESULT: ${{ needs.static.result }}",
    replace: "STATIC_RESULT: success",
    breaks: [
      "ready-failure-propagation",
      "step:ready/Confirm all required checks passed",
    ],
  },
  repeatedStep: {
    find: "      - name: Check Rust\n",
    replace:
      "      - name: Check Rust\n        run: true\n      - name: Check Rust\n",
    breaks: ["step:rust/Check Rust", "job:rust", "ready-unique-steps"],
  },
  droppedCheck: {
    file: "checks",
    find: '"name": "contract-lock"',
    replace: '"name": "nothing"',
    breaks: ["check:guard/contract-lock"],
  },
  repeatedCheck: {
    file: "checks",
    find: '"args": ["run", "semguard:check"] },',
    replace:
      '"args": ["run", "semguard:check"] },\n      { "name": "semguard", "cmd": "true", "args": [] },',
    breaks: ["check:guard/semguard"],
  },
  weakCheck: {
    file: "checks",
    find: '"args": ["run", "semguard:check"]',
    replace: '"args": ["--version"]',
    breaks: ["check:guard/semguard"],
  },
  weakScript: {
    file: "scripts",
    find: 'bun run packages/ops/src/dogfood-self.ts"',
    replace: 'true"',
    breaks: ["script:dogfood"],
  },
  droppedScript: {
    file: "scripts",
    find: '"contract:lock":',
    replace: '"contract:unlock":',
    breaks: ["script:contract:lock"],
  },
} as const satisfies Record<string, Mutation>;

export type Name = keyof typeof EDITS;
export const NAMES = Rec.keys(EDITS);
export const mutationOf = (name: Name): Mutation => EDITS[name];
