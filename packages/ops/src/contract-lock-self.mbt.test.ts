import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { enforceLock, parseLockArgs, writeLock } from "./workflow-lock.ts";
import {
  LOCK_PATH,
  LOCK_SOURCES,
  observeLock,
  relock,
} from "./workflow-observer.ts";

const TIMEOUT = 60_000;
const ROOT = path.resolve(import.meta.dirname, "../../..");
const read = (file: string) => fs.readFileSync(path.join(ROOT, file), "utf8");
const settled = <A, E>(result: Result.Result<A, E>): A =>
  Result.isFailure(result)
    ? assert.fail(`unexpected failure: ${JSON.stringify(result.failure)}`)
    : result.success;
type Raw = Readonly<Record<keyof typeof LOCK_SOURCES, string>>;
const REAL: Raw = {
  workflow: read(LOCK_SOURCES.workflow),
  checks: read(LOCK_SOURCES.checks),
  scripts: read(LOCK_SOURCES.scripts),
  tasks: read(LOCK_SOURCES.tasks),
};
const MANIFEST = settled(C.decodeContractLockManifestJson(read(LOCK_PATH)));
const INVARIANTS = [
  "check:guard/contract-lock",
  "check:guard/semguard",
  "check:guard/standard",
  "check:guard/web-build",
  "check:guard/web-check",
  "check:guard/web-test",
  "check:lint/check",
  "check:lint/knip",
  "check:lint/no-comments",
  "job:ready",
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
  "step:ready/Confirm all required checks passed",
  "step:select/Select affected shards",
  "step:shards/Check Lean",
  "step:shards/Check core MBT",
  "step:shards/Check formal models",
  "step:shards/Dogfood",
  "step:static/Check Rust",
  "step:static/Finish lint, guard, and packages checks",
  "step:static/Start lint, guard, and packages checks",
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
const EDITS = {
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
    breaks: ["job:static"],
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
    breaks: ["job:static", "ready-unique-steps"],
  },
  clearedDirectory: {
    find: "      - name: Finish lint, guard, and packages checks\n",
    replace:
      '      - name: Clear\n        run: echo "STATIC_DIR=" >> "$GITHUB_ENV"\n      - name: Finish lint, guard, and packages checks\n',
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
    breaks: ["job:static"],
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
    breaks: ["unpinned-action-sha", "job:shards"],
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
    find: "needs: [select, static, shards]",
    replace: "needs: [select, static]",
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
    breaks: ["ready-failure-propagation", "job:static"],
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
    find: "fail-fast: true",
    replace: "fail-fast: false",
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
    find: "        run: vp run dogfood\n",
    replace: "        run: vp run dogfood || true\n",
    breaks: ["step:shards/Dogfood", "neutralized-gate-command"],
  },
  ignoredDogfood: {
    find: "        run: vp run dogfood\n",
    replace: "        run: vp run dogfood\n        shell: bash {0} || true\n",
    breaks: ["step:shards/Dogfood", "unpinned-shell"],
  },
  droppedDogfood: {
    find: "        run: vp run dogfood\n",
    replace: "        run: vp run nothing\n",
    breaks: ["missing-required-gate", "step:shards/Dogfood"],
  },
  skippedDogfood: {
    find: "if: matrix.shard.dogfood == true\n        run",
    replace: "if: matrix.shard.dogfood == 'never'\n        run",
    breaks: ["step:shards/Dogfood"],
  },
  droppedGuard: {
    find: "            vp exec toolchain guard\n",
    replace: "",
    breaks: [
      "missing-required-gate",
      "step:static/Start lint, guard, and packages checks",
    ],
  },
  earlyExit: {
    find: "            vp exec toolchain lint\n",
    replace:
      '            touch "$dir/ok"\n            exit 0\n            vp exec toolchain lint\n',
    breaks: [
      "step:static/Start lint, guard, and packages checks",
      "neutralized-gate-command",
    ],
  },
  skippedPackages: {
    find: "RUN_PACKAGES: ${{ needs.select.outputs.packages == 'true' }}",
    replace: 'RUN_PACKAGES: "false"',
    breaks: ["step:static/Start lint, guard, and packages checks"],
  },
  weakRust: {
    find: "          vp run rust:test\n",
    replace: "          vp run rust:test || true\n",
    breaks: ["step:static/Check Rust", "neutralized-gate-command"],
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
    breaks: ["step:static/Check Rust", "job:static", "ready-unique-steps"],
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
type Name = keyof typeof EDITS;
const NAMES = Rec.keys(EDITS);
const SHAPES = new Set([
  "droppedCheck",
  "droppedScript",
  "droppedTask",
  "renamedJob",
  "repeatedCheck",
  "repeatedStep",
]);
const mutationOf = (name: Name): Mutation => EDITS[name];

const mutate = (raw: Raw, name: Name): Raw | undefined => {
  const { file = "workflow", find, replace } = mutationOf(name);
  const [before, ...after] = Str.split(find)(raw[file]);
  return after.length > 0
    ? { ...raw, [file]: `${before}${replace}${Arr.join(after, find)}` }
    : undefined;
};
const lock = (
  raw: Raw,
  manifest = MANIFEST,
  baseManifest?: C.ContractLockManifest
) =>
  C.evaluateContractLock({
    manifest,
    ...(baseManifest === undefined ? {} : { baseManifest }),
    workflows: { [LOCK_SOURCES.workflow]: raw.workflow },
    observedInvariants: settled(observeLock({ raw, manifest })),
  });
const brokenBy = (verdict: C.ContractLockVerdict) =>
  Arr.dedupe(
    Arr.map(verdict.violations, (v) =>
      Str.startsWith("locked-invariant-")(v.code) ? v.target : v.code
    )
  );
const isRule = (id: string) => Str.startsWith("ready-")(id);

it.effect(
  "reads lock arguments exactly or refuses them",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x232_0008,
        runs: 300,
        gen: (t) =>
          Arr.makeBy(
            t.int(0, 5),
            () =>
              t.pick(["--write", "--replace", "--force", "job:a", "job:b"]) ??
              "job:a"
          ),
        prop: (args) =>
          Effect.sync(() => {
            const parsed = parseLockArgs(args);
            const text = Arr.join(args, " ");
            const valid =
              /^(?:--write(?: job:[ab])*(?: --replace(?: job:[ab])+)?)?$/u.test(
                text
              );
            assert.strictEqual(Result.isSuccess(parsed), valid, text);
            if (Result.isFailure(parsed)) return;
            const cut = args.indexOf("--replace");
            const ids = (part: ReadonlyArray<string>) =>
              Arr.filter(part, Str.startsWith("job:"));
            assert.deepStrictEqual(
              parsed.success,
              text === ""
                ? undefined
                : {
                    add: ids(cut < 0 ? args : Arr.take(args, cut)),
                    replace: ids(cut < 0 ? [] : Arr.drop(args, cut)),
                  },
              text
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "locks new checks, scripts, and tasks, and refuses ids it cannot find",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          id: Rec.keys(ADDITIONS),
          present: [true, false],
        },
        prop: ({ id, present }) =>
          Effect.sync(() => {
            const raw = present ? mutate(REAL, ADDITIONS[id]) : REAL;
            assert.isDefined(raw);
            const next = relock({
              raw,
              manifest: MANIFEST,
              add: [id],
              replace: [],
            });
            assert.strictEqual(Result.isSuccess(next), present, id);
            if (Result.isFailure(next)) return;
            assert.isTrue(lock(raw, next.success, MANIFEST).accepted, id);
            assert.isFalse(lock(REAL, next.success).accepted, id);
            const dropped = lock(raw, MANIFEST, next.success);
            assert.include(brokenBy(dropped), "invariant-lock-deleted", id);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const id of [
        "unknown",
        "job:",
        "job:absent",
        "job:static/extra",
        "script:dogfood/extra",
        "step:static",
        "check:absent/check",
        "script:toString",
        "task:toString",
      ])
        assert.isTrue(
          Result.isFailure(
            relock({ raw: REAL, manifest: MANIFEST, add: [id], replace: [] })
          ),
          id
        );
      for (const raw of [
        { ...REAL, workflow: "" },
        { ...REAL, workflow: "[]" },
        { ...REAL, checks: "{" },
        { ...REAL, checks: "[]" },
        { ...REAL, scripts: '{"scripts":{},"scripts":{}}' },
        { ...REAL, scripts: "1" },
        ...Arr.map(
          [
            "const = 1;",
            "",
            "export default {};",
            "export default wrap({ run: { tasks: {} } });",
            "export default defineConfig({});",
            "export default defineConfig({ run: {} });",
            "export default defineConfig({ run: { tasks: load() } });",
            "export default defineConfig({ run: { tasks: { a: load() } } });",
            "export default defineConfig({ run: { tasks: { a: { command: b } } } });",
            "export default defineConfig({ run: { tasks: { ...all } } });",
            "export default defineConfig({ run: { tasks: { [a]: {} } } });",
            "export default defineConfig({ run: { tasks: { a() {} } } });",
            "export default defineConfig({ run: { tasks: { a: {}, a: {} } } });",
            "export default defineConfig({ run: { tasks: {} }, run: {} });",
            "export default defineConfig({ run: { tasks: {} }, ...rest });",
          ],
          (tasks) => ({ ...REAL, tasks })
        ),
      ])
        assert.isTrue(
          Result.isFailure(observeLock({ raw, manifest: MANIFEST }))
        );
    }),
  TIMEOUT
);

const ADDITIONS = {
  "check:guard/extra": "addedCheck",
  "script:extra": "addedScript",
  "task:extra": "addedTask",
} as const satisfies Record<string, Name>;
it.effect(
  "locks the checked-in CI contract and names every way of weakening it",
  () =>
    Effect.gen(function* () {
      const real = lock(REAL);
      assert.deepStrictEqual([...real.violations], []);
      assert.deepStrictEqual([...real.checkedInvariants], INVARIANTS);
      assert.isTrue(lock(REAL, MANIFEST, MANIFEST).accepted);
      const verdict = yield* exhaustive({
        axes: { name: NAMES },
        prop: ({ name }) =>
          Effect.sync(() => {
            const raw = mutate(REAL, name);
            assert.isDefined(raw, name);
            const { breaks } = mutationOf(name);
            const got = brokenBy(lock(raw));
            for (const id of breaks) assert.include(got, id, name);
            const harmless = breaks.length === 0;
            assert.strictEqual(lock(raw).accepted, harmless, name);
            if (name !== "renamedJob")
              assert.sameMembers([...got], [...breaks], name);
            const changed = Arr.filter(breaks, (id) =>
              Arr.contains(INVARIANTS, id)
            );
            const kept = relock({
              raw,
              manifest: MANIFEST,
              add: [],
              replace: [],
            });
            assert.strictEqual(
              Result.isSuccess(kept),
              changed.length === 0,
              name
            );
            if (Result.isSuccess(kept))
              assert.deepStrictEqual(kept.success, MANIFEST, name);
            const relocked = relock({
              raw,
              manifest: MANIFEST,
              add: [],
              replace: changed,
            });
            assert.strictEqual(
              Result.isSuccess(relocked),
              !SHAPES.has(name) && !Arr.some(breaks, isRule),
              name
            );
            for (const id of changed)
              assert.isTrue(
                Result.isFailure(
                  relock({
                    raw,
                    manifest: MANIFEST,
                    add: [id],
                    replace: Arr.filter(INVARIANTS, (other) => other !== id),
                  })
                ),
                `${name} ${id}`
              );
            if (Result.isFailure(relocked)) return;
            const replaced = lock(raw, relocked.success, MANIFEST);
            assert.strictEqual(replaced.accepted, harmless, name);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const JOB = `  extra:
    name: extra
    runs-on: ubuntu-latest
    permissions:
      contents: read
    steps:
      - uses: actions/checkout@${Str.repeat(40)("a")}
        with:
          ref: \${{ github.event.pull_request.head.sha || github.sha }}
      - run: vp run extra
`;
const READS = {
  none: "",
  unused:
    "          EXTRA_RESULT: ${{ needs.extra.result }}\n        run: echo done\n",
  other:
    '          EXTRA_RESULT: ${{ needs.static.result }}\n        run: test "$EXTRA_RESULT" = success\n',
  full: '          EXTRA_RESULT: ${{ needs.extra.result }}\n        run: test "$EXTRA_RESULT" = success\n',
} as const;
it.effect(
  "locks a new job only when the ready job needs it and reads its result, and never against the old lock",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          needed: [true, false],
          reads: ["none", "unused", "other", "full"] as const,
        },
        prop: ({ needed, reads }) =>
          Effect.sync(() => {
            const edit = (find: string, replace: string) => (yaml: string) => {
              const parts = Str.split(find)(yaml);
              assert.strictEqual(parts.length, 2, find);
              return Arr.join(parts, replace);
            };
            const step =
              reads === "none"
                ? ""
                : `      - name: Confirm extra\n        env:\n${READS[reads]}`;
            const confirm =
              "      - name: Confirm all required checks passed\n";
            const needs = "needs: [select, static, shards]";
            const workflow = edit(
              confirm,
              `${step}${confirm}`
            )(
              edit(
                needs,
                needed ? "needs: [select, static, shards, extra]" : needs
              )(edit("  ready:\n", `${JOB}  ready:\n`)(REAL.workflow))
            );
            const raw = { ...REAL, workflow };
            const label = JSON.stringify({ needed, reads });
            const request = { raw, manifest: MANIFEST, add: ["job:extra"] };
            assert.isTrue(
              Result.isFailure(relock({ ...request, replace: [] })),
              label
            );
            const next = relock({ ...request, replace: ["job:ready"] });
            assert.strictEqual(
              Result.isSuccess(next),
              needed && reads === "full",
              label
            );
            assert.isFalse(lock(raw, MANIFEST, MANIFEST).accepted, label);
            if (Result.isFailure(next)) return;
            assert.isTrue(lock(raw, next.success).accepted, label);
            assert.isFalse(lock(raw, next.success, MANIFEST).accepted, label);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const STEP_START = "\n      - ";
const jobSteps = (id: string) => {
  const [before, rest] = Str.split(`\n  ${id}:\n`)(REAL.workflow);
  assert.isDefined(rest);
  const end = /\n {2}[a-z]+:\n/u.exec(rest)?.index ?? rest.length;
  const [head, ...steps] = Str.split(STEP_START)(
    Str.trimEnd(Str.slice(0, end)(rest))
  );
  const tail = Str.slice(end)(rest);
  return {
    steps,
    render: (next: ReadonlyArray<string>) =>
      `${before}\n  ${id}:\n${Arr.join([head, ...next], STEP_START)}${tail === "" ? "\n" : tail}`,
  };
};
const PAIRS = [
  ["static", "Start installing", "Finish installing"],
  ["static", "Finish installing", "Start lint"],
  ["static", "Start lint", "Finish lint"],
  ["shards", "Start installing", "Finish installing"],
  ["shards", "Finish installing", "Prebuild Assay"],
  ["shards", "Prebuild Assay", "Dogfood"],
  ["shards", "Prebuild Assay", "Check formal models"],
  ["shards", "Prebuild Assay", "Check core MBT"],
  ["shards", "Prebuild Lean workspace", "Check Lean"],
] as const;

it.effect(
  "refuses to rewrite any field of an existing entry unless it is replaced",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          id: [
            "check:guard/semguard",
            "job:static",
            "ready-step-order",
            "script:dogfood",
            "step:shards/Dogfood",
            "task:rust:test",
          ],
          field: Rec.keys(METADATA),
          replace: ["none", "other", "own"] as const,
        },
        prop: ({ id, field, replace }) =>
          Effect.sync(() => {
            const manifest = remake({
              invariants: Arr.map(MANIFEST.invariants, (i) =>
                i.id === id ? { ...i, [field]: METADATA[field] } : i
              ),
            });
            const label = JSON.stringify({ id, field, replace });
            assert.notDeepEqual(manifest, MANIFEST, label);
            const next = relock({
              raw: REAL,
              manifest,
              add: [id],
              replace: {
                none: [],
                other: Arr.filter(INVARIANTS, (other) => other !== id),
                own: [id],
              }[replace],
            });
            if (replace === "own") {
              assert.deepStrictEqual(settled(next), MANIFEST, label);
              return;
            }
            assert.isTrue(Result.isFailure(next), label);
            if (Result.isFailure(next))
              assert.include(
                next.failure,
                `already locks another version of ${id}.`,
                label
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const remake = (
  edit: Partial<Parameters<typeof C.makeContractLockManifest>[0]>
) =>
  settled(
    C.makeContractLockManifest({
      workflows: MANIFEST.workflows,
      invariants: MANIFEST.invariants,
      ...edit,
    })
  );
const METADATA = {
  oracleDigest: C.sha256Digest("other"),
  sourcePath: "other.yml",
  minAssertions: 2,
  description: "Other.",
  category: "security",
} as const satisfies Partial<C.LockedInvariantEntry>;
it.effect(
  "refuses every moved step, and never locks one that runs before what it depends on",
  () =>
    Effect.gen(function* () {
      const moves = Arr.flatMap(
        ["select", "static", "shards"] as const,
        (job) => {
          const count = jobSteps(job).steps.length;
          return Arr.flatMap(
            Arr.makeBy(count, (from) => from),
            (from) => Arr.makeBy(count, (to) => ({ job, from, to }))
          );
        }
      );
      let unlockable = 0;
      const verdict = yield* exhaustive({
        axes: { move: moves },
        prop: ({ move: { job, from, to } }) =>
          Effect.sync(() => {
            const { steps, render } = jobSteps(job);
            const moved = steps[from];
            assert.isDefined(moved);
            const rest = Arr.filter(steps, (_, i) => i !== from);
            const next = [...Arr.take(rest, to), moved, ...Arr.drop(rest, to)];
            const raw = { ...REAL, workflow: render(next) };
            const label = JSON.stringify({ job, from, to });
            const same = Arr.join(next, "") === Arr.join(steps, "");
            assert.strictEqual(same, from === to, label);
            assert.strictEqual(raw.workflow === REAL.workflow, same, label);
            const at = (name: string) =>
              Arr.map(next, Str.startsWith(`name: ${name}`)).indexOf(true);
            const ordered = Arr.every(
              PAIRS,
              ([id, before, after]) => id !== job || at(before) < at(after)
            );
            const checkoutFirst = Str.startsWith("uses: actions/checkout@")(
              next[0] ?? ""
            );
            const broken = brokenBy(lock(raw));
            assert.sameMembers(
              [...broken],
              [
                ...(same ? [] : [`job:${job}`]),
                ...(ordered ? [] : ["ready-step-order"]),
                ...(checkoutFirst ? [] : ["ready-tests-head"]),
              ],
              label
            );
            const request = { raw, manifest: MANIFEST, add: [] };
            assert.strictEqual(
              Result.isSuccess(relock({ ...request, replace: [] })),
              same,
              label
            );
            const relocked = relock({ ...request, replace: [`job:${job}`] });
            assert.strictEqual(
              Result.isSuccess(relocked),
              ordered && checkoutFirst,
              label
            );
            if (Result.isFailure(relocked)) {
              unlockable += 1;
              return;
            }
            assert.strictEqual(
              lock(raw, relocked.success, MANIFEST).accepted,
              same,
              label
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAbove(unlockable, 0);
      const repeated = yield* exhaustive({
        axes: {
          pair: PAIRS,
          copy: ["early", "late", "missing", "ordered"] as const,
        },
        prop: ({ pair: [job, before, after], copy }) =>
          Effect.sync(() => {
            const { steps, render } = jobSteps(job);
            const pick = (name: string) =>
              Arr.filter(steps, Str.startsWith(`name: ${name}`));
            const next = {
              early: [
                ...Arr.take(steps, 1),
                ...pick(after),
                ...Arr.drop(steps, 1),
              ],
              late: [...steps, ...pick(before)],
              ordered: Arr.flatMap(steps, (step) =>
                Str.startsWith(`name: ${before}`)(step) ? [step, step] : [step]
              ),
              missing: Arr.filter(
                steps,
                (step) => !Str.startsWith(`name: ${before}`)(step)
              ),
            }[copy];
            const raw = { ...REAL, workflow: render(next) };
            const label = JSON.stringify({ job, before, after, copy });
            const got = brokenBy(lock(raw));
            assert.strictEqual(
              Arr.contains(got, "ready-step-order"),
              copy !== "ordered",
              label
            );
            assert.strictEqual(
              Arr.contains(got, "ready-unique-steps"),
              copy !== "missing",
              label
            );
            for (const replace of [[], INVARIANTS])
              assert.isTrue(
                Result.isFailure(
                  relock({ raw, manifest: MANIFEST, add: [], replace })
                ),
                label
              );
          }),
      });
      assert.strictEqual(repeated._tag, "Passed", JSON.stringify(repeated));
      const { steps, render } = jobSteps("static");
      const unnamed = (command: string) => ({
        ...REAL,
        workflow: render([...steps, `run: ${command}`]),
      });
      const relocked = settled(
        relock({
          raw: unnamed("test -f ok"),
          manifest: MANIFEST,
          add: [],
          replace: ["job:static"],
        })
      );
      assert.isTrue(lock(unnamed("test -f ok"), relocked).accepted);
      assert.deepStrictEqual(
        [...brokenBy(lock(unnamed("echo done"), relocked))],
        ["job:static"]
      );
      const isFinish = Str.startsWith("name: Finish lint");
      const isStart = Str.startsWith("name: Start lint");
      const skipped = {
        ...REAL,
        workflow: render(
          Arr.flatMap(steps, (step) => {
            if (isFinish(step)) return [];
            return isStart(step)
              ? [...Arr.filter(steps, isFinish), step]
              : [step];
          })
        ),
      };
      assert.sameMembers(
        [...brokenBy(lock(skipped))],
        ["job:static", "ready-step-order"]
      );
    }),
  TIMEOUT
);

const eachWorkflow = (edit: Partial<C.WorkflowContractRule>) =>
  remake({
    workflows: Arr.map(MANIFEST.workflows, (w) => ({ ...w, ...edit })),
  });
const LOOSER = {
  none: MANIFEST,
  invariant: remake({ invariants: Arr.drop(MANIFEST.invariants, 1) }),
  invariants: remake({ invariants: [] }),
  permission: eachWorkflow({ maxPermissions: { contents: "write" } }),
  tag: undefined,
} as const;

it.effect(
  "enforces the files on disk against their own lock and the merge-base lock",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          manifest: Rec.keys(LOOSER),
          base: ["absent", "same", "corrupt"] as const,
          edit: ["timeout", "swallowed", "weakScript"] as const,
          rewrite: ["none", "default", "replace"] as const,
        },
        prop: ({ manifest, base, edit, rewrite }) =>
          Effect.acquireUseRelease(
            Effect.sync(() =>
              fs.realpathSync(
                fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-lock-"))
              )
            ),
            (root) =>
              Effect.gen(function* () {
                const raw = mutate(REAL, edit);
                assert.isDefined(raw);
                const put = (file: string, text: string) => {
                  const target = path.join(root, file);
                  fs.mkdirSync(path.dirname(target), { recursive: true });
                  fs.writeFileSync(target, text);
                };
                const chosen = LOOSER[manifest];
                put(
                  LOCK_PATH,
                  JSON.stringify(chosen ?? { ...MANIFEST, invariants: [] })
                );
                for (const kind of [
                  "workflow",
                  "checks",
                  "scripts",
                  "tasks",
                ] as const)
                  put(LOCK_SOURCES[kind], raw[kind]);
                if (rewrite !== "none")
                  yield* Effect.result(
                    writeLock({
                      root,
                      add: [],
                      replace:
                        rewrite === "replace" ? [...EDITS[edit].breaks] : [],
                    })
                  );
                const result = yield* Effect.result(
                  enforceLock({
                    root,
                    base: {
                      absent: undefined,
                      same: JSON.stringify(MANIFEST),
                      corrupt: "{}",
                    }[base],
                  })
                );
                const matches =
                  manifest !== "invariants" &&
                  edit !== "swallowed" &&
                  (edit === "timeout" || rewrite === "replace");
                const kept = manifest === "none" && edit === "timeout";
                const accepted =
                  chosen !== undefined &&
                  matches &&
                  { absent: true, same: kept, corrupt: false }[base];
                assert.strictEqual(
                  Result.isSuccess(result),
                  accepted,
                  JSON.stringify({ manifest, base, edit, rewrite })
                );
              }),
            (root) =>
              Effect.sync(() =>
                fs.rmSync(root, { recursive: true, force: true })
              )
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.effect(
  "admits a changed lock only between the two approved digests",
  () =>
    Effect.gen(function* () {
      const other = settled(
        C.makeContractLockManifest({
          workflows: MANIFEST.workflows,
          invariants: Arr.map(MANIFEST.invariants, (entry, index) =>
            index === 0
              ? { ...entry, oracleDigest: C.sha256Digest("another command") }
              : entry
          ),
        })
      );
      const bases = {
        approved: JSON.stringify(other),
        forged: JSON.stringify({ ...other, invariants: [] }),
        absent: undefined,
      };
      const verdict = yield* exhaustive({
        axes: {
          base: Rec.keys(bases),
          from: ["approved", "other"] as const,
          to: ["approved", "other"] as const,
          edit: ["timeout", "swallowed"] as const,
        },
        prop: ({ base, from, to, edit }) =>
          Effect.acquireUseRelease(
            Effect.sync(() =>
              fs.realpathSync(
                fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-relock-"))
              )
            ),
            (root) =>
              Effect.gen(function* () {
                const raw = mutate(REAL, edit);
                assert.isDefined(raw);
                const files = {
                  [LOCK_PATH]: JSON.stringify(MANIFEST),
                  [LOCK_SOURCES.workflow]: raw.workflow,
                  [LOCK_SOURCES.checks]: raw.checks,
                  [LOCK_SOURCES.scripts]: raw.scripts,
                  [LOCK_SOURCES.tasks]: raw.tasks,
                };
                for (const [file, text] of Rec.toEntries(files)) {
                  const target = path.join(root, file);
                  fs.mkdirSync(path.dirname(target), { recursive: true });
                  fs.writeFileSync(target, text);
                }
                const digests = {
                  approved: [other.manifestDigest, MANIFEST.manifestDigest],
                  other: [MANIFEST.manifestDigest, other.manifestDigest],
                } as const;
                const result = yield* Effect.result(
                  enforceLock({
                    root,
                    base: bases[base],
                    approved: { base: digests[from][0], head: digests[to][1] },
                  })
                );
                const relocked =
                  base === "approved" &&
                  from === "approved" &&
                  to === "approved";
                const accepted =
                  edit === "timeout" && (base === "absent" || relocked);
                const label = JSON.stringify({ base, from, to, edit });
                assert.strictEqual(Result.isSuccess(result), accepted, label);
                if (Result.isSuccess(result))
                  assert.strictEqual(result.success.relocked, relocked, label);
              }),
            (root) =>
              Effect.sync(() =>
                fs.rmSync(root, { recursive: true, force: true })
              )
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.effect(
  "refuses every combination that contains a weakening, even when it is locked again",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x232_0006,
        runs: 100,
        gen: (t) => Arr.makeBy(t.int(0, 4), () => t.pick(NAMES) ?? "timeout"),
        prop: (picked) =>
          Effect.sync(() => {
            let raw = REAL;
            const applied: Array<Name> = [];
            for (const name of Arr.dedupe(picked)) {
              const next = mutate(raw, name);
              if (next === undefined) continue;
              raw = next;
              applied.push(name);
            }
            const harmless = Arr.every(
              applied,
              (name) => mutationOf(name).breaks.length === 0
            );
            const label = Arr.join(applied, ", ");
            assert.strictEqual(lock(raw).accepted, harmless, label);
            for (const replace of [[], INVARIANTS]) {
              const relocked = relock({
                raw,
                manifest: MANIFEST,
                add: [],
                replace,
              });
              if (Result.isSuccess(relocked))
                assert.strictEqual(
                  lock(raw, relocked.success, MANIFEST).accepted,
                  harmless,
                  label
                );
              else assert.isFalse(harmless, label);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
