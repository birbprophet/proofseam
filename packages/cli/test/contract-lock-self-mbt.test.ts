import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  LOCK_PATH,
  observeWorkflow,
  PROPAGATION_ID,
  relock,
  WORKFLOW_PATH,
} from "../scripts/workflow-observer.ts";

const TIMEOUT = 60_000;
const ROOT = path.resolve(import.meta.dirname, "../../..");
const read = (file: string) => fs.readFileSync(path.join(ROOT, file), "utf8");
const settled = <A, E>(result: Result.Result<A, E>): A =>
  Result.isFailure(result)
    ? assert.fail(`unexpected failure: ${JSON.stringify(result.failure)}`)
    : result.success;
const YAML = read(WORKFLOW_PATH);
const MANIFEST = settled(C.decodeContractLockManifestJson(read(LOCK_PATH)));

const PROPAGATION = "locked-invariant-failed";
const ORACLE = "locked-invariant-oracle-mismatch";
interface Mutation {
  readonly find: string;
  readonly replace: string;
  readonly codes: ReadonlyArray<C.ContractLockViolationCode>;
}
const MUTATIONS = {
  comment: {
    find: "name: ready\n",
    replace: "name: ready\n\n",
    codes: [],
  },
  timeout: {
    find: "    timeout-minutes: 5\n",
    replace: "    timeout-minutes: 6\n",
    codes: [],
  },
  toolVersion: {
    find: "CARGO_DENY_VERSION: 0.20.2",
    replace: "CARGO_DENY_VERSION: 0.20.3",
    codes: [],
  },
  shellHook: {
    find: "env:\n  CARGO_DENY_VERSION",
    replace: "env:\n  BASH_ENV: hook.sh\n  CARGO_DENY_VERSION",
    codes: [ORACLE],
  },
  otherRef: {
    find: "ref: ${{ github.event.pull_request.head.sha || github.sha }}",
    replace: "ref: main",
    codes: [ORACLE],
  },
  skippedPackages: {
    find: "RUN_PACKAGES: ${{ needs.select.outputs.packages == 'true' }}",
    replace: 'RUN_PACKAGES: "false"',
    codes: [ORACLE],
  },
  noShards: {
    find: "has_shards: ${{ steps.select.outputs.has_shards }}",
    replace: 'has_shards: "false"',
    codes: [ORACLE],
  },
  movedPin: {
    find: "uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262",
    replace: `uses: actions/checkout@${Str.repeat(40)("a")}`,
    codes: [],
  },
  unpinned: {
    find: "uses: voidzero-dev/setup-vp@cab1ab9eaff52d4857875f4f2c016e36af8f2c76",
    replace: "uses: voidzero-dev/setup-vp@v1",
    codes: ["unpinned-action-sha"],
  },
  localAction: {
    find: "uses: actions/cache/restore@55cc8345863c7cc4c66a329aec7e433d2d1c52a9",
    replace: "uses: ./restore",
    codes: ["unpinned-action-sha", ORACLE],
  },
  workflowWrite: {
    find: "permissions:\n  contents: read\n",
    replace: "permissions:\n  contents: write\n",
    codes: ["permission-escalation", ORACLE],
  },
  jobWrite: {
    find: "    permissions:\n      contents: read\n    timeout-minutes: 15\n",
    replace:
      "    permissions:\n      contents: read\n      id-token: write\n    timeout-minutes: 15\n",
    codes: ["permission-escalation", ORACLE],
  },
  jobImplicit: {
    find: "    permissions:\n      contents: read\n    timeout-minutes: 15\n",
    replace: "    timeout-minutes: 15\n",
    codes: ["missing-job-permissions", ORACLE],
  },
  cancel: {
    find: "cancel-in-progress: ${{ github.event_name == 'pull_request' }}",
    replace: "cancel-in-progress: true",
    codes: ["cancel-in-progress-mismatch", ORACLE],
  },
  group: {
    find: "group: ${{ github.workflow }}-",
    replace: "group: shared-",
    codes: ["concurrency-group-mismatch", ORACLE],
  },
  renamedJob: {
    find: "  static:\n    name: static\n",
    replace: "  statics:\n    name: static\n",
    codes: [
      "missing-required-job",
      "missing-required-gate",
      PROPAGATION,
      ORACLE,
    ],
  },
  droppedNeed: {
    find: "needs: [select, static, shards]",
    replace: "needs: [select, static]",
    codes: [PROPAGATION, ORACLE],
  },
  conditionalReady: {
    find: "    if: always()\n    runs-on",
    replace: "    if: success()\n    runs-on",
    codes: [PROPAGATION, ORACLE],
  },
  ignoredStep: {
    find: "        run: vp run dogfood\n",
    replace: "        run: vp run dogfood\n        continue-on-error: true\n",
    codes: [PROPAGATION, ORACLE],
  },
  ignoredJob: {
    find: "    name: static\n",
    replace: "    name: static\n    continue-on-error: true\n",
    codes: [PROPAGATION, ORACLE],
  },
  swallowed: {
    find: "        run: vp run dogfood\n",
    replace: "        run: vp run dogfood || true\n",
    codes: [ORACLE],
  },
  droppedDogfood: {
    find: "        run: vp run dogfood\n",
    replace: "        run: vp run nothing\n",
    codes: ["missing-required-gate", ORACLE],
  },
  droppedGuard: {
    find: "            vp exec toolchain guard\n",
    replace: "",
    codes: ["missing-required-gate", ORACLE],
  },
  skippedDogfood: {
    find: "if: matrix.shard.dogfood == true\n        run",
    replace: "if: matrix.shard.dogfood == 'never'\n        run",
    codes: [ORACLE],
  },
  weakReady: {
    find: '[ "$STATIC_RESULT" != "success" ]; then',
    replace: '[ "$STATIC_RESULT" = "failure" ]; then',
    codes: [ORACLE],
  },
  resultSource: {
    find: "STATIC_RESULT: ${{ needs.static.result }}",
    replace: "STATIC_RESULT: success",
    codes: [ORACLE],
  },
  droppedTrigger: {
    find: "  pull_request: {}\n",
    replace: "",
    codes: [ORACLE],
  },
  lateFailure: {
    find: "fail-fast: true",
    replace: "fail-fast: false",
    codes: [ORACLE],
  },
} as const satisfies Record<string, Mutation>;
type MutationName = keyof typeof MUTATIONS;
const NAMES = [
  "comment",
  "timeout",
  "toolVersion",
  "shellHook",
  "otherRef",
  "skippedPackages",
  "noShards",
  "movedPin",
  "unpinned",
  "localAction",
  "workflowWrite",
  "jobWrite",
  "jobImplicit",
  "cancel",
  "group",
  "renamedJob",
  "droppedNeed",
  "conditionalReady",
  "ignoredStep",
  "ignoredJob",
  "swallowed",
  "droppedDogfood",
  "droppedGuard",
  "skippedDogfood",
  "weakReady",
  "resultSource",
  "droppedTrigger",
  "lateFailure",
] as const satisfies ReadonlyArray<MutationName>;

const mutate = (yaml: string, name: MutationName) => {
  const { find, replace } = MUTATIONS[name];
  const [before, ...after] = Str.split(find)(yaml);
  return after.length > 0
    ? Arr.join([before, Arr.join(after, find)], replace)
    : undefined;
};
const lock = (yaml: string, manifest = MANIFEST) =>
  C.evaluateContractLock({
    manifest,
    workflows: { [WORKFLOW_PATH]: yaml },
    observedInvariants: [settled(observeWorkflow(yaml))],
  });
const codesOf = (verdict: C.ContractLockVerdict) =>
  Arr.dedupe(Arr.map(verdict.violations, (v) => v.code));

it.effect(
  "locks the checked-in workflow and names every way of weakening it",
  () =>
    Effect.gen(function* () {
      const real = lock(YAML);
      assert.deepStrictEqual([...real.violations], []);
      assert.deepStrictEqual([...real.checkedInvariants], [PROPAGATION_ID]);
      assert.deepStrictEqual([...real.checkedWorkflows], ["ready"]);
      const verdict = yield* exhaustive({
        axes: { name: NAMES },
        prop: ({ name }) =>
          Effect.sync(() => {
            const yaml = mutate(YAML, name);
            assert.isDefined(yaml, name);
            const codes: ReadonlyArray<string> = MUTATIONS[name].codes;
            const locked = lock(yaml);
            assert.sameMembers([...codesOf(locked)], [...codes], name);
            const observed = settled(observeWorkflow(yaml));
            assert.strictEqual(
              observed.passed,
              !Arr.contains(codes, PROPAGATION),
              name
            );
            const relocked = relock({ manifest: MANIFEST, observed });
            assert.strictEqual(
              Result.isSuccess(relocked),
              observed.passed,
              name
            );
            if (Result.isFailure(relocked)) return;
            assert.sameMembers(
              [...codesOf(lock(yaml, relocked.success))],
              Arr.filter([...codes], (code) => code !== ORACLE),
              name
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "refuses every combination that contains a weakening",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x232_0006,
        runs: 120,
        gen: (t) => Arr.makeBy(t.int(0, 4), () => t.pick(NAMES) ?? "comment"),
        prop: (picked) =>
          Effect.sync(() => {
            let yaml = YAML;
            const applied: Array<MutationName> = [];
            for (const name of Arr.dedupe(picked)) {
              const next = mutate(yaml, name);
              if (next === undefined) continue;
              yaml = next;
              applied.push(name);
            }
            assert.strictEqual(
              lock(yaml).accepted,
              Arr.every(applied, (name) => MUTATIONS[name].codes.length === 0),
              Arr.join(applied, ", ")
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "refuses unreadable workflows and manifests that do not lock propagation",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          yaml: ["", "[]", "jobs: {}", "jobs:\n  ready:\n    if: always()\n"],
        },
        prop: ({ yaml }) =>
          Effect.sync(() => {
            const observed = observeWorkflow(yaml);
            assert.isFalse(
              Result.isSuccess(observed) && observed.success.passed,
              yaml
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const observed = settled(observeWorkflow(YAML));
      const unlocked = settled(
        C.makeContractLockManifest({ workflows: MANIFEST.workflows })
      );
      assert.isTrue(Result.isFailure(relock({ manifest: unlocked, observed })));
      assert.deepStrictEqual(
        settled(relock({ manifest: MANIFEST, observed })),
        MANIFEST
      );
      const steps = read("toolchain.manifest.json");
      assert.include(steps, '"args": ["run", "contract:lock"]');
      assert.include(steps, '"args": ["run", "dogfood"]');
    }),
  TIMEOUT
);
