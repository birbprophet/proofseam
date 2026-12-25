import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import type { Tape } from "../tape-replay.fake.ts";

const SHA = "11d5960a326750d5838078e36cf38b85af677262";
const WORKFLOW = ".github/workflows/ci.yml";
const LEGACY_DIGEST =
  "sha256:ab742bcb9e96d55f0ab480d5b8134d105cc3d701689e9ff718b093179497b941";
const TOKENS = ["start", "build", "finish", "collect", "publish"] as const;
type Token = (typeof TOKENS)[number];
const LAYOUT_TOKENS = [...TOKENS, "noise"] as const;
type LayoutToken = (typeof LAYOUT_TOKENS)[number];

const STEP_YAML: Readonly<Record<LayoutToken, string>> = {
  start: "      - name: Start services\n        run: ./svc up",
  build: "      - run: |\n          set -e\n          make build-all",
  finish: "      - name: Finish services\n        run: ./svc down",
  collect: `      - uses: acme/collect@${SHA}`,
  publish: `      - name: Publish\n        uses: acme/publish@${SHA}`,
  noise: "      - run: echo unrelated",
};

const SELECTOR: Readonly<Record<Token, C.WorkflowStepSelector>> = {
  start: { stepName: "Start services" },
  build: { runIncludes: "make build-all" },
  finish: { stepName: "Finish services", runIncludes: "svc down" },
  collect: { usesPrefix: "acme/collect@" },
  publish: { stepName: "Publish", usesPrefix: "acme/publish@" },
};

const workflowOf = (layout: ReadonlyArray<LayoutToken>) =>
  Arr.join(
    [
      "name: ci",
      "on: push",
      "permissions: { contents: read }",
      "jobs:",
      "  gate:",
      "    runs-on: ubuntu-latest",
      layout.length === 0 ? "    steps: []" : "    steps:",
      ...Arr.map(layout, (token) => STEP_YAML[token]),
      "",
    ],
    "\n"
  );

const RULE = {
  id: "ci",
  path: WORKFLOW,
  maxPermissions: { contents: "read" as const },
  requireExplicitWorkflowPermissions: true,
  requireExplicitJobPermissions: false,
  requirePinnedActionShas: true,
};

const orderOf = (
  sequence: ReadonlyArray<Token>,
  job = "gate"
): C.WorkflowStepOrderRule => ({
  job,
  sequence: Arr.map(sequence, (token) => SELECTOR[token]),
});

const manifestOf = (
  orders: ReadonlyArray<C.WorkflowStepOrderRule>
): C.ContractLockManifest => {
  const made = C.makeContractLockManifest({
    workflows: [
      Arr.isReadonlyArrayNonEmpty(orders)
        ? { ...RULE, requiredStepOrder: orders }
        : RULE,
    ],
  });
  if (Result.isFailure(made)) throw new Error(made.failure.message);
  return made.success;
};

const codesOf = (verdict: C.ContractLockVerdict) =>
  Arr.dedupe(Arr.map(verdict.violations, (v) => v.code));

const evaluate = (
  orders: ReadonlyArray<C.WorkflowStepOrderRule>,
  layout: ReadonlyArray<LayoutToken>
) =>
  C.evaluateContractLock({
    manifest: manifestOf(orders),
    workflows: { [WORKFLOW]: workflowOf(layout) },
  });

const drawSequence = (t: Tape, min: number): ReadonlyArray<Token> => {
  const pool: Array<Token> = [...TOKENS];
  const size = t.int(min, TOKENS.length);
  const out: Array<Token> = [];
  while (out.length < size) {
    const [token] = pool.splice(t.int(0, pool.length - 1), 1);
    if (token !== undefined) out.push(token);
  }
  return out;
};

const LANES = Arr.range(1, 7);
const MUTATIONS = ["none", "swap", "duplicate", "remove", "scramble"] as const;
type Mutation = (typeof MUTATIONS)[number];

const drawLayout = (
  t: Tape,
  sequence: ReadonlyArray<Token>,
  mutation: Mutation
): ReadonlyArray<LayoutToken> => {
  const layout: Array<LayoutToken> = [...sequence];
  const at = t.int(0, layout.length - 2);
  const token = layout[at] ?? "noise";
  if (mutation === "swap") {
    layout.splice(at, 1);
    layout.splice(t.int(at + 1, layout.length), 0, token);
  }
  if (mutation === "duplicate")
    layout.splice(t.int(0, layout.length), 0, token);
  if (mutation === "remove") layout.splice(at, 1);
  if (mutation === "scramble")
    return Arr.map(
      Arr.take(LANES, t.int(0, 7)),
      () => LAYOUT_TOKENS[t.int(0, LAYOUT_TOKENS.length - 1)] ?? "noise"
    );
  for (let k = t.int(0, 3); k > 0; k -= 1)
    layout.splice(t.int(0, layout.length), 0, "noise");
  return layout;
};

const restrict = (
  layout: ReadonlyArray<LayoutToken>,
  sequence: ReadonlyArray<Token>
) => Arr.filter(layout, (token) => Arr.some(sequence, (s) => s === token));

const sameTokens = (
  a: ReadonlyArray<LayoutToken>,
  b: ReadonlyArray<LayoutToken>
) => a.length === b.length && Arr.every(a, (token, k) => token === b[k]);

it.effect(
  "step order accepts a job only when each selected step occurs once in the declared order",
  () =>
    Effect.gen(function* () {
      const seen = new Set<Mutation>();
      const codes = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x57e9_0245,
        runs: 600,
        gen: (t) => {
          const mutation = t.pick(MUTATIONS) ?? "none";
          const sequence = drawSequence(t, 2);
          return {
            mutation,
            sequence,
            layout: drawLayout(t, sequence, mutation),
          };
        },
        prop: ({ mutation, sequence, layout }) =>
          Effect.sync(() => {
            seen.add(mutation);
            const got = evaluate([orderOf(sequence)], layout);
            const picked = restrict(layout, sequence);
            const label = JSON.stringify({ sequence, layout, got });
            assert.strictEqual(
              got.accepted,
              sameTokens(picked, sequence),
              label
            );
            const counts = Arr.map(
              sequence,
              (token) => Arr.filter(picked, (x) => x === token).length
            );
            const found = codesOf(got);
            for (const code of found) codes.add(code);
            assert.strictEqual(
              Arr.contains(found, "missing-ordered-step"),
              Arr.contains(counts, 0),
              label
            );
            assert.strictEqual(
              Arr.contains(found, "duplicate-ordered-step"),
              Arr.some(counts, (n) => n > 1),
              label
            );
            if (Arr.every(counts, (n) => n === 1))
              assert.strictEqual(
                Arr.contains(found, "step-order-violation"),
                !sameTokens(picked, sequence),
                label
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...MUTATIONS]);
      assert.sameMembers(
        [...codes],
        [
          "missing-ordered-step",
          "duplicate-ordered-step",
          "step-order-violation",
        ]
      );
    }),
  30_000
);

const drawHead = (t: Tape, base: ReadonlyArray<Token>) => {
  const head: Array<Token> = [...base];
  const kind = t.pick(["keep", "extend", "drop", "swap", "fresh"] as const);
  if (kind === "fresh") return drawSequence(t, 2);
  if (kind === "extend")
    for (const token of TOKENS)
      if (!Arr.contains(head, token) && t.int(0, 1) === 1)
        head.splice(t.int(0, head.length), 0, token);
  if (kind === "drop" && head.length > 2)
    head.splice(t.int(0, head.length - 1), 1);
  if (kind === "swap") head.reverse();
  return head;
};

it.effect(
  "base manifests reject a dropped, shortened, reordered, or moved step order and keep accepted heads at least as strict",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x57e9_ba5e,
        runs: 500,
        gen: (t) => {
          const base = drawSequence(t, 2);
          const heads = Arr.makeBy(t.int(1, 2), () => ({
            job: t.int(0, 5) === 0 ? "other" : "gate",
            sequence: drawHead(t, base),
          }));
          return {
            base,
            heads: t.int(0, 7) === 0 ? [] : heads,
            layout: drawLayout(
              t,
              heads[0].sequence,
              t.pick(MUTATIONS) ?? "none"
            ),
          };
        },
        prop: ({ base, heads, layout }) =>
          Effect.sync(() => {
            const headOrders = Arr.map(heads, (h) =>
              orderOf(h.sequence, h.job)
            );
            const diff = C.diffContractLockManifests({
              base: manifestOf([orderOf(base)]),
              head: manifestOf(headOrders),
            });
            const preserved = Arr.some(
              heads,
              (h) =>
                h.job === "gate" && sameTokens(restrict(h.sequence, base), base)
            );
            const label = JSON.stringify({ base, heads, layout });
            assert.strictEqual(diff.accepted, preserved, label);
            seen.add(preserved ? "preserved" : "weakened");
            if (!preserved)
              assert.deepStrictEqual(codesOf(diff), ["workflow-lock-weakened"]);
            const gated = C.evaluateContractLock({
              manifest: manifestOf(headOrders),
              baseManifest: manifestOf([orderOf(base)]),
              workflows: { [WORKFLOW]: workflowOf(layout) },
            });
            if (gated.accepted) {
              seen.add("gated");
              assert.isTrue(evaluate([orderOf(base)], layout).accepted, label);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], ["preserved", "weakened", "gated"]);
    }),
  30_000
);

const HOSTILE = [
  "singleStep",
  "emptySequence",
  "repeatedSelector",
  "emptySelector",
  "emptyOrderList",
  "unknownKey",
  "aliasedStep",
  "missingJob",
  "narrowedSelector",
  "legacyDigest",
  "sequenceDigest",
  "ruleOrderDigest",
] as const;
type Hostile = (typeof HOSTILE)[number];

const decodes = (requiredStepOrder: unknown) => {
  const legacy = manifestOf([]);
  return C.decodeContractLockManifest({
    ...legacy,
    workflows: Arr.map(legacy.workflows, (w) => ({ ...w, requiredStepOrder })),
  });
};

const schemaRefuses = (requiredStepOrder: unknown, reason: string) => {
  const decoded = decodes(requiredStepOrder);
  assert.isTrue(Result.isFailure(decoded));
  if (Result.isFailure(decoded))
    assert.isTrue(
      Str.includes(reason)(decoded.failure.message),
      decoded.failure.message
    );
};

it.effect(
  "step order manifests refuse vacuous sequences and bind declared order without changing earlier digests",
  () =>
    Effect.gen(function* () {
      const seen = new Set<Hostile>();
      const verdict = yield* checkTape({
        seed: 0x57e9_d19e,
        runs: 240,
        gen: (t) => ({
          kind: t.pick(HOSTILE) ?? "singleStep",
          sequence: drawSequence(t, 2),
          at: t.int(0, 1),
        }),
        prop: ({ kind, sequence, at }) =>
          Effect.sync(() => {
            seen.add(kind);
            const order = orderOf(sequence);
            const first = order.sequence[at] ?? SELECTOR.start;
            switch (kind) {
              case "singleStep":
                schemaRefuses(
                  [{ ...order, sequence: [first] }],
                  "at least two steps"
                );
                break;
              case "emptySequence":
                schemaRefuses(
                  [{ ...order, sequence: [] }],
                  "at least two steps"
                );
                break;
              case "repeatedSelector":
                schemaRefuses(
                  [{ ...order, sequence: [...order.sequence, first] }],
                  "repeats a step selector"
                );
                break;
              case "emptySelector":
                schemaRefuses(
                  [{ ...order, sequence: [first, {}] }],
                  "requires stepName, runIncludes, or usesPrefix"
                );
                break;
              case "emptyOrderList":
                schemaRefuses([], "requiredStepOrder");
                break;
              case "unknownKey":
                schemaRefuses([{ ...order, optional: true }], "optional");
                break;
              case "aliasedStep": {
                const aliased = {
                  job: "gate",
                  sequence: [
                    { stepName: "Start services" },
                    { runIncludes: "./svc up" },
                  ],
                };
                assert.deepStrictEqual(
                  codesOf(evaluate([aliased], ["noise", "start"])),
                  ["step-order-violation"]
                );
                break;
              }
              case "missingJob":
                assert.deepStrictEqual(
                  codesOf(evaluate([{ ...order, job: "absent" }], sequence)),
                  ["missing-ordered-step"]
                );
                break;
              case "narrowedSelector": {
                const narrowed = {
                  ...order,
                  sequence: Arr.map(order.sequence, (s, k) =>
                    k === at ? { ...s, runIncludes: "narrowed" } : s
                  ),
                };
                assert.deepStrictEqual(
                  codesOf(
                    C.diffContractLockManifests({
                      base: manifestOf([order]),
                      head: manifestOf([narrowed]),
                    })
                  ),
                  ["workflow-lock-weakened"]
                );
                break;
              }
              case "legacyDigest":
                assert.strictEqual(
                  C.computeContractLockDigest({
                    schemaVersion: C.CONTRACT_LOCK_SCHEMA_VERSION,
                    workflows: [
                      {
                        id: "legacy",
                        path: WORKFLOW,
                        maxPermissions: { contents: "read" },
                        requireExplicitWorkflowPermissions: true,
                        requireExplicitJobPermissions: true,
                        requiredConcurrencyGroupPatterns: ["github.workflow"],
                        requireCancelInProgress: true,
                        requirePinnedActionShas: true,
                        requiredJobs: ["gate"],
                        requiredGateSteps: [{ job: "gate", stepName: "Gate" }],
                      },
                    ],
                    invariants: [],
                  }),
                  LEGACY_DIGEST
                );
                break;
              case "sequenceDigest":
                assert.notStrictEqual(
                  manifestOf([order]).manifestDigest,
                  manifestOf([orderOf(Arr.reverse(sequence))]).manifestDigest
                );
                break;
              case "ruleOrderDigest": {
                const other = orderOf(sequence, "later");
                assert.strictEqual(
                  manifestOf([order, other]).manifestDigest,
                  manifestOf([other, order]).manifestDigest
                );
                break;
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...HOSTILE]);
    }),
  30_000
);
