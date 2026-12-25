import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as S from "effect/Schema";

const TIMEOUT = 30_000;
const PIN = C.sha256Digest("dep");
const OTHER = C.sha256Digest("other");
const BUDGETS = [2_200, 2_201] as const;
const DEP_KEYS = [
  "none",
  "loose",
  "pinned",
  "meta",
  "repinned",
  "two",
] as const;
const DEPS: Readonly<
  Record<(typeof DEP_KEYS)[number], C.VerificationPolicy["leanDeps"]>
> = {
  none: [],
  loose: [{ root: "Dep", sha256: null, meta: false }],
  pinned: [{ root: "Dep", sha256: PIN, meta: false }],
  meta: [{ root: "Dep", sha256: PIN, meta: true }],
  repinned: [{ root: "Dep", sha256: OTHER, meta: false }],
  two: [
    { root: "Zed", sha256: OTHER, meta: false },
    { root: "Dep", sha256: PIN, meta: false },
  ],
};
const SANDBOXES = ["strict", "auto", "off"] as const;
const AXIOM_COUNTS = [0, 1, 2] as const;
const axiomsAt = (count: number) => Arr.take(["A.gift", "B.gift"], count);
const VACUITY = ["refute-vacuous", "require-witness"] as const;

interface Point {
  readonly maxTcbLoc: (typeof BUDGETS)[number];
  readonly deps: (typeof DEP_KEYS)[number];
  readonly sandboxMode: (typeof SANDBOXES)[number];
  readonly axioms: ReadonlyArray<string>;
  readonly vacuityMode: (typeof VACUITY)[number];
}
const policyOf = (p: Point) =>
  C.makeVerificationPolicy({
    maxTcbLoc: p.maxTcbLoc,
    leanDeps: DEPS[p.deps],
    sandboxMode: p.sandboxMode,
    allowAxioms: p.axioms,
    vacuityMode: p.vacuityMode,
  });
const receiptOf = (
  policy: C.VerificationPolicy | undefined,
  moduleName = "Main",
  deBruijnBudgetLoc = policy?.maxTcbLoc ?? 2_200
): C.VerificationReceipt => ({
  moduleName,
  specHash: C.sha256Digest("spec"),
  backend: "lean4",
  toolchain: "tc",
  tcbLoc: 1,
  deBruijnBudgetLoc,
  theoremCount: 1,
  claims: [
    {
      name: `${moduleName}.ok`,
      status: "proven",
      evidence:
        "lean4 kernel: axiom-free proof; premises=0; mem=systemd; sandbox=bwrap",
      premises: [],
    },
  ],
  mode: "strict",
  ...(policy === undefined ? {} : { policy }),
});
const isReceipt = S.is(C.VerificationReceipt);
const cacheKeyOf = (policyDigest: C.Sha256Digest | undefined) =>
  C.computeMerkleCacheKey({
    nodes: [
      {
        id: C.DepNodeId.make("Main"),
        kind: "module",
        contentHash: PIN,
        deps: [],
      },
    ],
    targetId: C.DepNodeId.make("Main"),
    pin: { toolchain: "tc", backend: "lean4", kernelVersion: "k" },
    ...(policyDigest === undefined ? {} : { policyDigest }),
  });

it.effect(
  "gives every policy its own digest and carries it into receipt digests and cache keys",
  () =>
    Effect.gen(function* () {
      const digests = new Set<string>();
      const receipts = new Set<string>([C.receiptDigest(receiptOf(undefined))]);
      const plain = yield* Effect.fromResult(cacheKeyOf(undefined));
      const keys = new Set<string>([plain.cacheKey]);
      const verdict = yield* exhaustive({
        axes: {
          maxTcbLoc: BUDGETS,
          deps: DEP_KEYS,
          sandboxMode: SANDBOXES,
          axioms: AXIOM_COUNTS,
          vacuityMode: VACUITY,
        },
        prop: ({ axioms, ...rest }) =>
          Effect.gen(function* () {
            const point: Point = { ...rest, axioms: axiomsAt(axioms) };
            const label = JSON.stringify(point);
            const policy = policyOf(point);
            digests.add(policy.policyDigest);
            const shuffled = C.makeVerificationPolicy({
              ...policy,
              leanDeps: Arr.reverse(policy.leanDeps),
              allowAxioms: [
                ...Arr.reverse(policy.allowAxioms),
                ...policy.allowAxioms,
              ],
            });
            assert.deepStrictEqual(shuffled, policy, label);
            const receipt = receiptOf(policy);
            assert.isTrue(isReceipt(receipt), label);
            receipts.add(C.receiptDigest(receipt));
            const key = yield* Effect.fromResult(
              cacheKeyOf(policy.policyDigest)
            );
            keys.add(key.cacheKey);
            assert.isTrue(S.is(C.MerkleCacheKey)(key), label);
            const { policyDigest: _, ...stripped } = key;
            assert.isFalse(S.is(C.MerkleCacheKey)(stripped), label);
            const forged = { ...policy, policyDigest: OTHER };
            const lax = {
              ...policy,
              sandboxMode:
                policy.sandboxMode === "off"
                  ? ("strict" as const)
                  : ("off" as const),
            };
            for (const bad of [forged, lax])
              assert.isFalse(isReceipt(receiptOf(bad)), label);
            assert.isFalse(
              isReceipt(receiptOf(policy, "Main", policy.maxTcbLoc + 1)),
              label
            );
            const reordered = {
              leanDeps: Arr.reverse(policy.leanDeps),
              allowAxioms: Arr.reverse(policy.allowAxioms),
            };
            const resealed = (patch: Partial<typeof reordered>) => {
              const p = { ...policy, ...patch };
              return {
                ...p,
                policyDigest: C.digestOf("verification-policy/1", [
                  p.maxTcbLoc,
                  Arr.map(p.leanDeps, (d) => [d.root, d.sha256, d.meta]),
                  p.sandboxMode,
                  [...p.allowAxioms],
                  p.vacuityMode,
                ]),
              };
            };
            const { leanDeps, allowAxioms } = reordered;
            const accepts = S.is(C.VerificationPolicy);
            assert.isTrue(accepts(resealed({})), label);
            assert.strictEqual(
              accepts(resealed({ leanDeps })),
              leanDeps.length < 2,
              label
            );
            assert.strictEqual(
              accepts(resealed({ allowAxioms })),
              allowAxioms.length < 2,
              label
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const count =
        BUDGETS.length *
        DEP_KEYS.length *
        SANDBOXES.length *
        AXIOM_COUNTS.length *
        VACUITY.length;
      assert.strictEqual(digests.size, count);
      assert.strictEqual(receipts.size, count + 1);
      assert.strictEqual(keys.size, count + 1);
    }),
  TIMEOUT
);

const hasBit = (bits: number, bit: number) => Math.floor(bits / bit) % 2 === 1;
const weaker = (base: Point, head: Point): boolean =>
  SANDBOXES.indexOf(head.sandboxMode) > SANDBOXES.indexOf(base.sandboxMode) ||
  VACUITY.indexOf(head.vacuityMode) < VACUITY.indexOf(base.vacuityMode) ||
  Arr.some(head.axioms, (a) => !Arr.some(base.axioms, (b) => a === b)) ||
  Arr.some(
    DEPS[head.deps],
    (d) =>
      !Arr.some(DEPS[base.deps], (b) => JSON.stringify(b) === JSON.stringify(d))
  );
const codes = (input: C.VerificationReceipt, head: C.VerificationReceipt) =>
  Arr.dedupe(
    Arr.map(
      V.compareStatementImmutability({ baseReceipt: input, headReceipt: head })
        .violations,
      (v) => v.code
    )
  );

it.effect(
  "refuses a head whose policy is weaker than the base and reports a raised budget on its own",
  () =>
    Effect.gen(function* () {
      const seen = { weaker: 0, kept: 0, raised: 0 };
      const verdict = yield* exhaustive({
        axes: {
          deps: DEP_KEYS,
          sandbox: SANDBOXES,
          axioms: AXIOM_COUNTS,
          vacuity: VACUITY,
          headBudget: BUDGETS,
          headDeps: DEP_KEYS,
          headSandbox: SANDBOXES,
        },
        prop: (i) =>
          Effect.sync(() => {
            const base: Point = {
              maxTcbLoc: BUDGETS[0],
              deps: i.deps,
              sandboxMode: i.sandbox,
              axioms: axiomsAt(i.axioms),
              vacuityMode: i.vacuity,
            };
            const next = VACUITY[i.headDeps === "none" ? 1 : 0];
            const head: Point = {
              maxTcbLoc: i.headBudget,
              deps: i.headDeps,
              sandboxMode: i.headSandbox,
              axioms: axiomsAt(i.headBudget === BUDGETS[1] ? 2 : 0),
              vacuityMode: next,
            };
            const raised = head.maxTcbLoc > base.maxTcbLoc;
            const weakened = weaker(base, head);
            seen[weakened ? "weaker" : "kept"] += 1;
            if (raised) seen.raised += 1;
            const expected = [
              ...(raised ? ["budget-raised"] : []),
              ...(weakened ? ["policy-weakened"] : []),
            ];
            const [was, now] = [policyOf(base), policyOf(head)];
            const label = JSON.stringify([base, head]);
            assert.sameMembers(
              codes(receiptOf(was), receiptOf(now)),
              expected,
              label
            );
            const added = V.compareStatementImmutability({
              baseReceipt: [receiptOf(was)],
              headReceipt: [receiptOf(was), receiptOf(now, "Added")],
            });
            assert.sameMembers(
              Arr.map(added.violations, (v) => v.code),
              expected,
              label
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const n of [seen.weaker, seen.kept, seen.raised])
        assert.isAbove(n, 0);

      const recorded = receiptOf(policyOf(AT_DEFAULT));
      const silent = receiptOf(undefined);
      assert.deepStrictEqual(codes(silent, silent), ["policy-weakened"]);
      assert.deepStrictEqual(codes(recorded, recorded), []);
      assert.deepStrictEqual(codes(recorded, silent), ["policy-weakened"]);
      assert.deepStrictEqual(codes(silent, recorded), ["policy-weakened"]);
    }),
  TIMEOUT
);

const LOOSE = {
  maxTcbLoc: 1,
  deps: 2,
  sandboxMode: 4,
  axioms: 8,
  vacuityMode: 16,
} as const;
const loosened = (bits: number) => {
  const has = (bit: number) => hasBit(bits, bit);
  return policyOf({
    maxTcbLoc: BUDGETS[has(LOOSE.maxTcbLoc) ? 1 : 0],
    deps: has(LOOSE.deps) ? "pinned" : "none",
    sandboxMode: has(LOOSE.sandboxMode) ? "auto" : "strict",
    axioms: axiomsAt(has(LOOSE.axioms) ? 1 : 0),
    vacuityMode: has(LOOSE.vacuityMode) ? "refute-vacuous" : "require-witness",
  });
};
const COMBINED = Arr.range(0, 31);
const ADDED = ["union", "first", "shared"] as const;

it.effect(
  "admits an added module only when one base module alone permits its whole policy",
  () =>
    Effect.gen(function* () {
      const seen = { admitted: 0, refused: 0 };
      const verdict = yield* exhaustive({
        axes: { first: COMBINED, second: COMBINED, added: ADDED },
        prop: ({ first, second, added }) =>
          Effect.sync(() => {
            const loose = Arr.filter(
              [1, 2, 4, 8, 16],
              (bit) =>
                ({
                  union: hasBit(first, bit) || hasBit(second, bit),
                  first: hasBit(first, bit),
                  shared: hasBit(first, bit) && hasBit(second, bit),
                })[added]
            );
            const covered = Arr.some([first, second], (base) =>
              Arr.every(loose, (bit) => hasBit(base, bit))
            );
            seen[covered ? "admitted" : "refused"] += 1;
            const bases = [
              receiptOf(loosened(first), "First"),
              receiptOf(loosened(second), "Second"),
            ];
            const { violations } = V.compareStatementImmutability({
              baseReceipt: bases,
              headReceipt: [
                ...bases,
                receiptOf(loosened(Num.sumAll(loose)), "Added"),
              ],
            });
            assert.deepStrictEqual(
              Arr.map(violations, (v) => [v.code, v.moduleName]),
              covered ? [] : [["policy-weakened", "Added"]],
              JSON.stringify({ first, second, added })
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAbove(seen.admitted, 0);
      assert.isAbove(seen.refused, 0);
    }),
  TIMEOUT
);

const AT_DEFAULT: Point = {
  maxTcbLoc: 2_200,
  deps: "none",
  sandboxMode: "strict",
  axioms: [],
  vacuityMode: "refute-vacuous",
};
