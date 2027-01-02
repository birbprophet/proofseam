import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  anchoredFile,
  DOCUMENTS,
  type Entry,
  expectedOf,
  genModel,
  manifestOf,
  POLICY,
  policyJson,
  sortedKeys,
  type Triple,
  VALID,
} from "./decision-lock/fixtures.fake.ts";

it.effect(
  "the decision lock refuses exactly the deletions, unapproved changes, and detached anchors its model predicts",
  () =>
    Effect.gen(function* () {
      const runs = 400;
      let expectedAnchored = 0;
      let completedAnchored = 0;
      let expectedBootstrap = 0;
      let completedBootstrap = 0;
      const completedChanged = new Set<boolean>();
      let expectedAlteredOrRetired = 0;
      let checkedAlteredOrRetired = 0;
      let expectedDeleted = 0;
      let checkedDeleted = 0;
      const verdict = yield* checkTape({
        seed: 0x341_0001,
        runs,
        gen: genModel,
        prop: (m) =>
          Effect.sync(() => {
            const head = manifestOf(m.head);
            const base = m.anchored ? manifestOf(m.base) : undefined;
            const sources = [
              ...Arr.map([...m.files], ([path, content]) => ({
                path,
                content,
              })),
              { path: POLICY, content: policyJson(m) },
            ];
            const v = C.evaluateDecisionLock({
              manifest: head,
              baseManifest: base,
              replace: m.replace,
              sources,
            });
            const expected = expectedOf(m);
            const got = Arr.map(v.violations, (f): Triple => [
              f.code,
              f.entry,
              f.field,
            ]);
            assert.deepStrictEqual(sortedKeys(got), sortedKeys(expected));
            assert.strictEqual(v.accepted, expected.length === 0);
            assert.isTrue(S.is(C.DecisionLockVerdict)(v));
            assert.strictEqual(
              v.anchor,
              m.anchored ? "base-manifest" : "bootstrap"
            );
            const baseIds = new Set(
              m.anchored ? Arr.map(m.base, (e) => e.id) : []
            );
            assert.deepStrictEqual(
              v.added,
              Arr.sort(
                Arr.filter(
                  Arr.map(m.head, (e) => e.id),
                  (id) => !baseIds.has(id)
                ),
                Order.String
              )
            );
            assert.strictEqual(
              v.totals.active + v.totals.retired,
              m.head.length
            );
            const reversed = manifestOf([...m.head].reverse());
            assert.strictEqual(
              C.computeDecisionLockDigest(reversed),
              v.manifestDigest
            );
            if (m.anchored) {
              expectedAnchored += 1;
              for (const [code] of expected) {
                if (code === "entry-altered" || code === "entry-retired")
                  expectedAlteredOrRetired += 1;
                if (code === "entry-deleted") expectedDeleted += 1;
              }
            } else {
              expectedBootstrap += 1;
            }
            if (base !== undefined) {
              const changed =
                v.added.length > 0 ||
                Arr.some(
                  [...m.track.values()],
                  (t) => t.deleted || t.fields.size > 0 || t.policyDropped
                );
              assert.strictEqual(
                v.manifestDigest !== v.baseManifestDigest,
                changed
              );
              completedChanged.add(changed);
              for (const f of v.violations) {
                if (f.code === "entry-altered" || f.code === "entry-retired") {
                  assert.notStrictEqual(f.base, f.head);
                  checkedAlteredOrRetired += 1;
                }
                if (f.code === "entry-deleted") {
                  assert.isDefined(f.base);
                  checkedDeleted += 1;
                }
              }
              completedAnchored += 1;
            } else {
              completedBootstrap += 1;
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAbove(expectedAnchored, 0);
      assert.isAbove(expectedBootstrap, 0);
      assert.strictEqual(completedAnchored, expectedAnchored);
      assert.strictEqual(completedBootstrap, expectedBootstrap);
      assert.strictEqual(completedAnchored + completedBootstrap, runs);
      assert.sameMembers([...completedChanged], [false, true]);
      assert.isAbove(expectedAlteredOrRetired, 0);
      assert.strictEqual(checkedAlteredOrRetired, expectedAlteredOrRetired);
      assert.isAbove(expectedDeleted, 0);
      assert.strictEqual(checkedDeleted, expectedDeleted);
    }),
  { timeout: 60_000 }
);

it.effect(
  "the decision lock decoder accepts exactly the well-formed canonical manifests",
  () =>
    Effect.gen(function* () {
      const completedAccepted = new Set<string>();
      const completedRefused = new Set<string>();
      const verdict = yield* exhaustive({
        axes: { document: DOCUMENTS },
        prop: ({ document: [name, ok, make] }) =>
          Effect.sync(() => {
            const made = make();
            const raw = typeof made === "string" ? made : JSON.stringify(made);
            const decoded = C.decodeDecisionLockManifestJson(raw);
            assert.strictEqual(Result.isSuccess(decoded), ok, name);
            if (Result.isFailure(decoded)) {
              const refused = C.refuseDecisionLock(decoded.failure);
              assert.isFalse(refused.accepted);
              assert.deepStrictEqual(
                Arr.map(refused.violations, (f) => f.code),
                ["invalid-input"]
              );
              assert.isTrue(S.is(C.DecisionLockVerdict)(refused));
              completedRefused.add(name);
            } else {
              completedAccepted.add(name);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers(
        [...completedAccepted],
        Arr.map(
          Arr.filter(DOCUMENTS, ([, ok]) => ok),
          ([name]) => name
        )
      );
      assert.sameMembers(
        [...completedRefused],
        Arr.map(
          Arr.filter(DOCUMENTS, ([, ok]) => !ok),
          ([name]) => name
        )
      );
    })
);

it.effect(
  "the decision lock refuses malformed replacement lists and ambiguous sources before judging",
  () =>
    Effect.gen(function* () {
      const sources = [
        { path: "src/feature-1.ts", content: anchoredFile("feature1") },
        { path: POLICY, content: JSON.stringify({ features: { f1: true } }) },
      ];
      const inputs = [
        ["clean", true, [], sources],
        ["badId", false, [" bad"], sources],
        ["repeated", false, ["decision-1", "decision-1"], sources],
        ["twice", false, [], [...sources, ...sources]],
      ] as const;
      const completedAcceptedInputs = new Set<string>();
      const completedRefusedInputs = new Set<string>();
      const verdict = yield* exhaustive({
        axes: { input: inputs },
        prop: ({ input: [name, ok, replace, given] }) =>
          Effect.sync(() => {
            const v = C.evaluateDecisionLock({
              manifest: VALID,
              baseManifest: VALID,
              replace,
              sources: given,
            });
            assert.strictEqual(v.accepted, ok, name);
            if (!ok) {
              assert.deepStrictEqual(
                Arr.map(v.violations, (f) => f.code),
                ["invalid-input"],
                name
              );
              completedRefusedInputs.add(name);
            } else {
              completedAcceptedInputs.add(name);
            }
            assert.strictEqual(v.anchor, ok ? "base-manifest" : "none");
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...completedAcceptedInputs], ["clean"]);
      assert.sameMembers(
        [...completedRefusedInputs],
        ["badId", "repeated", "twice"]
      );
      const missing = C.evaluateDecisionLock({
        manifest: VALID,
        sources: [],
      });
      assert.deepStrictEqual(
        sortedKeys(
          Arr.map(missing.violations, (f): Triple => [f.code, f.entry, f.field])
        ),
        sortedKeys([
          ["anchor-detached", "decision-1", "predicateAnchor"],
          ["policy-field-unbound", "decision-1", "policyField"],
        ])
      );
    })
);

it.effect(
  "canonical approval identity blocks renewal bypasses and Unicode identifier boundaries block renamed symbols",
  () =>
    Effect.gen(function* () {
      const baseEntry = (ref: string): Entry => ({
        id: "checkout",
        status: "active",
        summary: "Checkout stays live",
        ownerApprovalRef: ref,
        predicateAnchor: {
          kind: "export",
          path: "src/checkout.ts",
          symbol: "checkout",
        },
      });
      const pairs = [
        [
          "junkFragment",
          "https://github.com/o/r/issues/1",
          "https://github.com/o/r/issues/1#junk",
          "invalid-input",
        ],
        [
          "trailingSlash",
          "https://github.com/o/r/issues/1",
          "https://github.com/o/r/issues/1/",
          "invalid-input",
        ],
        [
          "queryString",
          "https://github.com/o/r/issues/1",
          "https://github.com/o/r/issues/1?a=1",
          "invalid-input",
        ],
        [
          "upperHost",
          "https://github.com/o/r/issues/1",
          "https://GitHub.com/o/r/issues/1",
          "invalid-input",
        ],
        [
          "upperOwnerRepo",
          "https://github.com/o/r/issues/1",
          "https://github.com/O/R/issues/1",
          "approval-not-renewed",
        ],
        [
          "issueToPull",
          "https://github.com/o/r/issues/1",
          "https://github.com/o/r/pull/1",
          "approval-not-renewed",
        ],
        [
          "urlToShort",
          "https://github.com/o/r/issues/1",
          "o/r#1",
          "approval-not-renewed",
        ],
        [
          "shortToUrl",
          "#1",
          "https://github.com/o/r/issues/1",
          "approval-not-renewed",
        ],
        [
          "strippedComment",
          "https://github.com/o/r/issues/1#issuecomment-5",
          "https://github.com/o/r/issues/1",
          "approval-not-renewed",
        ],
        [
          "sameCommentUpperRepo",
          "https://github.com/o/r/issues/1#issuecomment-5",
          "https://github.com/O/R/pull/1#issuecomment-5",
          "approval-not-renewed",
        ],
        [
          "commitShaToUrl",
          "0123456789abcdef0123456789abcdef01234567",
          "https://github.com/o/r/commit/0123456789abcdef0123456789abcdef01234567",
          "approval-not-renewed",
        ],
        [
          "newIssue",
          "https://github.com/o/r/issues/1",
          "https://github.com/o/r/issues/2",
          "accepted",
        ],
        [
          "newComment",
          "https://github.com/o/r/issues/1",
          "https://github.com/o/r/issues/1#issuecomment-5",
          "accepted",
        ],
        [
          "laterComment",
          "https://github.com/o/r/issues/1#issuecomment-5",
          "https://github.com/o/r/issues/1#issuecomment-9",
          "accepted",
        ],
      ] as const;
      const completedRenewalAccepted = new Set<string>();
      const completedRenewalRefused = new Set<string>();
      const renewal = yield* exhaustive({
        axes: { pair: pairs },
        prop: ({ pair: [name, wasRef, nowRef, expected] }) =>
          Effect.sync(() => {
            const v = C.evaluateDecisionLock({
              manifest: manifestOf([
                { ...baseEntry(nowRef), status: "retired" },
              ]),
              baseManifest: manifestOf([baseEntry(wasRef)]),
              replace: ["checkout"],
              sources: [],
            });
            if (expected === "accepted") {
              assert.isTrue(v.accepted, name);
              completedRenewalAccepted.add(name);
            } else {
              assert.isFalse(v.accepted, name);
              assert.deepStrictEqual(
                Arr.map(v.violations, (f) => f.code),
                [expected],
                name
              );
              completedRenewalRefused.add(name);
            }
          }),
      });
      assert.strictEqual(renewal._tag, "Passed", JSON.stringify(renewal));
      assert.sameMembers(
        [...completedRenewalAccepted],
        Arr.map(
          Arr.filter(pairs, ([, , , expected]) => expected === "accepted"),
          ([name]) => name
        )
      );
      assert.sameMembers(
        [...completedRenewalRefused],
        Arr.map(
          Arr.filter(pairs, ([, , , expected]) => expected !== "accepted"),
          ([name]) => name
        )
      );

      const samples = [
        ["exact", "export const checkout = 1;\n", true],
        ["unicodeSuffix", "export const checkoutπ = 1;\n", false],
        ["unicodePrefix", "export const πcheckout = 1;\n", false],
        ["zwjSuffix", "export const checkout\u200d = 1;\n", false],
        ["combiningMark", "export const checkout\u0301 = 1;\n", false],
      ] as const;
      const completedBoundaryAccepted = new Set<string>();
      const completedBoundaryDetached = new Set<string>();
      const boundary = yield* exhaustive({
        axes: { sample: samples },
        prop: ({ sample: [name, content, accepted] }) =>
          Effect.sync(() => {
            const v = C.evaluateDecisionLock({
              manifest: manifestOf([baseEntry("#1")]),
              sources: [{ path: "src/checkout.ts", content }],
            });
            assert.strictEqual(v.accepted, accepted, name);
            if (!accepted) {
              assert.deepStrictEqual(
                Arr.map(v.violations, (f) => f.code),
                ["anchor-detached"],
                name
              );
              completedBoundaryDetached.add(name);
            } else {
              completedBoundaryAccepted.add(name);
            }
          }),
      });
      assert.strictEqual(boundary._tag, "Passed", JSON.stringify(boundary));
      assert.sameMembers([...completedBoundaryAccepted], ["exact"]);
      assert.sameMembers(
        [...completedBoundaryDetached],
        ["unicodeSuffix", "unicodePrefix", "zwjSuffix", "combiningMark"]
      );
    })
);
