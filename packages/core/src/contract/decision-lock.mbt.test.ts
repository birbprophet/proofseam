import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

type Entry = C.DecisionLockEntry;
type Code = C.DecisionLockViolationCode;
type Field = C.DecisionLockField;
type Tracked = "status" | "summary" | "ownerApprovalRef" | "predicateAnchor";
type Triple = readonly [Code, string, Field];

const KINDS = ["route", "export", "spec", "theorem", "test"] as const;
const POLICY = "proofseam.policy.json";

const entryOf = (
  n: number,
  status: C.DecisionStatus,
  policy: boolean
): Entry => ({
  id: `decision-${String(n)}`,
  status,
  summary: `Owner keeps feature ${String(n)}`,
  ownerApprovalRef: `#${String(100 + n)}`,
  predicateAnchor: {
    kind: KINDS[n % KINDS.length] ?? "export",
    path: `src/feature-${String(n)}.ts`,
    symbol: `feature${String(n)}`,
  },
  ...(policy
    ? { policyField: { path: POLICY, field: `features.f${String(n)}` } }
    : {}),
});

const anchoredFile = (symbol: string) =>
  `export const ${symbol} = () => ${symbol}Ready;\n`;
const DETACHED = [
  () => "export const unrelated = 0;\n",
  (symbol: string) => `export const ${symbol}Extra = 1;\n`,
  (symbol: string) => `export const x${symbol} = 1;\n`,
  (symbol: string) => `export const ${symbol}π = 1;\n`,
  (symbol: string) => `export const π${symbol} = 1;\n`,
] as const;

const nonEmpty = <T>(xs: ReadonlyArray<T>) => {
  if (!Arr.isReadonlyArrayNonEmpty(xs)) throw new TypeError("empty manifest");
  return xs;
};
const manifestOf = (entries: ReadonlyArray<Entry>): C.DecisionLockManifest => ({
  schemaVersion: C.DECISION_LOCK_SCHEMA_VERSION,
  entries: nonEmpty(entries),
});

interface Track {
  deleted: boolean;
  readonly fields: Set<Tracked>;
  policyDropped: boolean;
}
interface Model {
  readonly base: ReadonlyArray<Entry>;
  readonly head: Array<Entry>;
  readonly files: Map<string, string>;
  readonly attached: Map<string, boolean>;
  readonly bound: Map<string, boolean>;
  readonly track: Map<string, Track>;
  readonly replace: ReadonlyArray<string>;
  readonly anchored: boolean;
  next: number;
}

const OPS = [
  "add",
  "delete",
  "retire",
  "summary",
  "anchor",
  "approval",
  "dropPolicy",
  "detach",
  "unbind",
  "reorder",
] as const;
type Op = (typeof OPS)[number];

const policyJson = (m: Model) => {
  const features: Record<string, boolean> = {};
  for (const e of m.head)
    if (e.policyField !== undefined && m.bound.get(e.id) === true)
      features[Str.slice("features.".length)(e.policyField.field)] = true;
  return JSON.stringify({ features, unrelated: { flag: true } });
};

const apply = (m: Model, op: Op, pick: number, variant: number): void => {
  const at = pick % m.head.length;
  const e = m.head[at];
  if (e === undefined) return;
  const t = m.track.get(e.id);
  const mark = (field: Tracked) => t?.fields.add(field);
  const put = (next: Entry) => {
    m.head[at] = next;
  };
  if (op === "add") {
    const n = m.next;
    m.next += 1;
    const fresh = entryOf(n, "active", variant % 2 === 0);
    m.head.push(fresh);
    m.files.set(
      fresh.predicateAnchor.path,
      anchoredFile(fresh.predicateAnchor.symbol)
    );
    m.attached.set(fresh.id, true);
    m.bound.set(fresh.id, true);
  } else if (op === "delete") {
    if (m.head.length < 2) return;
    m.head.splice(at, 1);
    if (t !== undefined) t.deleted = true;
  } else if (op === "retire") {
    if (e.status !== "active") return;
    put({ ...e, status: "retired" });
    mark("status");
  } else if (op === "summary") {
    put({ ...e, summary: `${e.summary} revised ${String(m.next)}` });
    m.next += 1;
    mark("summary");
  } else if (op === "anchor") {
    const symbol = `moved${String(m.next)}`;
    m.next += 1;
    put({ ...e, predicateAnchor: { ...e.predicateAnchor, symbol } });
    m.files.set(e.predicateAnchor.path, anchoredFile(symbol));
    m.attached.set(e.id, true);
    mark("predicateAnchor");
  } else if (op === "approval") {
    put({ ...e, ownerApprovalRef: `#${String(9000 + m.next)}` });
    m.next += 1;
    mark("ownerApprovalRef");
  } else if (op === "dropPolicy") {
    if (e.policyField === undefined) return;
    const { policyField: _dropped, ...rest } = e;
    put(rest);
    if (t !== undefined) t.policyDropped = true;
  } else if (op === "detach") {
    const detach = DETACHED[variant % DETACHED.length] ?? DETACHED[0];
    m.files.set(e.predicateAnchor.path, detach(e.predicateAnchor.symbol));
    m.attached.set(e.id, false);
  } else if (op === "unbind") {
    m.bound.set(e.id, false);
  } else {
    m.head.reverse();
  }
};

const genModel = (t: {
  readonly int: (a: number, b: number) => number;
}): Model => {
  const size = t.int(1, 4);
  const base = Arr.makeBy(size, (i) =>
    entryOf(i, t.int(0, 3) === 0 ? "retired" : "active", t.int(0, 1) === 1)
  );
  const files = new Map(
    Arr.map(
      base,
      (e) =>
        [
          e.predicateAnchor.path,
          anchoredFile(e.predicateAnchor.symbol),
        ] as const
    )
  );
  const replace = [
    ...Arr.filter(
      Arr.map(base, (e) => e.id),
      () => t.int(0, 3) === 0
    ),
    ...(t.int(0, 7) === 0 ? ["ghost-decision"] : []),
  ];
  const m: Model = {
    base,
    head: [...base],
    files,
    attached: new Map(Arr.map(base, (e) => [e.id, true] as const)),
    bound: new Map(Arr.map(base, (e) => [e.id, true] as const)),
    track: new Map(
      Arr.map(
        base,
        (e) =>
          [
            e.id,
            {
              deleted: false,
              fields: new Set<Tracked>(),
              policyDropped: false,
            },
          ] as const
      )
    ),
    replace,
    anchored: t.int(0, 5) !== 0,
    next: size,
  };
  const steps = t.int(0, 5);
  for (let i = 0; i < steps; i += 1)
    apply(
      m,
      OPS[t.int(0, OPS.length - 1)] ?? "reorder",
      t.int(0, 7),
      t.int(0, 5)
    );
  return m;
};

const driftCode = (field: Tracked): Code =>
  field === "status" ? "entry-retired" : "entry-altered";

const expectedOf = (m: Model): ReadonlyArray<Triple> => {
  const out: Array<Triple> = [];
  const replace = new Set(m.replace);
  for (const b of m.anchored ? m.base : []) {
    const t = m.track.get(b.id);
    if (t === undefined) continue;
    const touched = t.fields.size > 0 || t.policyDropped;
    if (t.deleted) out.push(["entry-deleted", b.id, "entry"]);
    else if (touched && replace.has(b.id)) {
      if (!t.fields.has("ownerApprovalRef"))
        out.push(["approval-not-renewed", b.id, "ownerApprovalRef"]);
    } else if (touched) {
      for (const f of t.fields) out.push([driftCode(f), b.id, f]);
      if (t.policyDropped) out.push(["entry-weakened", b.id, "policyField"]);
    }
  }
  const usable = new Set(
    Arr.map(
      Arr.filter(m.anchored ? m.base : [], (b) => {
        const t = m.track.get(b.id);
        return (
          t !== undefined &&
          !t.deleted &&
          (t.fields.size > 0 || t.policyDropped)
        );
      }),
      (b) => b.id
    )
  );
  for (const id of m.replace)
    if (!usable.has(id)) out.push(["stale-replacement", id, "replace"]);
  for (const e of m.head) {
    if (e.status !== "active") continue;
    if (m.attached.get(e.id) !== true)
      out.push(["anchor-detached", e.id, "predicateAnchor"]);
    if (e.policyField !== undefined && m.bound.get(e.id) !== true)
      out.push(["policy-field-unbound", e.id, "policyField"]);
  }
  return out;
};

const key = (x: Triple) => JSON.stringify(x);
const sortedKeys = (xs: ReadonlyArray<Triple>) =>
  Arr.sort(Arr.map(xs, key), Order.String);

it.effect(
  "the decision lock refuses exactly the deletions, unapproved changes, and detached anchors its model predicts",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x341_0001,
        runs: 400,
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
              for (const f of v.violations) {
                if (f.code === "entry-altered" || f.code === "entry-retired")
                  assert.notStrictEqual(f.base, f.head);
                if (f.code === "entry-deleted") assert.isDefined(f.base);
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);

const VALID = manifestOf([
  entryOf(1, "active", true),
  entryOf(2, "retired", false),
]);
const VALID_JSON = JSON.stringify(VALID);
type Raw = Record<string, unknown>;
const editEntry = (edit: (e: Raw) => Raw) => (): unknown => ({
  ...VALID,
  entries: Arr.map(VALID.entries, (e, i) => (i === 0 ? edit({ ...e }) : e)),
});
const withApproval = (ref: string) =>
  editEntry((e) => ({ ...e, ownerApprovalRef: ref }));
const withAnchor = (edit: Raw) =>
  editEntry((e) => ({
    ...e,
    predicateAnchor: { ...VALID.entries[0].predicateAnchor, ...edit },
  }));

const DOCUMENTS: ReadonlyArray<readonly [string, boolean, () => unknown]> = [
  ["valid", true, () => VALID],
  [
    "keyOrder",
    true,
    () => ({ entries: VALID.entries, schemaVersion: VALID.schemaVersion }),
  ],
  ["issueRef", true, () => withApproval("birbprophet/proofseam#341")()],
  [
    "commitRef",
    true,
    () => withApproval("0123456789abcdef0123456789abcdef01234567")(),
  ],
  [
    "issueUrl",
    true,
    () =>
      withApproval(
        "https://github.com/birbprophet/proofseam/issues/298#issuecomment-1"
      )(),
  ],
  [
    "pullReviewUrl",
    true,
    () => withApproval("https://github.com/o/r/pull/1#pullrequestreview-42")(),
  ],
  [
    "pullDiffCommentUrl",
    true,
    () => withApproval("https://github.com/o/r/pull/1#discussion_r99")(),
  ],
  [
    "discussionCommentUrl",
    true,
    () =>
      withApproval(
        "https://github.com/o/r/discussions/5#discussioncomment-7"
      )(),
  ],
  [
    "commitUrl",
    true,
    () =>
      withApproval(
        "https://github.com/o/r/commit/0123456789abcdef0123456789abcdef01234567"
      )(),
  ],
  [
    "junkFragmentApproval",
    false,
    withApproval("https://github.com/o/r/issues/1#junk"),
  ],
  [
    "zeroFragmentApproval",
    false,
    withApproval("https://github.com/o/r/issues/1#issuecomment-0"),
  ],
  [
    "pullFragmentOnIssue",
    false,
    withApproval("https://github.com/o/r/issues/1#discussion_r1"),
  ],
  [
    "trailingSlashApproval",
    false,
    withApproval("https://github.com/o/r/issues/1/"),
  ],
  ["queryApproval", false, withApproval("https://github.com/o/r/issues/1?x=1")],
  ["upperHostApproval", false, withApproval("https://GitHub.com/o/r/issues/1")],
  ["dotOwnerApproval", false, withApproval("https://github.com/../r/issues/1")],
  [
    "duplicateId",
    false,
    () => ({ ...VALID, entries: [VALID.entries[0], VALID.entries[0]] }),
  ],
  [
    "duplicateKey",
    false,
    () => `{"schemaVersion":"decision-lock/1",${Str.slice(1)(VALID_JSON)}`,
  ],
  ["trailing", false, () => `${VALID_JSON}x`],
  ["excessTop", false, () => ({ ...VALID, notes: "extra" })],
  ["excessEntry", false, editEntry((e) => ({ ...e, notes: "extra" }))],
  ["excessAnchor", false, withAnchor({ line: 3 })],
  [
    "missingApproval",
    false,
    editEntry(({ ownerApprovalRef: _gone, ...e }) => e),
  ],
  ["blankApproval", false, withApproval("")],
  ["branchApproval", false, withApproval("main")],
  [
    "blobApproval",
    false,
    withApproval("https://github.com/o/r/blob/main/README.md"),
  ],
  ["shortSha", false, withApproval("0123456")],
  ["escapePath", false, withAnchor({ path: "../secret.ts" })],
  ["absolutePath", false, withAnchor({ path: "/etc/passwd" })],
  ["dotSegment", false, withAnchor({ path: "src/./feature.ts" })],
  ["backslashPath", false, withAnchor({ path: "src\\feature.ts" })],
  ["blankSymbol", false, withAnchor({ symbol: " " })],
  ["badKind", false, withAnchor({ kind: "comment" })],
  ["badStatus", false, editEntry((e) => ({ ...e, status: "deprecated" }))],
  ["paddedSummary", false, editEntry((e) => ({ ...e, summary: " padded" }))],
  ["multilineSummary", false, editEntry((e) => ({ ...e, summary: "a\nb" }))],
  [
    "yamlPolicy",
    false,
    editEntry((e) => ({
      ...e,
      policyField: { path: "policy.yaml", field: "a" },
    })),
  ],
  ["emptyEntries", false, () => ({ ...VALID, entries: [] })],
  [
    "wrongVersion",
    false,
    () => ({ ...VALID, schemaVersion: "decision-lock/2" }),
  ],
  [
    "numberVersion",
    false,
    () => `{"schemaVersion":1e999,${Str.slice(1)(VALID_JSON)}`,
  ],
];

it.effect(
  "the decision lock decoder accepts exactly the well-formed canonical manifests",
  () =>
    Effect.gen(function* () {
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
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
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
      const verdict = yield* exhaustive({
        axes: {
          input: [
            ["clean", true, [], sources],
            ["badId", false, [" bad"], sources],
            ["repeated", false, ["decision-1", "decision-1"], sources],
            ["twice", false, [], [...sources, ...sources]],
          ] as const,
        },
        prop: ({ input: [name, ok, replace, given] }) =>
          Effect.sync(() => {
            const v = C.evaluateDecisionLock({
              manifest: VALID,
              baseManifest: VALID,
              replace,
              sources: given,
            });
            assert.strictEqual(v.accepted, ok, name);
            if (!ok)
              assert.deepStrictEqual(
                Arr.map(v.violations, (f) => f.code),
                ["invalid-input"],
                name
              );
            assert.strictEqual(v.anchor, ok ? "base-manifest" : "none");
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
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
      const renewal = yield* exhaustive({
        axes: {
          pair: [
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
          ] as const,
        },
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
              return;
            }
            assert.isFalse(v.accepted, name);
            assert.deepStrictEqual(
              Arr.map(v.violations, (f) => f.code),
              [expected],
              name
            );
          }),
      });
      assert.strictEqual(renewal._tag, "Passed", JSON.stringify(renewal));

      const boundary = yield* exhaustive({
        axes: {
          sample: [
            ["exact", "export const checkout = 1;\n", true],
            ["unicodeSuffix", "export const checkoutπ = 1;\n", false],
            ["unicodePrefix", "export const πcheckout = 1;\n", false],
            ["zwjSuffix", "export const checkout\u200d = 1;\n", false],
            ["combiningMark", "export const checkout\u0301 = 1;\n", false],
          ] as const,
        },
        prop: ({ sample: [name, content, accepted] }) =>
          Effect.sync(() => {
            const v = C.evaluateDecisionLock({
              manifest: manifestOf([baseEntry("#1")]),
              sources: [{ path: "src/checkout.ts", content }],
            });
            assert.strictEqual(v.accepted, accepted, name);
            if (!accepted)
              assert.deepStrictEqual(
                Arr.map(v.violations, (f) => f.code),
                ["anchor-detached"],
                name
              );
          }),
      });
      assert.strictEqual(boundary._tag, "Passed", JSON.stringify(boundary));
    })
);
