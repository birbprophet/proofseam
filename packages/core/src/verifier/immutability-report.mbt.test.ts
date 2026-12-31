import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";

const TIMEOUT = 60_000;
const TOOLCHAIN = "leanprover/lean4:v4.36.0";
const GIFT = "Main.gift";
const CHANGES = [
  "none",
  "altered",
  "redefined",
  "assumed",
  "retyped",
  "downgraded",
] as const;
type Change = (typeof CHANGES)[number];
type Mode = "reports" | "signatures" | "hashes" | "none";

const definition = (value: string): V.StatementClosureEntry => ({
  name: "Main.P",
  module: "Main",
  kind: "def",
  levelParams: [],
  elaboratedType: "Prop",
  rawType: "S(0)",
  elaboratedValue: value,
  rawValue: `C(${value},[])`,
  axioms: [],
  references: [],
});

const rowOf = (input: {
  readonly name: string;
  readonly rawType: string;
  readonly axioms: ReadonlyArray<string>;
  readonly definitions: ReadonlyArray<V.StatementClosureEntry>;
}): V.InspectedTheoremStatement => {
  const { name, rawType, axioms, definitions } = input;
  const names = Arr.map(definitions, (d) => d.name);
  return {
    name,
    module: "Main",
    levelParams: [],
    elaboratedType: rawType,
    rawType,
    statementHash: V.computeStatementHash({ name, levelParams: [], rawType }),
    transitiveClosureHash: V.computeTransitiveClosureHash({
      toolchain: TOOLCHAIN,
      name,
      levelParams: [],
      rawType,
      axioms,
      definitions,
    }),
    axioms,
    directReferences: names,
    closureNames: names,
  };
};

const sideOf = (input: {
  readonly moduleName: string;
  readonly change: Change;
  readonly mode: Mode;
  readonly head: boolean;
}) => {
  const { moduleName, mode, head } = input;
  const change = head ? input.change : "none";
  const specHash = C.sha256Digest(
    head && input.change !== "none" ? "head" : "base"
  );
  const closure = [definition(change === "redefined" ? "False" : "True")];
  const usesGift = input.change === "retyped";
  const target = rowOf({
    name: "target",
    rawType: change === "altered" ? "C(True,[])" : "C(Main.P,[])",
    axioms: [
      ...(change === "assumed" ? ["Main.extra", "Main.more"] : []),
      ...(usesGift ? [GIFT] : []),
      "propext",
    ],
    definitions: change === "altered" ? [] : closure,
  });
  const other = rowOf({
    name: "other",
    rawType: "C(True,[])",
    axioms: [],
    definitions: [],
  });
  const theorems = [other, target];
  const gift = rowOf({
    name: GIFT,
    rawType: change === "retyped" ? "C(False,[])" : "C(True,[])",
    axioms: [GIFT],
    definitions: [],
  });
  const receipt: C.VerificationReceipt = {
    moduleName,
    specHash,
    backend: "lean4",
    toolchain: TOOLCHAIN,
    tcbLoc: 2,
    deBruijnBudgetLoc: 2_200,
    policy: C.DEFAULT_VERIFICATION_POLICY,
    theoremCount: 2,
    claims: Arr.map(theorems, (thm) => ({
      name: thm.name,
      status:
        thm.name === "target" && change === "downgraded"
          ? ("assumed" as const)
          : ("proven" as const),
      evidence: Arr.join(
        [
          thm.axioms.length === 0
            ? "lean4 kernel: axiom-free proof"
            : `lean4 kernel proof; axioms: ${Arr.join(thm.axioms, ",")}`,
          ...(mode === "none" ? [] : [`stmt=${thm.statementHash}`]),
          "mem=systemd",
          "sandbox=bwrap",
        ],
        "; "
      ),
    })),
    mode: "strict",
  };
  const body = {
    moduleName,
    specHash,
    toolchain: TOOLCHAIN,
    theorems,
    ...(usesGift ? { expectedAxioms: Arr.of(gift) } : {}),
    closure,
  };
  const report: V.StatementInspectReport = {
    ...body,
    schemaVersion: V.STATEMENT_INSPECT_SCHEMA_VERSION,
    backend: "lean4",
    zeroCache: true,
    cacheBypassed: true,
    cacheHits: 0,
    sandbox: "bwrap",
    memGuard: "systemd",
    reportDigest: V.computeStatementReportDigest(body),
  };
  const signatures = Arr.map(theorems, (thm) => ({
    name: thm.name,
    statementHash: thm.statementHash,
    statement: thm.rawType,
    allowedAxioms: thm.axioms,
  }));
  return { receipt, report, signatures };
};

const compare = (input: {
  readonly mode: Mode;
  readonly pairs: ReadonlyArray<{
    readonly moduleName: string;
    readonly change: Change;
  }>;
}) => {
  const { mode, pairs } = input;
  const side = (head: boolean) =>
    Arr.map(pairs, (pair) => sideOf({ ...pair, mode, head }));
  const [base, head] = [side(false), side(true)];
  const statements = (sides: typeof base) => {
    if (mode === "reports") return Arr.map(sides, (s) => s.report);
    return mode === "signatures"
      ? Arr.flatMap(sides, (s) => s.signatures)
      : undefined;
  };
  const [was, now] = [statements(base), statements(head)];
  return V.compareStatementImmutability({
    baseReceipt: Arr.map(base, (s) => s.receipt),
    headReceipt: Arr.map(head, (s) => s.receipt),
    ...(was === undefined || now === undefined
      ? {}
      : { baseStatements: was, headStatements: now }),
  });
};

const coherent = (verdict: V.StatementImmutabilityVerdict) => {
  const subjects = Arr.flatMap(verdict.violations, (v) =>
    v.theoremName === undefined
      ? []
      : [`${v.code} ${v.moduleName}::${v.theoremName}`]
  );
  assert.strictEqual(new Set(subjects).size, subjects.length);
  const refused = new Set(
    Arr.flatMap(verdict.violations, (v) =>
      v.theoremName === undefined ? [] : [`${v.moduleName}::${v.theoremName}`]
    )
  );
  const listed = [
    ...verdict.preservedTheorems,
    ...verdict.strengthenedTheorems,
    ...verdict.addedTheorems,
  ];
  assert.strictEqual(new Set(listed).size, listed.length);
  for (const name of listed) assert.isFalse(refused.has(name), name);
};

const targetCodes = (change: Change, mode: Mode): ReadonlyArray<string> => {
  if (change === "none") return [];
  if (mode === "none") {
    const extra = {
      assumed: ["axiom-added"],
      downgraded: ["status-downgraded"],
    };
    return Arr.sort(
      [
        ...(change === "assumed" || change === "downgraded"
          ? extra[change]
          : []),
        "statement-altered",
      ],
      Order.String
    );
  }
  if (change === "redefined")
    return mode === "reports" ? ["closure-altered"] : [];
  return {
    altered: ["statement-altered"],
    assumed: ["axiom-added"],
    retyped: [],
    downgraded: ["status-downgraded"],
  }[change];
};

it.effect(
  "reports each changed theorem once per violation class and never as preserved",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          change: CHANGES,
          sibling: CHANGES,
          mode: ["reports", "hashes", "none"] as const,
        },
        prop: ({ change, sibling, mode }) =>
          Effect.sync(() => {
            const result = compare({
              mode,
              pairs: [
                { moduleName: "Main", change },
                { moduleName: "Main.Next", change: sibling },
              ],
            });
            coherent(result);
            const expected = Arr.map(
              [
                ["Main", change],
                ["Main.Next", sibling],
              ] as const,
              ([moduleName, c]) => {
                const codes = targetCodes(c, mode);
                const blind = mode === "none" && c !== "none";
                return {
                  moduleName,
                  codes,
                  kept: [
                    ...(blind ? [] : [`${moduleName}::other`]),
                    ...(codes.length > 0 || c === "retyped"
                      ? []
                      : [`${moduleName}::target`]),
                  ],
                };
              }
            );
            const detail = JSON.stringify({ change, sibling, mode, result });
            for (const { moduleName, codes } of expected)
              assert.deepStrictEqual(
                Arr.flatMap(result.violations, (v) =>
                  v.moduleName === moduleName && v.theoremName === "target"
                    ? [v.code]
                    : []
                ),
                [...codes],
                detail
              );
            assert.deepStrictEqual(
              [...result.preservedTheorems],
              Arr.sort(
                Arr.flatMap(expected, (e) => e.kept),
                Order.String
              ),
              detail
            );
            assert.strictEqual(
              result.accepted,
              Arr.every([change, sibling], (c) =>
                mode === "hashes"
                  ? c === "none" || c === "redefined"
                  : c === "none"
              ),
              detail
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "keeps every distinct cause in a merged finding and states the precise one",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          change: ["altered", "assumed"] as const,
          mode: ["reports", "signatures"] as const,
        },
        prop: ({ change, mode }) =>
          Effect.sync(() => {
            const result = compare({
              mode,
              pairs: [{ moduleName: "Main", change }],
            });
            coherent(result);
            const [finding, ...rest] = result.violations;
            assert.strictEqual(rest.length, 0, JSON.stringify(result));
            const parts = Str.split("; ")(finding?.message ?? "");
            assert.strictEqual(new Set(parts).size, parts.length);
            if (change === "altered") {
              assert.strictEqual(parts.length, 2);
              assert.notInclude(finding?.message, "without verifiable");
            } else {
              assert.strictEqual(parts.length, 4);
              for (const axiom of ["Main.extra", "Main.more"])
                assert.include(finding?.message, axiom);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "keeps module findings apart and drops a theorem with an invalid statement record or a refused improvement",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          fault: ["dropped-names", "duplicate-signature", "upgrade"] as const,
          upgraded: [false, true] as const,
        },
        prop: ({ fault, upgraded }) =>
          Effect.sync(() => {
            const base = sideOf({
              moduleName: "Main",
              change: "none",
              mode: "hashes",
              head: false,
            });
            const weaker: C.VerificationReceipt = {
              ...base.receipt,
              claims: Arr.map(base.receipt.claims, (c) => ({
                ...c,
                status: "assumed" as const,
              })),
            };
            const wasReceipt = upgraded ? weaker : base.receipt;
            const [first] = base.signatures;
            assert.isDefined(first);
            const result = V.compareStatementImmutability({
              baseReceipt:
                fault === "dropped-names"
                  ? { ...wasReceipt, forbiddenDecls: ["Main.a", "Main.b"] }
                  : wasReceipt,
              headReceipt:
                fault === "upgrade"
                  ? {
                      ...base.receipt,
                      claims: Arr.map(base.receipt.claims, (c) =>
                        c.name === "other"
                          ? {
                              ...c,
                              evidence: `${c.evidence}; closure=${C.sha256Digest("x")}; bogus`,
                            }
                          : c
                      ),
                    }
                  : base.receipt,
              ...(fault === "duplicate-signature"
                ? {
                    baseStatements: base.signatures,
                    headStatements: [...base.signatures, first],
                  }
                : {}),
            });
            coherent(result);
            const kept =
              fault === "dropped-names"
                ? ["Main::other", "Main::target"]
                : ["Main::target"];
            const detail = JSON.stringify({ fault, result });
            assert.deepStrictEqual(
              [...result.preservedTheorems],
              upgraded ? [] : kept,
              detail
            );
            assert.deepStrictEqual(
              [...result.strengthenedTheorems],
              upgraded ? kept : [],
              detail
            );
            assert.strictEqual(
              result.violations.length,
              fault === "dropped-names" ? 2 : 1,
              detail
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const FAULTS = [
  "none",
  "report-twice",
  "receipt-twice",
  "claim-twice",
  "other-spec",
  "one-sided",
] as const;
const ADDITIONS = ["none", "sound", "axiom", "unproven", "module"] as const;
const claimOf = (kind: "sound" | "axiom" | "unproven"): C.SurfaceClaim => ({
  name: "extra",
  status: kind === "unproven" ? "assumed" : "proven",
  evidence: `${kind === "axiom" ? "lean4 kernel proof; axioms: Main.extra" : "lean4 kernel: axiom-free proof"}; mem=systemd; sandbox=bwrap`,
});

it.effect(
  "lists each theorem in at most one bucket and vouches for none whose module input is ambiguous",
  () =>
    Effect.gen(function* () {
      const sides = ["base", "head"] as const;
      const flags = [false, true] as const;
      const isStated = (fault: (typeof FAULTS)[number]) =>
        fault === "report-twice" ||
        fault === "other-spec" ||
        fault === "one-sided";
      const caseKey = (c: {
        readonly fault: (typeof FAULTS)[number];
        readonly side: (typeof sides)[number];
        readonly contradictory: boolean;
        readonly upgraded: boolean;
        readonly addition: (typeof ADDITIONS)[number];
      }) =>
        `${c.fault}:${c.side}:${String(c.contradictory)}:${String(c.upgraded)}:${c.addition}`;
      const cases = Arr.flatMap(FAULTS, (fault) => {
        const additions = isStated(fault) ? (["none"] as const) : ADDITIONS;
        return Arr.flatMap(sides, (side) =>
          Arr.flatMap(flags, (contradictory) =>
            Arr.flatMap(flags, (upgraded) =>
              Arr.map(additions, (addition) => ({
                fault,
                side,
                contradictory,
                upgraded,
                addition,
              }))
            )
          )
        );
      });
      const expectedAll = Arr.flatMap(
        [
          "none",
          "receipt-twice",
          "claim-twice",
          "report-twice",
          "other-spec",
          "one-sided",
        ],
        (fault) =>
          Arr.flatMap(["base", "head"], (side) =>
            Arr.flatMap([false, true], (contradictory) =>
              Arr.flatMap([false, true], (upgraded) =>
                Arr.map(
                  Arr.contains(["none", "receipt-twice", "claim-twice"], fault)
                    ? ["none", "sound", "axiom", "unproven", "module"]
                    : ["none"],
                  (addition) =>
                    `${fault}:${side}:${String(contradictory)}:${String(upgraded)}:${addition}`
                )
              )
            )
          )
      );
      const expectedNone = Arr.filter(expectedAll, Str.endsWith(":none"));
      assert.strictEqual(expectedNone.length, 48);
      assert.strictEqual(expectedAll.length, 144);
      assert.isNotEmpty(expectedNone);
      const completed = new Set<string>();
      const verdict = yield* exhaustive({
        axes: {
          sample: cases,
        },
        prop: ({ sample }) =>
          Effect.sync(() => {
            const { fault, side, contradictory, upgraded, addition } = sample;
            const stated = isStated(fault);
            const made = (moduleName: string, change: Change) =>
              sideOf({ moduleName, change, mode: "hashes", head: true });
            const [main, next] = [
              made("Main", "none"),
              made("Main.Next", "none"),
            ];
            const other = contradictory ? made("Main", "altered") : main;
            const inputs = (at: "base" | "head") => {
              const hit = at === side;
              const claims = [
                ...Arr.map(main.receipt.claims, (c) => ({
                  ...c,
                  status:
                    upgraded && at === "base" && c.name === "target"
                      ? ("assumed" as const)
                      : c.status,
                })),
                ...(hit && fault === "claim-twice"
                  ? Arr.filter(other.receipt.claims, (c) => c.name === "target")
                  : []),
                ...(at === "head" &&
                (addition === "sound" ||
                  addition === "axiom" ||
                  addition === "unproven")
                  ? [claimOf(addition)]
                  : []),
              ];
              const receipt = {
                ...main.receipt,
                claims,
                theoremCount: claims.length,
              };
              const reports = [
                hit && fault === "other-spec"
                  ? made("Main", "altered").report
                  : main.report,
                ...(hit && fault === "report-twice" ? [other.report] : []),
                next.report,
              ];
              return {
                receipts: [
                  receipt,
                  ...(hit && fault === "receipt-twice" ? [other.receipt] : []),
                  next.receipt,
                  ...(at === "head" && addition === "module"
                    ? [made("Main.New", "none").receipt]
                    : []),
                ],
                reports:
                  stated && !(hit && fault === "one-sided")
                    ? reports
                    : undefined,
              };
            };
            const [was, now] = [inputs("base"), inputs("head")];
            const result = V.compareStatementImmutability({
              baseReceipt: was.receipts,
              headReceipt: now.receipts,
              ...(was.reports === undefined
                ? {}
                : { baseStatements: was.reports }),
              ...(now.reports === undefined
                ? {}
                : { headStatements: now.reports }),
            });
            coherent(result);
            const readable = fault === "none";
            const rest =
              fault === "one-sided"
                ? []
                : ["Main.Next::other", "Main.Next::target"];
            const detail = JSON.stringify({ fault, side, addition, result });
            assert.deepStrictEqual(
              [...result.preservedTheorems],
              [
                ...rest,
                ...(readable ? ["Main::other"] : []),
                ...(readable && !upgraded ? ["Main::target"] : []),
              ],
              detail
            );
            assert.deepStrictEqual(
              [...result.strengthenedTheorems],
              readable && upgraded ? ["Main::target"] : [],
              detail
            );
            const news = {
              none: [],
              sound: readable ? ["Main::extra"] : [],
              axiom: [],
              unproven: [],
              module: ["Main.New::other", "Main.New::target"],
            }[addition];
            assert.deepStrictEqual([...result.addedTheorems], news, detail);
            assert.strictEqual(
              result.accepted,
              readable && addition !== "axiom" && addition !== "unproven",
              detail
            );
            completed.add(caseKey(sample));
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(verdict.runs, expectedAll.length);
      assert.sameMembers([...completed], expectedAll);
      assert.deepStrictEqual(
        Arr.filter(expectedNone, (key) => !completed.has(key)),
        []
      );
    }),
  TIMEOUT
);

it.effect(
  "never lists an added theorem that rests on a refused axiom, allowlisted or not",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          retyped: [false, true] as const,
          axiom: [GIFT, "propext"] as const,
        },
        prop: ({ retyped, axiom }) =>
          Effect.sync(() => {
            const at = (head: boolean) =>
              sideOf({
                moduleName: "Main",
                change: "retyped",
                mode: "hashes",
                head: head && retyped,
              }).receipt;
            const after = at(true);
            const result = V.compareStatementImmutability({
              baseReceipt: at(false),
              headReceipt: {
                ...after,
                theoremCount: 3,
                claims: [
                  ...after.claims,
                  {
                    name: "extra",
                    status: "proven",
                    evidence: `lean4 kernel proof; axioms: ${axiom}; mem=systemd; sandbox=bwrap`,
                  },
                ],
              },
              allowedStandardAxioms: [...C.STANDARD_KERNEL_AXIOMS, GIFT],
            });
            coherent(result);
            assert.strictEqual(result.accepted, !retyped);
            assert.deepStrictEqual(
              [...result.addedTheorems],
              retyped && axiom === GIFT ? [] : ["Main::extra"],
              JSON.stringify(result)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "drops a theorem that rests on an axiom refused in another module, whatever the module order",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          refused: [false, true] as const,
          axiom: [GIFT, "propext"] as const,
          bucket: ["added", "preserved", "strengthened"] as const,
          stated: [false, true] as const,
          newFirst: [false, true] as const,
          baseFirst: [false, true] as const,
        },
        prop: ({ refused, axiom, bucket, stated, newFirst, baseFirst }) =>
          Effect.sync(() => {
            const main = (head: boolean) =>
              sideOf({
                moduleName: "Main",
                change: "retyped",
                mode: "reports",
                head: head && refused,
              });
            const thm = rowOf({
              name: "leaf",
              rawType: "C(True,[])",
              axioms: [axiom],
              definitions: [],
            });
            const steady = main(false);
            const leafOf = (status: "assumed" | "proven") => {
              const receipt: C.VerificationReceipt = {
                ...steady.receipt,
                moduleName: "Main.New",
                theoremCount: 1,
                claims: [
                  {
                    name: "leaf",
                    status,
                    evidence: `lean4 kernel proof; axioms: ${axiom}; stmt=${thm.statementHash}; mem=systemd; sandbox=bwrap`,
                  },
                ],
              };
              const {
                expectedAxioms: _axioms,
                reportDigest: _digest,
                ...rest
              } = steady.report;
              const body = {
                ...rest,
                moduleName: "Main.New",
                theorems: [thm],
                closure: [],
              };
              return {
                receipt,
                report: {
                  ...body,
                  reportDigest: V.computeStatementReportDigest(body),
                },
              };
            };
            const order = <T>(items: ReadonlyArray<T>, flip: boolean) =>
              flip ? Arr.reverse(items) : items;
            const was = order(
              bucket === "added"
                ? [main(false)]
                : [
                    main(false),
                    leafOf(bucket === "strengthened" ? "assumed" : "proven"),
                  ],
              baseFirst
            );
            const now = order([main(true), leafOf("proven")], newFirst);
            const result = V.compareStatementImmutability({
              baseReceipt: Arr.map(was, (s) => s.receipt),
              headReceipt: Arr.map(now, (s) => s.receipt),
              ...(stated
                ? {
                    baseStatements: Arr.map(was, (s) => s.report),
                    headStatements: Arr.map(now, (s) => s.report),
                  }
                : {}),
              allowedStandardAxioms: [...C.STANDARD_KERNEL_AXIOMS, GIFT],
            });
            coherent(result);
            const detail = JSON.stringify({ bucket, result });
            assert.strictEqual(result.accepted, !refused, detail);
            const leaf = refused && axiom === GIFT ? [] : ["Main.New::leaf"];
            const inBucket = (name: typeof bucket) =>
              bucket === name ? leaf : [];
            assert.deepStrictEqual(
              [...result.addedTheorems],
              inBucket("added"),
              detail
            );
            assert.deepStrictEqual(
              [...result.strengthenedTheorems],
              inBucket("strengthened"),
              detail
            );
            assert.deepStrictEqual(
              [...result.preservedTheorems],
              [
                ...inBucket("preserved"),
                "Main::other",
                ...(refused ? [] : ["Main::target"]),
              ],
              detail
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
