import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";

const TIMEOUT = 30_000;
const TOOLCHAIN = "leanprover/lean4:v4.36.0";
const BUDGETS = [1_000, 1_500, 2_200, 5_000] as const;
const REUSE = [
  "",
  `; reused-oleans=2(${C.sha256Digest("a")}); reused-loc=unmeasured`,
  `; reused-oleans=2(${C.sha256Digest("b")}); reused-loc=unmeasured`,
] as const;
const FORBIDS = [[], ["Seam.a"], ["Seam.b"], ["Seam.a", "Seam.b"]] as const;
const PREMISES = Arr.map(["0 < n", "n < 9"], (statement, i) => ({
  binder: `h${String(i)}`,
  statement,
  digest: C.sha256Digest(statement),
}));
const PREMISE_SETS = [undefined, [], [0], [1], [0, 1], [1, 0]] as const;
const IMPORTS = ["full", "omitted", "altered", "forged", "redefined"] as const;

interface Side {
  readonly budget: number;
  readonly reuse: number;
  readonly mixed: boolean;
  readonly forbid: number;
  readonly premises: number;
  readonly imports: (typeof IMPORTS)[number];
}

const sortUnique = (xs: ReadonlyArray<string>) =>
  Arr.dedupe(Arr.sort(xs, Order.String));
const codesOf = (verdict: V.StatementImmutabilityVerdict) =>
  sortUnique(Arr.map(verdict.violations, (v) => v.code));

const evidenceOf = (input: {
  readonly premises: ReadonlyArray<C.SurvivingPremise> | undefined;
  readonly reuse: string;
}) =>
  Arr.join(
    [
      "lean4 kernel: axiom-free proof",
      ...(input.premises === undefined
        ? []
        : [C.premisesEvidence(input.premises)]),
      `mem=systemd; sandbox=bwrap${input.reuse}`,
    ],
    "; "
  );

const premisesOf = (side: Pick<Side, "premises">) => {
  const picked = PREMISE_SETS[side.premises];
  return picked === undefined
    ? undefined
    : Arr.flatMap(picked, (i) => Arr.take(Arr.drop(PREMISES, i), 1));
};

const receiptOf = (
  label: string,
  side: Side,
  moduleName = "Main"
): C.VerificationReceipt => {
  const premises = premisesOf(side);
  const forbids = FORBIDS[side.forbid] ?? [];
  const claim = (name: string, reuse: number): C.SurfaceClaim => ({
    name,
    status: "proven",
    evidence: evidenceOf({ premises, reuse: REUSE[reuse] ?? "" }),
    ...(premises === undefined ? {} : { premises }),
  });
  const claims = [
    claim(`${moduleName}.own`, side.reuse),
    claim("Dep.used", side.mixed ? (side.reuse + 1) % 3 : side.reuse),
  ];
  const hypothesisCount = premises?.length ?? 0;
  return {
    moduleName,
    specHash: C.sha256Digest(label),
    backend: "lean4",
    toolchain: TOOLCHAIN,
    tcbLoc: 10,
    deBruijnBudgetLoc: side.budget,
    policy: C.makeVerificationPolicy({
      ...C.DEFAULT_VERIFICATION_POLICY,
      maxTcbLoc: side.budget,
    }),
    theoremCount: 2,
    claims,
    ...(hypothesisCount === 0
      ? {}
      : {
          vacuity: Arr.map(claims, ({ name }) => ({
            name,
            status: "unwitnessed" as const,
            hypothesisCount,
          })),
        }),
    mode: "strict",
    ...(forbids.length === 0 ? {} : { forbiddenDecls: forbids }),
  };
};

const theoremOf = (
  name: string,
  module: string,
  rawType: string
): V.InspectedTheoremStatement => ({
  name,
  module,
  levelParams: [],
  elaboratedType: rawType,
  rawType,
  statementHash: V.computeStatementHash({ name, levelParams: [], rawType }),
  transitiveClosureHash: C.sha256Digest(`${name} ${rawType}`),
  axioms: [],
  directReferences: [],
  closureNames: [],
});

const reportOf = (label: string, side: Side): V.StatementInspectReport => {
  const body = {
    moduleName: "Main",
    specHash: C.sha256Digest(label),
    toolchain: TOOLCHAIN,
    theorems: [theoremOf("Main.own", "Main", "C(True,[])")],
    closure: [
      {
        name: "Dep.limit",
        module: "Dep",
        kind: "def",
        levelParams: [],
        elaboratedType: "Nat",
        rawType: "C(Nat,[])",
        elaboratedValue: "limit",
        rawValue: side.imports === "redefined" ? "N9" : "N5",
        axioms: [],
        references: [],
      } as const,
    ],
  };
  const imported = {
    ...theoremOf(
      "Dep.used",
      "Dep",
      side.imports === "altered" ? "C(False,[])" : "C(True,[])"
    ),
    directReferences: ["Dep.limit"],
    closureNames: ["Dep.limit"],
  };
  const importedTheorems =
    side.imports === "omitted" ? {} : { importedTheorems: [imported] as const };
  return {
    ...body,
    ...importedTheorems,
    schemaVersion: V.STATEMENT_INSPECT_SCHEMA_VERSION,
    backend: "lean4",
    zeroCache: true,
    cacheBypassed: true,
    cacheHits: 0,
    sandbox: "bwrap",
    memGuard: "systemd",
    reportDigest: V.computeStatementReportDigest(
      side.imports === "forged"
        ? { ...body, importedTheorems: [{ ...imported, module: "Main" }] }
        : { ...body, ...importedTheorems }
    ),
  };
};

const blankReport = (
  label: string,
  limit?: string
): V.StatementInspectReport => {
  const body = {
    moduleName: "Main",
    specHash: C.sha256Digest(label),
    toolchain: TOOLCHAIN,
    theorems: [],
    closure:
      limit === undefined
        ? []
        : [
            {
              name: "Main.gift",
              module: "Main",
              kind: "axiom",
              levelParams: [],
              elaboratedType: limit,
              rawType: `C(${limit},[])`,
              elaboratedValue: null,
              rawValue: null,
              axioms: ["Main.gift"],
              references: [],
            } as const,
          ],
  };
  return {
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
};

const expectedCodes = (base: Side, head: Side) => {
  const codes: Array<V.StatementImmutabilityViolationCode> = [];
  if (head.budget > base.budget) codes.push("budget-raised");
  if (head.mixed || base.mixed || head.reuse !== base.reuse)
    codes.push("dependency-altered");
  const kept: ReadonlyArray<string> = FORBIDS[head.forbid] ?? [];
  if (Arr.some(FORBIDS[base.forbid] ?? [], (name) => !kept.includes(name)))
    codes.push("forbid-dropped");
  const [before, after] = [premisesOf(base), premisesOf(head)];
  if (
    before !== undefined &&
    (after === undefined ||
      Arr.some(after, (p) => !Arr.some(before, (q) => q.digest === p.digest)))
  )
    codes.push("premise-altered");
  if (base.imports === "forged" || head.imports === "forged")
    codes.push("invalid-receipt");
  if (base.imports === "omitted")
    codes.push("unmatched-receipt", "statement-altered");
  else if (head.imports === "omitted")
    codes.push("theorem-deleted", "statement-altered");
  else if ((base.imports === "altered") !== (head.imports === "altered"))
    codes.push("statement-altered");
  else if ((base.imports === "redefined") !== (head.imports === "redefined"))
    codes.push("closure-altered", "statement-altered");
  return sortUnique(codes);
};

it.effect(
  "refuses every malformed dependency record and forbidden names claimed as evidence on either side",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { segment: SEGMENT_KEYS, side: ["base", "head"] as const },
        prop: ({ segment, side }) =>
          Effect.sync(() => {
            const receipt = (text: string): C.VerificationReceipt => ({
              moduleName: "Main",
              specHash: C.sha256Digest("spec"),
              backend: "lean4",
              toolchain: TOOLCHAIN,
              tcbLoc: 1,
              deBruijnBudgetLoc: 2_200,
              policy: C.DEFAULT_VERIFICATION_POLICY,
              theoremCount: 1,
              claims: [
                {
                  name: "Main.own",
                  status: "proven",
                  evidence: `lean4 kernel: axiom-free proof; mem=systemd; sandbox=bwrap; ${text}`,
                },
              ],
            });
            const wellFormed = segment === "whole";
            const altered = receipt(SEGMENTS[segment]);
            const other = receipt(SEGMENTS.whole);
            const result = V.compareStatementImmutability(
              side === "base"
                ? { baseReceipt: altered, headReceipt: other }
                : { baseReceipt: other, headReceipt: altered }
            );
            assert.strictEqual(result.accepted, wellFormed, segment);
            if (!wellFormed)
              assert.include(
                codesOf(result),
                side === "base" ? "invalid-receipt" : "forbidden-gap",
                segment
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "holds an added module to the largest base budget and to recorded olean sets",
  () =>
    Effect.gen(function* () {
      const quiet = {
        mixed: false,
        forbid: 0,
        premises: 0,
        imports: "full",
      } as const;
      const verdict = yield* exhaustive({
        axes: {
          first: BUDGETS,
          second: BUDGETS,
          added: BUDGETS,
          baseReuse: [0, 1, 2] as const,
          addedReuse: [0, 1, 2] as const,
          mixed: [false, true] as const,
        },
        prop: ({ first, second, added, baseReuse, addedReuse, mixed }) =>
          Effect.sync(() => {
            const kept = [
              receiptOf("a", { ...quiet, budget: first, reuse: 0 }, "A"),
              receiptOf(
                "b",
                { ...quiet, budget: second, reuse: baseReuse },
                "B"
              ),
            ];
            const extra = receiptOf(
              "c",
              { ...quiet, budget: added, reuse: addedReuse, mixed },
              "C"
            );
            const result = V.compareStatementImmutability({
              baseReceipt: kept,
              headReceipt: [...kept, extra],
            });
            assert.deepStrictEqual(
              codesOf(result),
              sortUnique([
                ...(added > Math.max(first, second) ? ["budget-raised"] : []),
                ...(mixed || (addedReuse !== 0 && addedReuse !== baseReuse)
                  ? ["dependency-altered"]
                  : []),
              ]),
              JSON.stringify(result)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "states imported theorems apart from the module's own and refuses rows from any other module",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x243_007,
        runs: 1_500,
        gen: (t) => ({
          includeImports: t.int(0, 3) > 0,
          modules: Arr.map(Arr.take(["a", "b", "c"], t.int(0, 3)), () =>
            t.int(0, 9) === 0 ? "Other" : (t.pick(MODULES) ?? "Main")
          ),
        }),
        prop: ({ includeImports, modules }) =>
          Effect.sync(() => {
            const rows = Arr.map(
              modules,
              (module, i) =>
                `n:THM:${JSON.stringify({
                  name: `T.t${String(i)}`,
                  module,
                  levelParams: [],
                  elaboratedType: "True",
                  rawType: "C(True,[])",
                  axioms: [],
                  directReferences: [],
                })}`
            );
            const parsed = V.parseStatementInspectorOutput({
              output: `${Arr.join(
                [
                  "n:START:v",
                  "n:MOD:Dep.Base",
                  "n:MOD:Dep",
                  "n:MOD:Main",
                  ...rows,
                  "n:END",
                ],
                "\n"
              )}\n`,
              nonce: "n",
              expectedVersion: "v",
              toolchain: TOOLCHAIN,
              moduleName: "Main",
              specHash: C.sha256Digest("spec"),
              closureModules: ["Dep.Base", "Dep", "Main"],
              stdAllowedPrefixes: [],
              includeImports,
              sandbox: "bwrap",
              memGuard: "systemd",
            });
            const label = JSON.stringify({ includeImports, modules, parsed });
            const foreign = Arr.some(
              modules,
              (m) => m === "Other" || (m !== "Main" && !includeImports)
            );
            const [code = "stated"] = [
              ...(foreign ? ["spoofing"] : []),
              ...(modules.length === 0 ? ["missing-theorem"] : []),
            ];
            seen.add(code);
            if (Result.isFailure(parsed)) {
              assert.strictEqual(parsed.failure.code, code, label);
              return;
            }
            assert.strictEqual(code, "stated", label);
            const report = parsed.success;
            const split = (own: boolean) =>
              Arr.filter(
                Arr.map(modules, (m, i) => `${m} T.t${String(i)}`),
                (name) => Str.startsWith("Main ")(name) === own
              );
            const names = (
              theorems: ReadonlyArray<V.InspectedTheoremStatement> | undefined
            ) => Arr.map(theorems ?? [], (t) => `${t.module} ${t.name}`);
            assert.deepStrictEqual(names(report.theorems), split(true), label);
            assert.deepStrictEqual(
              names(report.importedTheorems),
              split(false),
              label
            );
            assert.strictEqual(
              "importedTheorems" in report,
              split(false).length > 0,
              label
            );
            const { importedTheorems: _, ...own } = report;
            assert.strictEqual(
              report.reportDigest === V.computeStatementReportDigest(own),
              split(false).length === 0,
              label
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], ["stated", "spoofing", "missing-theorem"]);
    }),
  TIMEOUT
);

const MODULES = ["Main", "Dep", "Dep.Base", "Other"] as const;

it.effect(
  "reports exactly the raised budgets, altered dependencies, dropped forbids, gained premises, and uncovered imports",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x243_002,
        runs: 4_000,
        gen: (t) => {
          const calm = t.int(0, 2) > 0;
          const side = (): Side => ({
            budget: t.pick(BUDGETS) ?? 2_200,
            reuse: t.int(0, REUSE.length - 1),
            mixed: t.int(0, 7) === 0,
            forbid: t.int(0, FORBIDS.length - 1),
            premises: t.int(0, PREMISE_SETS.length - 1),
            imports: t.int(0, 1) === 0 ? "full" : (t.pick(IMPORTS) ?? "full"),
          });
          const [base, other] = [side(), side()];
          const change = t.pick([
            "budget",
            "reuse",
            "mixed",
            "forbid",
            "premises",
            "imports",
          ] as const);
          return {
            base,
            head:
              calm && change !== undefined
                ? { ...base, [change]: other[change] }
                : other,
          };
        },
        prop: ({ base, head }) =>
          Effect.sync(() => {
            const result = V.compareStatementImmutability({
              baseReceipt: receiptOf("base", base),
              headReceipt: receiptOf("head", head),
              baseStatements: reportOf("base", base),
              headStatements: reportOf("head", head),
            });
            const expected = expectedCodes(base, head);
            const label = JSON.stringify({ base, head, result });
            assert.deepStrictEqual(codesOf(result), expected, label);
            assert.strictEqual(result.accepted, expected.length === 0, label);
            seen.add(expected.length === 0 ? "accepted" : "");
            if (expected.includes("closure-altered")) seen.add("redefined");
            if (expected.length === 1) seen.add(expected[0] ?? "");
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const code of [
        "accepted",
        "budget-raised",
        "dependency-altered",
        "forbid-dropped",
        "premise-altered",
        "statement-altered",
        "invalid-receipt",
        "redefined",
      ])
        assert.isTrue(seen.has(code), code);
    }),
  TIMEOUT
);

const REUSED = "reused-oleans=2";
const LOC = "reused-loc=unmeasured";
const DIGEST = C.sha256Digest("a");
const SEGMENTS = {
  whole: `${REUSED}(${DIGEST}); ${LOC}`,
  zeroModules: `reused-oleans=0(${DIGEST}); ${LOC}`,
  noDigest: `${REUSED}; ${LOC}`,
  shortDigest: `${REUSED}(sha256:ab); ${LOC}`,
  trailing: `${REUSED}(${DIGEST})x; ${LOC}`,
  noLoc: `${REUSED}(${DIGEST})`,
  measured: `${REUSED}(${DIGEST}); reused-loc=0`,
  locOnly: LOC,
  reversed: `${LOC}; ${REUSED}(${DIGEST})`,
  twice: `${REUSED}(${DIGEST}); ${LOC}; ${REUSED}(${DIGEST}); ${LOC}`,
  forbidsClaimed: "forbidden-decls=Seam.a",
} as const;
const SEGMENT_KEYS = [
  "whole",
  "zeroModules",
  "noDigest",
  "shortDigest",
  "trailing",
  "noLoc",
  "measured",
  "locOnly",
  "reversed",
  "twice",
  "forbidsClaimed",
] as const satisfies ReadonlyArray<keyof typeof SEGMENTS>;

it.effect(
  "refuses every changed spec hash and every report without theorems when the base claims no theorem, and never lets it trust more",
  () =>
    Effect.gen(function* () {
      const gift: C.SurfaceClaim = {
        name: "Main.gift",
        status: "assumed",
        evidence: "expected axiom",
      };
      const verdict = yield* exhaustive({
        axes: {
          axiom: [false, true] as const,
          reuse: [0, 1, 2] as const,
          budget: BUDGETS,
          before: [0, 1, 2, 3] as const,
          after: [0, 1, 2, 3] as const,
          changed: [false, true] as const,
          reports: ["none", "blank", "retyped", "stating"] as const,
        },
        prop: ({ axiom, reuse, budget, before, after, changed, reports }) =>
          Effect.sync(() => {
            const assumed = axiom ? [gift] : [];
            const side = {
              reuse,
              budget: 2_200,
              mixed: false,
              forbid: after,
              premises: 2,
              imports: "full",
            } as const;
            const headLabel = changed ? "head" : "base";
            const head = receiptOf(headLabel, side);
            const statements = {
              none: {},
              blank: {
                baseStatements: blankReport("base"),
                headStatements: reportOf(headLabel, side),
              },
              retyped: {
                baseStatements: blankReport("base", "True"),
                headStatements: blankReport(headLabel, "False"),
              },
              stating: {
                baseStatements: reportOf("base", side),
                headStatements: reportOf(headLabel, side),
              },
            }[reports];
            const result = V.compareStatementImmutability({
              baseReceipt: {
                ...receiptOf("base", { ...side, budget, forbid: before }),
                vacuity: [],
                theoremCount: 0,
                claims: assumed,
              },
              headReceipt: { ...head, claims: [...assumed, ...head.claims] },
              ...statements,
            });
            assert.deepStrictEqual(
              codesOf(result),
              sortUnique([
                ...(budget < 2_200 ? ["budget-raised"] : []),
                ...(reuse === 0 ? [] : ["dependency-altered"]),
                ...(Arr.every(FORBIDS[before], (name) =>
                  Arr.some(FORBIDS[after], (kept) => kept === name)
                )
                  ? []
                  : ["forbid-dropped"]),
                ...(changed ? ["statement-altered"] : []),
                ...{
                  none: [],
                  blank: ["invalid-receipt"],
                  retyped: ["invalid-receipt", "unmatched-receipt"],
                  stating: ["unmatched-receipt"],
                }[reports],
              ]),
              JSON.stringify(result)
            );
            assert.strictEqual(
              Arr.some(
                result.violations,
                (v) =>
                  v.code === "statement-altered" && v.theoremName === undefined
              ),
              changed,
              JSON.stringify(result)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
