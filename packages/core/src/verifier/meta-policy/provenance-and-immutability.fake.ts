import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { auditReceipt } from "../lean-audit.ts";
import {
  collectOleans,
  metaDepRecord,
  resolveDepPolicy,
  reusedOleanDigest,
} from "../olean-deps.ts";
import {
  attempt,
  metaPolicyOps,
  passed,
  sha,
  withRoot,
} from "./fixtures.fake.ts";

const { refused, write } = metaPolicyOps;

const ROOT_KINDS = ["plain", "meta"] as const;

export const runPlainToMetaGraph = () =>
  Effect.gen(function* () {
    const seen = new Set<boolean>();
    const verdict = yield* exhaustive({
      axes: {
        first: ROOT_KINDS,
        second: ROOT_KINDS,
        third: ROOT_KINDS,
        end: ["Init", "Lean"] as const,
        direct: [false, true],
      },
      prop: ({ first, second, third, end, direct }) =>
        withRoot((root) =>
          Effect.gen(function* () {
            const label = JSON.stringify({
              first,
              second,
              third,
              end,
              direct,
            });
            const kinds = { A: first, B: second, C: third };
            const graph = new Map<string, ReadonlyArray<string>>([
              ["A", direct ? ["B", "C"] : ["B"]],
              ["B", ["C"]],
              ["C", [end]],
            ]);
            const dir = path.join(root, "ext");
            for (const m of ["A", "B", "C"])
              write(path.join(dir, `${m}.olean`), m);
            const { roots, metaRoots } = resolveDepPolicy({
              leanPaths: [dir],
              leanDeps: Arr.map(["A", "B", "C"] as const, (name) => ({
                root: name,
                meta: kinds[name] === "meta",
              })),
            });
            const result = yield* Effect.result(
              collectOleans({
                put: () => Effect.void,
                dirs: [dir],
                projectDir: root,
                roots,
                metaRoots,
                seeds: ["A"],
                inspect: (modules) =>
                  Effect.succeed(Arr.map(modules, (m) => graph.get(m) ?? [])),
              })
            );
            const plainThenMeta =
              (first === "plain" && second === "meta") ||
              (second === "plain" && third === "meta") ||
              (direct && first === "plain" && third === "meta");
            const allowed =
              !plainThenMeta && (end === "Init" || third === "meta");
            seen.add(allowed);
            if (allowed) assert.isTrue(Result.isSuccess(result), label);
            else
              refused(
                result,
                "unaudited-import",
                /Plain external module|Unaudited external import: Lean/,
                label
              );
          })
        ),
    });
    passed(verdict);
    assert.strictEqual(seen.size, 2);
  });

const OLEANS = [
  { moduleName: "Dep", sha256: sha("dep") },
  { moduleName: "Dep.A", sha256: sha("a") },
  { moduleName: "Other", sha256: sha("other") },
] as const;
const ROWS = {
  full: ["Dep:", "Dep.A:propext,Quot.sound"],
  missing: ["Dep:"],
  repeated: ["Dep:", "Dep:"],
  foreign: ["Dep:", "Other:"],
  gap: ["Dep:sorryAx", "Dep.A:"],
  native: ["Dep:", "Dep.A:Lean.ofReduceBool"],
  gift: ["Dep:Dep.gift", "Dep.A:"],
} as const;
const ROW_KEYS = [
  "full",
  "missing",
  "repeated",
  "foreign",
  "gap",
  "native",
  "gift",
] as const satisfies ReadonlyArray<keyof typeof ROWS>;

export const runLibraryAxiomRows = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        rows: ROW_KEYS,
        expected: [false, true],
        toolchain: ["Lean.Elab", "Std.Net", "Lake.Build"] as const,
        meta: [false, true],
      },
      prop: ({ rows, expected, toolchain, meta }) =>
        Effect.sync(() => {
          const label = JSON.stringify({ rows, expected, toolchain, meta });
          const metaDeps = metaDepRecord({
            metaRoots: new Set(meta ? ["Dep", "Unloaded"] : []),
            oleans: OLEANS,
          });
          const out = Arr.join(
            [
              `n:${V.KERNEL_PIN.startMarker}`,
              ...Arr.map(OLEANS, (o) => `n:MOD:${o.moduleName}`),
              `n:MOD:${toolchain}`,
              "n:MOD:Main",
              ...(meta ? Arr.map(ROWS[rows], (r) => `n:META:${r}`) : []),
              "n:ROW:Main:theorem:1:0:'Main.ok':'Main.ok'::::",
              "n:PREM:Main.ok:[]",
              "n:VAC:Main.ok:0:unconditioned::universal:0:0",
              "n:END",
              "",
            ],
            "\n"
          );
          const result = attempt(() =>
            auditReceipt({
              req: {
                moduleName: "Main",
                specHash: "unpinned",
                sourcePath: "Main.lean",
              },
              sc: {
                closure: [...Arr.map(OLEANS, (o) => o.moduleName), "Main"],
                waves: [],
                files: [],
                specHash: sha("spec"),
                stdRoot: false,
                digests: [],
                externals: [],
              },
              build: { tcbLoc: 1, meta: new Map(), auxSet: new Set() },
              cfg: {
                projectDir: "/p",
                workspaceDir: "/p",
                expectedAxioms: expected ? ["Dep.gift"] : [],
              },
              strictInternal: true,
              tags: [out, "n", "bwrap", "systemd"],
              budgetLoc: 2_200,
              oleans: OLEANS,
              metaDeps,
            })
          );
          if (toolchain === "Lake.Build" || !meta) {
            refused(result, "unaudited-import", /Unaudited olean/, label);
          } else if (["missing", "repeated", "foreign"].includes(rows)) {
            refused(result, "spoofing", /Library provenance/, label);
          } else if (rows === "gap" || rows === "native") {
            refused(
              result,
              "unexpected-axiom",
              /Library module .* depends on/,
              label
            );
          } else if (rows === "gift" && !expected) {
            refused(result, "unexpected-axiom", /Dep\.gift/, label);
          } else {
            assert(Result.isSuccess(result), label);
            const own = reusedOleanDigest(OLEANS.slice(0, 2));
            assert.isTrue(
              Str.endsWith(`; reused-loc=unmeasured; meta-deps=Dep(${own})`)(
                result.success.receipt.claims[0]?.evidence ?? ""
              ),
              label
            );
            assert.deepStrictEqual(
              result.success.receipt.reusedOleans,
              {
                modules: 3,
                sha256: reusedOleanDigest(OLEANS),
                metaRoots: [{ root: "Dep", sha256: own }],
              },
              label
            );
            const extracted = V.extractAssumptionsFromAuditReport({
              report: result.success,
            });
            assert.isTrue(
              Result.isSuccess(extracted),
              `${label} ${JSON.stringify(extracted)}`
            );
          }
        }),
    });
    passed(verdict);
  });

const reused = (seed: string) =>
  `; reused-oleans=1(${sha(seed)}); reused-loc=unmeasured`;
const RECORDS = {
  none: "",
  plain: reused("a"),
  meta: `${reused("a")}; meta-deps=Dep(${sha("a")})`,
  changed: `${reused("b")}; meta-deps=Dep(${sha("b")})`,
  renamed: `${reused("a")}; meta-deps=Other(${sha("a")})`,
  added: `${reused("a")}; meta-deps=Dep(${sha("a")}),Other(${sha("b")})`,
} as const;
const RECORD_KEYS = [
  "none",
  "plain",
  "meta",
  "changed",
  "renamed",
  "added",
] as const satisfies ReadonlyArray<keyof typeof RECORDS>;
const receiptOf = (
  label: string,
  record: string,
  moduleName = "Main"
): C.VerificationReceipt => ({
  moduleName,
  specHash: sha(label),
  backend: "lean4",
  toolchain: V.KERNEL_PIN.toolchain,
  tcbLoc: 10,
  deBruijnBudgetLoc: 2_200,
  policy: C.DEFAULT_VERIFICATION_POLICY,
  theoremCount: 1,
  claims: [
    {
      name: `${moduleName}.own`,
      status: "proven",
      evidence: `lean4 kernel: axiom-free proof; mem=systemd; sandbox=bwrap${record}`,
    },
  ],
  mode: "strict",
});
const codes = (verdict: V.StatementImmutabilityVerdict) =>
  Arr.dedupe(
    Arr.sort(
      Arr.map(verdict.violations, (v) => v.code),
      Order.String
    )
  );

export const runMetaDependencyAltered = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: { base: RECORD_KEYS, head: RECORD_KEYS },
      prop: ({ base, head }) =>
        Effect.sync(() => {
          const label = `${base} -> ${head}`;
          const same = V.compareStatementImmutability({
            baseReceipt: receiptOf("same", RECORDS[base]),
            headReceipt: receiptOf("same", RECORDS[head]),
          });
          assert.strictEqual(
            codes(same).includes("dependency-altered"),
            base !== head,
            `${label} ${JSON.stringify(same)}`
          );
          assert.strictEqual(same.accepted, base === head, label);
          const kept = receiptOf("kept", RECORDS[base]);
          const added = V.compareStatementImmutability({
            baseReceipt: [kept],
            headReceipt: [kept, receiptOf("new", RECORDS[head], "New")],
          });
          assert.strictEqual(
            codes(added).includes("dependency-altered"),
            head !== "none" && base !== head,
            `added ${label} ${JSON.stringify(added)}`
          );
        }),
    });
    passed(verdict);
    const malformed = yield* exhaustive({
      axes: {
        record: [
          `; meta-deps=Dep(${sha("a")})`,
          `${reused("a")}; meta-deps=`,
          `${reused("a")}; meta-deps=Dep`,
          `${RECORDS.meta}; meta-deps=Other(${sha("b")})`,
        ] as const,
      },
      prop: ({ record }) =>
        Effect.sync(() => {
          const receipt = receiptOf("same", record);
          const result = V.compareStatementImmutability({
            baseReceipt: receipt,
            headReceipt: receipt,
          });
          assert.isFalse(result.accepted, record);
        }),
    });
    passed(malformed);
  });

const REUSES = {
  none: undefined,
  plain: { modules: 1, sha256: sha("a"), metaRoots: [] },
  meta: {
    modules: 1,
    sha256: sha("a"),
    metaRoots: [{ root: "Dep", sha256: sha("a") }],
  },
  changed: {
    modules: 1,
    sha256: sha("b"),
    metaRoots: [{ root: "Dep", sha256: sha("b") }],
  },
} as const satisfies Record<string, C.ReusedOleans | undefined>;
const REUSE_KEYS = [
  "none",
  "plain",
  "meta",
  "changed",
] as const satisfies ReadonlyArray<keyof typeof REUSES>;
const SHAPES = ["definitions", "axiom", "theorem", "legacy"] as const;

export const runReusedOleansComparison = () =>
  Effect.gen(function* () {
    const shaped = (
      shape: (typeof SHAPES)[number],
      reuse: (typeof REUSE_KEYS)[number]
    ): C.VerificationReceipt => {
      const base = receiptOf("same", RECORDS[reuse]);
      const reusedOleans = REUSES[reuse];
      const carried =
        reusedOleans === undefined || shape === "legacy"
          ? base
          : { ...base, reusedOleans };
      if (shape === "theorem" || shape === "legacy") return carried;
      return {
        ...carried,
        theoremCount: 0,
        claims:
          shape === "axiom"
            ? [
                {
                  name: "Main.gift",
                  status: "assumed",
                  evidence: "expected axiom",
                },
              ]
            : [],
      };
    };
    const verdict = yield* exhaustive({
      axes: { shape: SHAPES, base: REUSE_KEYS, head: REUSE_KEYS },
      prop: ({ shape, base, head }) =>
        Effect.sync(() => {
          const label = `${shape} ${base} -> ${head}`;
          const result = V.compareStatementImmutability({
            baseReceipt: shaped(shape, base),
            headReceipt: shaped(shape === "legacy" ? "theorem" : shape, head),
          });
          assert.strictEqual(
            codes(result).includes("dependency-altered"),
            base !== head,
            `${label} ${JSON.stringify(result)}`
          );
          const lying = {
            ...shaped("theorem", base),
            ...(REUSES[head] === undefined
              ? {}
              : { reusedOleans: REUSES[head] }),
          };
          assert.strictEqual(
            codes(
              V.compareStatementImmutability({
                baseReceipt: lying,
                headReceipt: lying,
              })
            ).includes("dependency-altered"),
            base !== head && head !== "none",
            `lying ${label}`
          );
        }),
    });
    passed(verdict);
  });
