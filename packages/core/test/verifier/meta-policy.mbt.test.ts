import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { auditReceipt } from "../../src/verifier/lean-audit.ts";
import {
  bindSpecHash,
  collectOleans,
  COMPANIONS,
  inspectorArg,
  metaDepRecord,
  policyDigests,
  recheckStagedOleans,
  resolveDepPolicy,
  reusedOleanDigest,
} from "../../src/verifier/olean-deps.ts";
import { toErr } from "../../src/verifier/types.ts";

const TIMEOUT = 30_000;
const sha = (text: string) => C.sha256Digest(text);
const passed = (verdict: { readonly _tag: string }) =>
  assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
const attempt = <A>(f: () => A) => Result.try({ try: f, catch: toErr("") });
const refused = (
  result: Result.Result<unknown, unknown>,
  code: V.VerifierDiagnosticCode,
  message: RegExp,
  label: string
) => {
  assert.isTrue(Result.isFailure(result), label);
  if (Result.isSuccess(result)) return;
  const error = result.failure;
  assert.isTrue(Schema.is(V.VerifierError)(error), label);
  if (!Schema.is(V.VerifierError)(error)) return;
  assert.strictEqual(error.code, code, `${label} ${error.message}`);
  assert.match(error.message, message, label);
};
const withRoot = <A, E, R>(f: (root: string) => Effect.Effect<A, E, R>) =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "meta-deps-")))
        ),
        (dir) =>
          Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
      ),
      f
    )
  );
const write = (file: string, text: string) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
};

const KINDS = ["absent", "plain", "meta"] as const;
const policyOf = (dep: (typeof KINDS)[number], other: (typeof KINDS)[number]) =>
  resolveDepPolicy({
    leanPaths: ["/ext"],
    leanDeps: Arr.flatMap(
      [
        ["Dep", dep],
        ["Other", other],
      ] as const,
      ([root, kind]) =>
        kind === "absent"
          ? []
          : [
              {
                root,
                sha256: sha(root),
                ...(kind === "meta" ? { meta: true } : {}),
              },
            ]
    ),
  });

it.effect(
  "gives every combination of plain and meta roots its own policy digest and arms the driver only for meta roots",
  () =>
    Effect.gen(function* () {
      const seen = new Map<string, string>();
      const verdict = yield* exhaustive({
        axes: { dep: KINDS, other: KINDS },
        prop: ({ dep, other }) =>
          Effect.sync(() => {
            const label = `${dep} ${other}`;
            const policy = policyOf(dep, other);
            const key = Arr.join(policyDigests(policy), " ");
            assert.isUndefined(seen.get(key), label);
            seen.set(key, label);
            const meta = [
              ...(dep === "meta" ? ["Dep"] : []),
              ...(other === "meta" ? ["Other"] : []),
            ];
            assert.sameMembers([...policy.metaRoots], meta, label);
            assert.include(
              policy.drvSrc,
              `def metaRoots : List Name := [${Arr.join(
                Arr.map(meta, (r) => `\`${r}`),
                ", "
              )}]`,
              label
            );
            assert.strictEqual(
              inspectorArg({
                metaRoots: policy.metaRoots,
                moduleName: "Dep.A",
              }),
              dep === "meta" ? "meta:Dep.A" : "Dep.A",
              label
            );
          }),
      });
      passed(verdict);
      assert.strictEqual(seen.size, 9);
      refused(
        attempt(() =>
          resolveDepPolicy({
            leanPaths: ["/ext"],
            leanDeps: [{ root: "Dep" }, { root: "Dep", meta: true }],
          })
        ),
        "invalid-input",
        /Duplicate external root/,
        "both kinds"
      );
    }),
  TIMEOUT
);

const IMPORTERS = ["Dep", "Other"] as const;
const IMPORTS = [
  "Init.Data",
  "Std.Data.HashMap",
  "Std.Net",
  "Lean",
  "Lean.Elab.Tactic",
  "Leanish",
  "Lake.Build",
  "Hidden",
] as const;

it.effect(
  "lets only modules of a meta root import Lean and unaudited Std modules",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { dep: KINDS, importer: IMPORTERS, imported: IMPORTS },
        prop: ({ dep, importer, imported }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              if (dep === "absent") return;
              const label = `${dep} ${importer} ${imported}`;
              for (const m of IMPORTERS)
                write(path.join(root, "ext", `${m}.olean`), m);
              const { roots, metaRoots } = policyOf(dep, "plain");
              const result = yield* Effect.result(
                collectOleans({
                  put: () => Effect.void,
                  dirs: [path.join(root, "ext")],
                  projectDir: root,
                  roots,
                  metaRoots,
                  seeds: ["Dep", "Other"],
                  inspect: (modules) =>
                    Effect.succeed(
                      Arr.map(modules, (m) =>
                        m === importer ? [imported] : []
                      )
                    ),
                })
              );
              const audited =
                imported === "Init.Data" || imported === "Std.Data.HashMap";
              const library =
                imported === "Std.Net" ||
                imported === "Lean" ||
                imported === "Lean.Elab.Tactic";
              if (audited || (library && dep === "meta" && importer === "Dep"))
                assert.isTrue(Result.isSuccess(result), label);
              else
                refused(
                  result,
                  "unaudited-import",
                  /Unaudited external import/,
                  label
                );
            })
          ),
      });
      passed(verdict);
    }),
  TIMEOUT
);

const FAULTS = [
  "none",
  "missing",
  "symlink",
  "directory",
  "changed",
  "staged",
  "unstaged",
] as const;

it.effect(
  "stages, pins, and rechecks every companion file and refuses any that is missing, linked, or changed",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { suffix: COMPANIONS, fault: FAULTS, meta: [true, false] },
        prop: ({ suffix, fault, meta }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const label = `${suffix} ${fault} ${String(meta)}`;
              const [dir, stage] = [
                path.join(root, "ext"),
                path.join(root, "stage"),
              ];
              const target = path.join(dir, `Dep/A${suffix}`);
              for (const ext of [".olean", ...COMPANIONS])
                write(path.join(dir, `Dep/A${ext}`), ext);
              const collect = (into: string) =>
                Effect.result(
                  collectOleans({
                    put: (rel, bytes) =>
                      Effect.sync(() => {
                        write(
                          path.join(into, rel),
                          Buffer.from(bytes).toString("utf8")
                        );
                      }),
                    dirs: [dir],
                    projectDir: root,
                    roots: new Map([["Dep", undefined]]),
                    metaRoots: new Set(meta ? ["Dep"] : []),
                    seeds: ["Dep.A"],
                    inspect: (modules) =>
                      Effect.succeed(Arr.map(modules, () => [])),
                  })
                );
              const honest = yield* collect(path.join(root, "honest"));
              if (fault === "missing" || fault === "directory")
                fs.rmSync(target);
              if (fault === "directory") fs.mkdirSync(target);
              if (fault === "symlink") {
                fs.renameSync(target, `${target}.real`);
                fs.symlinkSync(`${target}.real`, target);
              }
              if (fault === "changed") write(target, "changed");
              const result = yield* collect(stage);
              assert.isTrue(Result.isSuccess(honest), label);
              if (Result.isFailure(honest)) return;
              if (!meta) {
                assert.deepStrictEqual(
                  fs.readdirSync(path.join(stage, "Dep")),
                  ["A.olean"],
                  label
                );
                assert.strictEqual(
                  reusedOleanDigest(honest.success),
                  sha(`olean:Dep.A\0${sha(".olean")}`),
                  label
                );
                return;
              }
              if (["missing", "symlink", "directory"].includes(fault)) {
                refused(
                  result,
                  "unaudited-import",
                  /companion|not a regular file/iu,
                  label
                );
                return;
              }
              assert.isTrue(Result.isSuccess(result), label);
              if (Result.isFailure(result)) return;
              const same = fault !== "changed";
              const hash = (oleans: ReadonlyArray<V.OleanArtifact>) => [
                reusedOleanDigest(oleans),
                bindSpecHash({ digests: ["source"], oleans }),
              ];
              for (const [was, now] of Arr.zip(
                hash(honest.success),
                hash(result.success)
              ))
                assert.strictEqual(was === now, same, label);
              const staged = path.join(stage, `Dep/A${suffix}`);
              if (fault === "staged") write(staged, "changed");
              if (fault === "unstaged") fs.rmSync(staged);
              const recheck = attempt(() =>
                recheckStagedOleans({ stageDir: stage, oleans: result.success })
              );
              if (fault === "staged")
                refused(
                  recheck,
                  "spoofing",
                  /External companion changed/,
                  label
                );
              else
                assert.strictEqual(
                  Result.isSuccess(recheck),
                  fault !== "unstaged",
                  label
                );
            })
          ),
      });
      passed(verdict);
    }),
  TIMEOUT
);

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

it.effect(
  "requires one axiom row per library module and records each meta root in every claim",
  () =>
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
              return;
            }
            if (["missing", "repeated", "foreign"].includes(rows)) {
              refused(result, "spoofing", /Library provenance/, label);
              return;
            }
            if (rows === "gap" || rows === "native") {
              refused(
                result,
                "unexpected-axiom",
                /Library module .* depends on/,
                label
              );
              return;
            }
            if (rows === "gift" && !expected) {
              refused(result, "unexpected-axiom", /Dep\.gift/, label);
              return;
            }
            assert.isTrue(Result.isSuccess(result), label);
            if (Result.isFailure(result)) return;
            const own = reusedOleanDigest(OLEANS.slice(0, 2));
            assert.isTrue(
              Str.endsWith(`; reused-loc=unmeasured; meta-deps=Dep(${own})`)(
                result.success.receipt.claims[0]?.evidence ?? ""
              ),
              label
            );
            const extracted = V.extractAssumptionsFromAuditReport({
              report: result.success,
            });
            assert.isTrue(
              Result.isSuccess(extracted),
              `${label} ${JSON.stringify(extracted)}`
            );
          }),
      });
      passed(verdict);
    }),
  TIMEOUT
);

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

it.effect(
  "reports every added, changed, renamed, or relabelled meta dependency as an altered dependency",
  () =>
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
    }),
  TIMEOUT
);
