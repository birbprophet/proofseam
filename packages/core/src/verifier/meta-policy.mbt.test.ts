import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { auditReceipt } from "./lean-audit.ts";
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
} from "./olean-deps.ts";
import { toErr } from "./types.ts";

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
              if (dep === "absent") {
                const policy = policyOf(dep, "plain");
                assert.isFalse(policy.roots.has("Dep"));
                assert.isFalse(policy.metaRoots.has("Dep"));
                return;
              }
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
        axes: { suffix: COMPANIONS, fault: FAULTS },
        prop: ({ suffix, fault }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const label = `${suffix} ${fault}`;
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
                    metaRoots: new Set(["Dep"]),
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

const FORMS = ["file", "empty", "directory", "dangling"] as const;
const PLACES = ["seed", "imported"] as const;

it.effect(
  "refuses a plain module beside any companion file before staging it",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { suffix: COMPANIONS, form: FORMS, place: PLACES },
        prop: ({ suffix, form, place }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const label = `${suffix} ${form} ${place}`;
              const dir = path.join(root, "ext");
              for (const m of ["A", "B"])
                write(path.join(dir, `Dep/${m}.olean`), m);
              const staged: Array<string> = [];
              const collect = Effect.suspend(() => {
                staged.length = 0;
                return Effect.result(
                  collectOleans({
                    put: (rel) => Effect.sync(() => staged.push(rel)),
                    dirs: [dir],
                    projectDir: root,
                    roots: new Map([["Dep", undefined]]),
                    metaRoots: new Set(["Other"]),
                    seeds: ["Dep.A"],
                    inspect: (modules) =>
                      Effect.succeed(
                        Arr.map(modules, (m) =>
                          m === "Dep.A" ? ["Dep.B"] : []
                        )
                      ),
                  })
                );
              });
              const clean = yield* collect;
              assert.isTrue(Result.isSuccess(clean), label);
              if (Result.isSuccess(clean))
                assert.strictEqual(
                  reusedOleanDigest(clean.success),
                  sha(`olean:Dep.A\0${sha("A")}\nolean:Dep.B\0${sha("B")}`),
                  label
                );
              const file = path.join(
                dir,
                `Dep/${place === "seed" ? "A" : "B"}${suffix}`
              );
              if (form === "directory") fs.mkdirSync(file);
              else if (form === "dangling") fs.symlinkSync("absent", file);
              else write(file, form === "file" ? "data" : "");
              refused(
                yield* collect,
                "unaudited-import",
                /Unexpected .* companion file of plain external olean/,
                label
              );
              assert.deepStrictEqual(
                staged,
                place === "seed" ? [] : ["Dep/A.olean"],
                label
              );
            })
          ),
      });
      passed(verdict);
    }),
  TIMEOUT
);

const ROOT_KINDS = ["plain", "meta"] as const;

it.effect(
  "refuses every import path that leads from a plain root to a meta root or to Lean",
  () =>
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

it.effect(
  "compares the reused oleans of a receipt whatever it claims",
  () =>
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
    }),
  TIMEOUT
);
