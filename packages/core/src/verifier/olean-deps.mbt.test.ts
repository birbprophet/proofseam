import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { auditReceipt, parseBuildOutput, scanClosure } from "./lean-audit.ts";
import {
  bindSpecHash,
  checkRootPins,
  collectOleans,
  locateRoot,
  oleanImportInspector,
  parseOleanImports,
  readExternalOlean,
  recheckStagedOleans,
  replaceOnce,
  resolveDepPolicy,
  resolveSearchDirs,
  reusedOleanDigest,
} from "./olean-deps.ts";
import { toErr } from "./types.ts";

const TIMEOUT = 60_000;
const sha = (text: string) => C.sha256Digest(text);
const attempt = <A>(f: () => A) => Result.try({ try: f, catch: toErr("") });
const assertRefused = (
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
  assert.strictEqual(error.code, code, label);
  assert.match(error.message, message, label);
};
const withRoot = <A, E, R>(f: (root: string) => Effect.Effect<A, E, R>) =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "olean-deps-")))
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
const passed = (verdict: { readonly _tag: string }) =>
  assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

const BUDGETS = [
  undefined,
  1,
  2199,
  2200,
  2201,
  50_000,
  Number.MAX_SAFE_INTEGER,
  0,
  -1,
  1.5,
  Number.NaN,
  Number.POSITIVE_INFINITY,
  Number.MAX_SAFE_INTEGER + 1,
] as const;

it.effect(
  "admits only positive safe integer budgets and enforces the configured one everywhere",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { index: Arr.range(0, BUDGETS.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const maxTcbLoc = BUDGETS[index];
            const label = String(maxTcbLoc);
            const result = attempt(() => resolveDepPolicy({ maxTcbLoc }));
            const valid =
              maxTcbLoc === undefined ||
              (Number.isSafeInteger(maxTcbLoc) && maxTcbLoc > 0);
            if (!valid) {
              assertRefused(result, "invalid-input", /maxTcbLoc/, label);
            } else {
              assert(Result.isSuccess(result), label);
              const { budgetLoc, drvSrc } = result.success;
              assert.strictEqual(budgetLoc, maxTcbLoc ?? 2200, label);
              assert.include(
                drvSrc,
                `st.1.size > ${String(budgetLoc)} then die`,
                label
              );
              assert.strictEqual(
                drvSrc === V.DRV_SRC,
                budgetLoc === 2200,
                label
              );
              const measured = (loc: number) =>
                attempt(() =>
                  parseBuildOutput({
                    out: `n:MODLOC:M:${String(loc)}::\nn:DRV:${V.KERNEL_VERSION}:${String(loc)}\n`,
                    nonce: "n",
                    expectedMods: 1,
                    budgetLoc,
                  })
                );
              assert.isTrue(Result.isSuccess(measured(budgetLoc)), label);
              if (budgetLoc < 100_000)
                assertRefused(
                  measured(budgetLoc + 1),
                  "budget-exceeded",
                  /exceeds budget/,
                  label
                );
            }
          }),
      });
      passed(verdict);
    }),
  TIMEOUT
);

const DEP_ROOTS = ["Dep", "Other", "Aeneas", "Std", "Lean", "Bad.Root", "1x"];
const PINS = [undefined, sha("a"), "sha256:zz"] as const;

it.effect(
  "accepts exactly the well-formed external dependency policies",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x218_001,
        runs: 600,
        gen: (t) => ({
          deps: Arr.makeBy(t.int(1, 3), () => ({
            root: t.pick(DEP_ROOTS) ?? "Dep",
            pin: t.int(0, 2),
          })).slice(t.int(0, 1)),
          leanPath: t.int(0, 1) === 1,
          reuse: t.pick([undefined, false, true]),
          oleanDir: t.int(0, 1) === 1,
        }),
        prop: ({ deps, leanPath, reuse, oleanDir }) =>
          Effect.sync(() => {
            const names = Arr.map(deps, (d) => d.root);
            const faults = [
              (reuse === true) !== oleanDir,
              deps.length > 0 && !leanPath && !oleanDir,
              Arr.some(
                names,
                (n) => n !== "Dep" && n !== "Other" && n !== "Aeneas"
              ),
              Arr.dedupe(names).length !== names.length,
              Arr.some(deps, (d) => d.pin === 2),
            ];
            const result = attempt(() =>
              resolveDepPolicy({
                leanPaths: leanPath ? ["/a"] : undefined,
                reuseOleans: reuse,
                oleanDir: oleanDir ? "/b" : undefined,
                leanDeps: Arr.map(deps, (d) => ({
                  root: d.root,
                  sha256: PINS[d.pin],
                })),
              })
            );
            const label = JSON.stringify({ deps, leanPath, reuse, oleanDir });
            const valid = !Arr.some(faults, (f) => f);
            for (const [i, fault] of faults.entries())
              if (fault && Arr.filter(faults, (f) => f).length === 1)
                seen.add(String(i));
            if (valid) seen.add("valid");
            assert.strictEqual(Result.isSuccess(result), valid, label);
            if (Result.isFailure(result)) {
              assertRefused(result, "invalid-input", /./, label);
            } else {
              const { roots, drvSrc, searchDirs } = result.success;
              assert.deepStrictEqual(searchDirs, [
                ...(leanPath ? ["/a"] : []),
                ...(oleanDir ? ["/b"] : []),
              ]);
              assert.sameMembers([...roots.keys()], names, label);
              for (const d of deps)
                assert.strictEqual(roots.get(d.root), PINS[d.pin], label);
              const added = Arr.filter(names, (n) => n !== "Aeneas");
              assert.strictEqual(
                drvSrc === V.DRV_SRC,
                added.length === 0,
                label
              );
              for (const n of added)
                assert.match(drvSrc, new RegExp(`\\+\\+ \\[[^\\]]*\`${n}\\b`));
            }
          }),
      });
      passed(verdict);
      assert.sameMembers([...seen], ["0", "1", "2", "3", "4", "valid"]);
      for (const source of ["", "xx"])
        assertRefused(
          attempt(() => replaceOnce({ source, find: "x", replace: "y" })),
          "process-failed",
          /anchor drifted/,
          source
        );
      assert.include(oleanImportInspector(), "def main (args : List String)");
    }),
  TIMEOUT
);

const DIR_FAULTS = {
  intact: { make: (d: string) => [d], refusal: undefined },
  missing: { make: (d: string) => [`${d}-gone`], refusal: /does not exist/ },
  relative: { make: () => ["ext"], refusal: /must be absolute/ },
  file: {
    make: (d: string) => {
      write(`${d}-file`, "");
      return [`${d}-file`];
    },
    refusal: /not a directory/,
  },
  symlink: {
    make: (d: string) => {
      fs.symlinkSync(d, `${d}-link`);
      return [`${d}-link`];
    },
    refusal: /is a symlink/,
  },
  duplicate: { make: (d: string) => [d, `${d}/`], refusal: /Duplicate/ },
  alias: {
    make: (d: string) => {
      fs.symlinkSync(path.dirname(d), `${d}-parent`);
      return [d, path.join(`${d}-parent`, path.basename(d))];
    },
    refusal: /Duplicate/,
  },
  shadowFile: {
    make: (d: string) => {
      write(path.join(d, "Init.olean"), "");
      return [d];
    },
    refusal: /shadows toolchain root Init/,
  },
  shadowDir: {
    make: (d: string) => {
      write(path.join(d, "Std", "Data.olean"), "");
      return [d];
    },
    refusal: /shadows toolchain root Std/,
  },
} as const;

it.effect(
  "refuses every search directory that is not one canonical dependency directory",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          fault: [
            "intact",
            "missing",
            "relative",
            "file",
            "symlink",
            "duplicate",
            "alias",
            "shadowFile",
            "shadowDir",
          ] as const,
        },
        prop: ({ fault }) =>
          withRoot((root) =>
            Effect.sync(() => {
              const dir = path.join(root, "ext");
              write(path.join(dir, "Dep.olean"), "dep");
              const { make, refusal } = DIR_FAULTS[fault];
              const raw = make(dir);
              const result = attempt(() => resolveSearchDirs(raw));
              if (refusal === undefined)
                assert.deepStrictEqual(result, Result.succeed([dir]));
              else assertRefused(result, "unaudited-import", refusal, fault);
            })
          ),
      });
      passed(verdict);
    }),
  TIMEOUT
);

const FORMS = ["absent", "file", "dir", "both"] as const;

it.effect(
  "resolves an external root only when exactly one search directory holds it",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { a: FORMS, b: FORMS },
        prop: (forms) =>
          withRoot((root) =>
            Effect.sync(() => {
              const dirs = Arr.map(["a", "b"] as const, (name) => {
                const dir = path.join(root, name);
                fs.mkdirSync(dir);
                const form = forms[name];
                if (form === "file" || form === "both")
                  write(path.join(dir, "Dep.olean"), "");
                if (form === "dir" || form === "both")
                  fs.mkdirSync(path.join(dir, "Dep"));
                return dir;
              });
              const hits = Arr.filter(
                dirs,
                (_, i) => (i === 0 ? forms.a : forms.b) !== "absent"
              );
              const result = attempt(() => locateRoot({ dirs, root: "Dep" }));
              const label = `${forms.a} ${forms.b}`;
              if (hits.length === 1)
                assert.deepStrictEqual(
                  result,
                  Result.succeed(hits[0] ?? ""),
                  label
                );
              else
                assertRefused(
                  result,
                  "unaudited-import",
                  hits.length === 0 ? /Unresolved/ : /Ambiguous/,
                  label
                );
            })
          ),
      });
      passed(verdict);
    }),
  TIMEOUT
);

const FILE_FAULTS = {
  intact: { apply: () => {}, refusal: undefined },
  missing: {
    apply: (file: string) => fs.rmSync(file),
    refusal: /Missing external olean/,
  },
  linkOutside: {
    apply: (file: string, root: string) => {
      write(path.join(root, "evil.olean"), "evil");
      fs.rmSync(file);
      fs.symlinkSync(path.join(root, "evil.olean"), file);
    },
    refusal: /escapes/,
  },
  linkParent: {
    apply: (file: string, root: string) => {
      const parent = path.dirname(file);
      write(path.join(root, "evil", "Base.olean"), "evil");
      fs.rmSync(parent, { recursive: true });
      fs.symlinkSync(path.join(root, "evil"), parent);
    },
    refusal: /escapes/,
  },
  directory: {
    apply: (file: string) => {
      fs.rmSync(file);
      fs.mkdirSync(file);
    },
    refusal: /not a regular file/,
  },
} as const;

it.effect(
  "reads external oleans without following links and detects staged tampering",
  () =>
    Effect.gen(function* () {
      const reads = yield* exhaustive({
        axes: {
          fault: [
            "intact",
            "missing",
            "linkOutside",
            "linkParent",
            "directory",
          ] as const,
        },
        prop: ({ fault }) =>
          withRoot((root) =>
            Effect.sync(() => {
              const dir = path.join(root, "ext");
              const file = path.join(dir, "Dep", "Base.olean");
              write(file, "bytes");
              const { apply, refusal } = FILE_FAULTS[fault];
              apply(file, root);
              const result = attempt(() =>
                readExternalOlean({ dir, moduleName: "Dep.Base" })
              );
              if (refusal !== undefined) {
                assertRefused(result, "unaudited-import", refusal, fault);
                return;
              }
              assert.isTrue(Result.isSuccess(result), fault);
              if (Result.isSuccess(result))
                assert.strictEqual(
                  Buffer.from(result.success).toString("utf8"),
                  "bytes"
                );
            })
          ),
      });
      passed(reads);
      const tamper = yield* checkTape({
        seed: 0x218_002,
        runs: 60,
        gen: (t) => ({
          size: t.int(1, 5),
          hit: t.int(0, 5),
          link: t.int(0, 1) === 1,
        }),
        prop: ({ size, hit, link }) =>
          withRoot((stageDir) =>
            Effect.sync(() => {
              const oleans = Arr.makeBy(size, (i) => {
                write(path.join(stageDir, "Dep", `M${String(i)}.olean`), "ok");
                return { moduleName: `Dep.M${String(i)}`, sha256: sha("ok") };
              });
              const changed = hit < size;
              const target = path.join(
                stageDir,
                "Dep",
                `M${String(hit)}.olean`
              );
              if (changed && link) {
                write(path.join(stageDir, "same"), "ok");
                fs.rmSync(target);
                fs.symlinkSync(path.join(stageDir, "same"), target);
              } else if (changed) fs.writeFileSync(target, "no");
              const result = attempt(() =>
                recheckStagedOleans({ stageDir, oleans })
              );
              if (changed)
                assertRefused(
                  result,
                  link ? "process-failed" : "spoofing",
                  link
                    ? /ELOOP|symbolic link/iu
                    : new RegExp(`during verification: Dep.M${String(hit)}`),
                  String(hit)
                );
              else assert.isTrue(Result.isSuccess(result));
            })
          ),
      });
      passed(tamper);
    }),
  TIMEOUT
);

const MODULES = [
  "Dep",
  "Dep.A",
  "Dep.B",
  "Aeneas",
  "Aeneas.C",
  "Hidden",
  "Hidden.D",
] as const;
const TOOLCHAIN_IMPORTS = ["Init", "Init.Data", "Std.Data.HashMap"] as const;
const FORBIDDEN_IMPORTS = ["Lean", "Lake.Build", "Std.Net", "Init2"] as const;

it.effect(
  "stages exactly the reachable closure and refuses any import outside the allowed roots",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const rootsFor = (aeneas: boolean) =>
        resolveDepPolicy({
          leanPaths: ["/ext"],
          leanDeps: [{ root: "Dep" }, ...(aeneas ? [{ root: "Aeneas" }] : [])],
        }).roots;
      const verdict = yield* checkTape({
        seed: 0x218_003,
        runs: 400,
        gen: (t) => ({
          aeneas: t.int(0, 4) > 0,
          shadow: t.pick(["none", "none", "none", "Dep", "Aeneas"] as const),
          form: t.pick(["file", "dir"] as const),
          seeds: Arr.dedupe(
            Arr.makeBy(t.int(1, 2), () => t.pick(MODULES.slice(0, 3)) ?? "Dep")
          ),
          graph: Arr.map(MODULES, (name) => ({
            name,
            imports: Arr.dedupe(
              Arr.makeBy(t.int(0, 3), () => {
                const roll = t.int(0, 24);
                if (roll === 0) return t.pick(FORBIDDEN_IMPORTS) ?? "Init";
                if (roll < 5) return t.pick(TOOLCHAIN_IMPORTS) ?? "Init";
                const pool = roll === 5 ? MODULES : MODULES.slice(0, 5);
                return t.pick(pool) ?? "Init";
              })
            ),
          })),
        }),
        prop: ({ aeneas, shadow, form, seeds, graph }) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const dir = path.join(root, "ext");
              const projectDir = path.join(root, "project");
              fs.mkdirSync(projectDir);
              if (shadow !== undefined && shadow !== "none")
                write(
                  path.join(
                    projectDir,
                    form === "file" ? `${shadow}.lean` : `${shadow}/Own.lean`
                  ),
                  ""
                );
              const external = aeneas
                ? /^(?:Dep|Aeneas)(?:\.|$)/u
                : /^Dep(?:\.|$)/u;
              const importsOf = (m: string) =>
                Arr.flatMap(graph, (g) => (g.name === m ? g.imports : []));
              for (const { name } of graph)
                write(
                  path.join(dir, `${Str.replaceAll(".", "/")(name)}.olean`),
                  name
                );
              const reachable = new Set<string>();
              const imported = new Set<string>();
              const todo: Array<string> = [...seeds];
              for (let m = todo.pop(); m !== undefined; m = todo.pop()) {
                if (reachable.has(m)) continue;
                reachable.add(m);
                for (const imp of importsOf(m)) {
                  imported.add(imp);
                  if (external.test(imp)) todo.push(imp);
                }
              }
              const shadowed = Arr.some(
                [...reachable],
                (m) => m === shadow || Str.startsWith(`${shadow ?? ""}.`)(m)
              );
              const allowed =
                !shadowed &&
                Arr.every(
                  [...imported],
                  (imp) =>
                    reachable.has(imp) ||
                    Arr.some(TOOLCHAIN_IMPORTS, (ok) => ok === imp)
                );
              const written = new Map<string, string>();
              const inspected: Array<string> = [];
              const result = yield* Effect.result(
                collectOleans({
                  put: (rel, bytes) =>
                    Effect.sync(() => {
                      assert.isFalse(written.has(rel), rel);
                      written.set(rel, Buffer.from(bytes).toString("utf8"));
                    }),
                  dirs: [dir],
                  projectDir,
                  roots: rootsFor(aeneas),
                  seeds,
                  inspect: (modules) =>
                    Effect.sync(() => {
                      inspected.push(...modules);
                      return Arr.map(modules, importsOf);
                    }),
                })
              );
              const seedShadow = Arr.some(seeds, (m) =>
                Str.startsWith(shadow ?? "none")(m)
              );
              if (allowed) seen.add("allowed");
              else if (!shadowed) seen.add("unaudited");
              else seen.add(seedShadow ? "seed-shadow" : "transitive-shadow");
              assert.isFalse(
                Arr.some([...written.values()], Str.startsWith("Hidden"))
              );
              if (!allowed) {
                assertRefused(
                  result,
                  "unaudited-import",
                  shadowed
                    ? /shadows external root|Unaudited external import/
                    : /Unaudited external import/,
                  JSON.stringify({ aeneas, shadow, seeds, graph })
                );
                return;
              }
              assert.isTrue(Result.isSuccess(result), JSON.stringify(result));
              if (Result.isFailure(result)) return;
              assert.sameMembers(
                Arr.map(result.success, (o) => o.moduleName),
                [...reachable]
              );
              assert.sameMembers(inspected, [...reachable]);
              assert.sameMembers([...written.values()], [...reachable]);
              for (const o of result.success)
                assert.strictEqual(o.sha256, sha(o.moduleName));
            })
          ),
      });
      passed(verdict);
      assert.sameMembers(
        [...seen],
        ["allowed", "unaudited", "seed-shadow", "transitive-shadow"]
      );
    }),
  TIMEOUT
);

it.effect(
  "binds the spec hash and root pins to every reused module and digest",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x218_004,
        runs: 200,
        gen: (t) => ({
          size: t.int(1, 5),
          hit: t.int(0, 4),
          change: t.pick(["bytes", "name", "drop", "none"] as const) ?? "none",
        }),
        prop: ({ size, hit, change }) =>
          Effect.sync(() => {
            const base = Arr.makeBy(size, (i) => ({
              moduleName: `${i % 2 === 0 ? "Dep" : "Aeneas"}.M${String(i)}`,
              sha256: sha(String(i)),
            }));
            const at = hit % size;
            const oleans = Arr.flatMap(base, (o, i) => {
              if (i !== at || change === "none") return [o];
              if (change === "drop") return [];
              return change === "bytes"
                ? [{ ...o, sha256: sha("evil") }]
                : [{ ...o, moduleName: `${o.moduleName}x` }];
            });
            const digests = [C.sha256Digest("source")];
            const label = JSON.stringify({ size, at, change });
            const same = change === "none";
            const hash = bindSpecHash({ digests, oleans: base });
            assert.strictEqual(
              bindSpecHash({ digests, oleans }) === hash,
              same,
              label
            );
            assert.strictEqual(
              bindSpecHash({ digests, oleans: Arr.reverse(base) }),
              hash
            );
            assert.strictEqual(
              bindSpecHash({ digests, oleans: [] }),
              C.sha256Digest(Arr.join(digests, "\n"))
            );
            const rootsOf = (
              xs: ReadonlyArray<V.OleanArtifact>,
              pin: boolean
            ) =>
              new Map(
                Arr.map(["Dep", "Aeneas"], (root) => [
                  root,
                  pin
                    ? reusedOleanDigest(
                        Arr.filter(xs, (o) =>
                          Str.startsWith(`${root}.`)(o.moduleName)
                        )
                      )
                    : undefined,
                ])
              );
            const lost =
              change === "drop" &&
              !Arr.some(oleans, (o) =>
                Str.startsWith(`${at % 2 === 0 ? "Dep" : "Aeneas"}.`)(
                  o.moduleName
                )
              );
            const pinned = attempt(() =>
              checkRootPins({ roots: rootsOf(base, true), oleans })
            );
            if (same || lost) assert.isTrue(Result.isSuccess(pinned), label);
            else assertRefused(pinned, "unaudited-import", /!= pinned/, label);
            const open = attempt(() =>
              checkRootPins({ roots: rootsOf(base, false), oleans })
            );
            if (oleans.length > 0)
              assertRefused(open, "unaudited-import", /Unpinned/, label);
            else assert.isTrue(Result.isSuccess(open), label);
          }),
      });
      passed(verdict);
    }),
  TIMEOUT
);

const END = `n:END:${V.KERNEL_VERSION}`;
const INSPECTIONS = {
  intact: { lines: ["n:OLEAN:Dep:Init,Dep.A", "n:OLEAN:Dep.A:", END, ""] },
  truncated: { lines: ["n:OLEAN:Dep:Init", END, ""], code: "spoofing" },
  padded: {
    lines: ["n:OLEAN:Dep:Init", "n:OLEAN:Dep.A:", "extra", END, ""],
    code: "spoofing",
  },
  swapped: {
    lines: ["n:OLEAN:Dep.A:Init", "n:OLEAN:Dep:", END, ""],
    code: "spoofing",
  },
  nonce: {
    lines: ["m:OLEAN:Dep:Init", "m:OLEAN:Dep.A:", END, ""],
    code: "spoofing",
  },
  version: {
    lines: ["n:OLEAN:Dep:Init", "n:OLEAN:Dep.A:", "n:END:0.0.0", ""],
    code: "spoofing",
  },
  trailing: {
    lines: ["n:OLEAN:Dep:Init", "n:OLEAN:Dep.A:", END, "", "extra"],
    code: "spoofing",
  },
  unterminated: {
    lines: ["n:OLEAN:Dep:Init", "n:OLEAN:Dep.A:", END, "tail"],
    code: "spoofing",
  },
  name: {
    lines: ["n:OLEAN:Dep:Dep.«../x»", "n:OLEAN:Dep.A:", END, ""],
    code: "unaudited-import",
  },
} as const;

it.effect(
  "accepts only complete inspector transcripts for the requested modules",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          kind: [
            "intact",
            "truncated",
            "padded",
            "swapped",
            "nonce",
            "version",
            "trailing",
            "unterminated",
            "name",
          ] as const,
        },
        prop: ({ kind }) =>
          Effect.sync(() => {
            const spec = INSPECTIONS[kind];
            const result = attempt(() =>
              parseOleanImports({
                out: Arr.join(spec.lines, "\n"),
                nonce: "n",
                modules: ["Dep", "Dep.A"],
              })
            );
            if ("code" in spec) assertRefused(result, spec.code, /./, kind);
            else
              assert.deepStrictEqual(
                result,
                Result.succeed([["Init", "Dep.A"], []])
              );
          }),
      });
      passed(verdict);
    }),
  TIMEOUT
);

it.effect(
  "separates external imports from project source and rejects unlisted external modules",
  () =>
    Effect.gen(function* () {
      const policy = resolveDepPolicy({
        leanPaths: ["/ext"],
        leanDeps: [{ root: "Dep" }, { root: "Aeneas" }],
      });
      const verdict = yield* exhaustive({
        axes: {
          shadow: ["none", "file", "dir"] as const,
          root: ["Dep", "Aeneas", "AeneasMeta", "Other"] as const,
          hidden: [false, true] as const,
        },
        prop: ({ shadow, root, hidden }) =>
          withRoot((dir) =>
            Effect.sync(() => {
              write(path.join(dir, "Main.lean"), `import ${root}.A\n`);
              if (shadow === "file") write(path.join(dir, `${root}.lean`), "");
              if (shadow === "dir") write(path.join(dir, root, "B.lean"), "");
              const req = {
                moduleName: "Main",
                specHash: "unpinned",
                sourcePath: "Main.lean",
              } as const;
              const cfg = { workspaceDir: dir, projectDir: dir };
              const label = `${shadow} ${root}`;
              const scanned = attempt(() =>
                scanClosure({ c: cfg, dir, req, policy })
              );
              const undeclared = root === "Other" || root === "AeneasMeta";
              if (undeclared || shadow !== "none") {
                assertRefused(
                  scanned,
                  "unaudited-import",
                  undeclared ? /Unaudited import/ : /shadows/,
                  label
                );
                return;
              }
              assert.isTrue(Result.isSuccess(scanned), label);
              if (Result.isFailure(scanned)) return;
              const sc = scanned.success;
              assert.deepStrictEqual(sc.externals, [`${root}.A`]);
              assert.deepStrictEqual(sc.closure, ["Main"]);
              const oleans = [{ moduleName: `${root}.A`, sha256: sha("a") }];
              const mods = [`${root}.A`, ...(hidden ? [`${root}.B`] : [])];
              const report = attempt(() =>
                auditReceipt({
                  req,
                  sc: { ...sc, closure: [`${root}.A`, "Main"] },
                  build: { tcbLoc: 1, meta: new Map(), auxSet: new Set() },
                  cfg,
                  strictInternal: true,
                  tags: [
                    `${Arr.join(
                      [
                        `n:START:${V.KERNEL_VERSION}`,
                        ...Arr.map(
                          [...mods, "Std.Data", "Main"],
                          (m) => `n:MOD:${m}`
                        ),
                        "n:END",
                      ],
                      "\n"
                    )}\n`,
                    "n",
                    "bwrap",
                    "systemd",
                  ],
                  budgetLoc: 77,
                  oleans,
                })
              );
              if (hidden) {
                assertRefused(
                  report,
                  "unaudited-import",
                  /Unaudited olean/,
                  label
                );
                return;
              }
              assert.isTrue(Result.isSuccess(report), JSON.stringify(report));
              if (Result.isFailure(report)) return;
              assert.strictEqual(report.success.receipt.deBruijnBudgetLoc, 77);
              assert.deepStrictEqual(
                Arr.sortWith(
                  report.success.reusedOleans ?? [],
                  (o) => o.moduleName,
                  Order.String
                ),
                oleans
              );
            })
          ),
      });
      passed(verdict);
    }),
  TIMEOUT
);

const IDENTITY_BUDGETS = [undefined, 2199, 2200, 2201] as const;
const IDENTITY_PINS = [undefined, sha("a"), sha("b")] as const;

it.effect(
  "gives two verifications one spec hash exactly when budget and pin policy agree",
  () =>
    withRoot((dir) =>
      Effect.gen(function* () {
        write(path.join(dir, "Main.lean"), "theorem ok : True := trivial\n");
        const identity = (c: V.LeanDependencyConfig) =>
          scanClosure({
            c: { workspaceDir: dir },
            dir,
            req: {
              moduleName: "Main",
              specHash: "unpinned",
              sourcePath: "Main.lean",
            },
            policy: resolveDepPolicy(c),
          });
        const bare = scanClosure({
          c: { workspaceDir: dir },
          dir,
          req: {
            moduleName: "Main",
            specHash: "unpinned",
            sourcePath: "Main.lean",
          },
        }).specHash;
        const seen = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0x218_005,
          runs: 1500,
          gen: (t) =>
            Arr.makeBy(2, () => ({
              budget: t.int(0, 3),
              dep: t.int(0, 3),
              other: t.int(0, 3),
              reversed: t.int(0, 1) === 1,
            })),
          prop: (sides) =>
            Effect.sync(() => {
              const built = Arr.map(
                sides,
                ({ budget, dep, other, reversed }) => {
                  const maxTcbLoc = IDENTITY_BUDGETS[budget];
                  const deps = Arr.flatMap(
                    [
                      ["Dep", dep],
                      ["Other", other],
                    ] as const,
                    ([root, pin]) =>
                      pin === 3 ? [] : [{ root, sha256: IDENTITY_PINS[pin] }]
                  );
                  const sc = identity({
                    maxTcbLoc,
                    leanPaths: ["/ext"],
                    leanDeps: reversed ? Arr.reverse(deps) : deps,
                  });
                  return {
                    key: JSON.stringify([maxTcbLoc ?? 2200, dep, other]),
                    plain: (maxTcbLoc ?? 2200) === 2200 && deps.length === 0,
                    direct: sc.specHash,
                    reused: bindSpecHash({
                      digests: sc.digests,
                      oleans: [{ moduleName: "Dep", sha256: sha("x") }],
                    }),
                  };
                }
              );
              const [a, b] = built;
              if (b === undefined) return;
              const same = a.key === b.key;
              seen.add(String(same));
              const label = `${a.key} ${b.key}`;
              assert.strictEqual(a.direct === b.direct, same, label);
              assert.strictEqual(a.reused === b.reused, same, label);
              for (const side of built)
                assert.strictEqual(side.direct === bare, side.plain, side.key);
            }),
        });
        passed(verdict);
        assert.sameMembers([...seen], ["true", "false"]);
      })
    ),
  TIMEOUT
);
