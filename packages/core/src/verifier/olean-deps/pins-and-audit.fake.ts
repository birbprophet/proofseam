import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { auditReceipt, scanClosure } from "../lean-audit.ts";
import {
  bindSpecHash,
  checkRootPins,
  parseOleanImports,
  resolveDepPolicy,
  reusedOleanDigest,
} from "../olean-deps.ts";
import {
  attempt,
  oleanDepsOps,
  passed,
  sha,
  withRoot,
} from "./fixtures.fake.ts";

const { assertRefused, write } = oleanDepsOps;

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

const IDENTITY_BUDGETS = [undefined, 2199, 2200, 2201] as const;
const IDENTITY_PINS = [undefined, sha("a"), sha("b")] as const;

export const registerPinsAndAuditTests = () => {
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
            change:
              t.pick(["bytes", "name", "drop", "none"] as const) ?? "none",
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
              else
                assertRefused(pinned, "unaudited-import", /!= pinned/, label);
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
    { timeout: 60_000 }
  );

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
    { timeout: 60_000 }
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
                if (shadow === "file")
                  write(path.join(dir, `${root}.lean`), "");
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
                assert.strictEqual(
                  report.success.receipt.deBruijnBudgetLoc,
                  77
                );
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
    { timeout: 60_000 }
  );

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
          let completedPairs = 0;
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
                assert.isDefined(a);
                assert.isDefined(b);
                const same = a.key === b.key;
                const label = `${a.key} ${b.key}`;
                assert.strictEqual(a.direct === b.direct, same, label);
                assert.strictEqual(a.reused === b.reused, same, label);
                for (const side of built)
                  assert.strictEqual(
                    side.direct === bare,
                    side.plain,
                    side.key
                  );
                completedPairs += 1;
                seen.add(String(same));
              }),
          });
          passed(verdict);
          assert.strictEqual(completedPairs, 1500);
          assert.sameMembers([...seen], ["true", "false"]);
        })
      ),
    { timeout: 60_000 }
  );
};
