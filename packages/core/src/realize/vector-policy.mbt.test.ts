import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import { CaseId } from "@proofseam/core/contract";
import {
  buildLeancheckerReplayArgs,
  computeCrateSpecHash,
  judgeReplay,
  kernelVectorFailure,
  kernelVectorModule,
  prepareCrateRealization,
  prepareRustSyntax,
  renderAeneasLeanLiteral,
  runCrateRustRealization,
  typedVectorsDigest,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { tinyRequest, tinyWorkspace } from "./tiny-crate.fake.ts";
import {
  assertKernelVectorAudit,
  AUDIT_KINDS,
  type AuditKind,
  CHECKED_DIGEST,
  drawSequence,
  indices,
  LEGACY_SPEC_HASH,
  POLICIES,
  REPLAY_KINDS,
  settled,
  VECTOR_CHANGES,
  vectorPolicyOps,
} from "./vector-policy/fixtures.fake.ts";

const { auditLines, drawValue, readLean, refusal } = vectorPolicyOps;

await Effect.runPromise(prepareRustSyntax());

const caseId = Schema.decodeSync(CaseId);

it.effect(
  "kernel vector replay needs a marker for every checked theorem, not only a clean exit",
  () =>
    Effect.gen(function* () {
      const seen = new Set<AuditKind>();
      const verdict = yield* checkTape({
        seed: 0xec70_a0d1,
        runs: 500,
        gen: (t) => {
          const kind = t.pick(AUDIT_KINDS) ?? "complete";
          const count = kind === "zeroVectors" ? 0 : t.int(2, 6);
          return {
            kind,
            count,
            at: t.int(0, Math.max(0, count - 1)),
            nonce: `n${String(t.int(0, 1_000_000))}`,
          };
        },
        prop: ({ kind, count, at, nonce }) =>
          Effect.sync(() => {
            seen.add(kind);
            const clean = { code: 0, stdout: "", stderr: "" };
            const got = kernelVectorFailure({
              nonce,
              vectors: Arr.map(indices(count), () => ({
                leanName: "Spec.f",
                renderedArgs: [],
                renderedExpected: "0",
                returnType: "T",
              })),
              audited: {
                ...clean,
                code: kind === "auditExit" ? 1 : 0,
                stdout: Arr.join(auditLines(kind, nonce, count, at), "\n"),
                ...(kind === "auditTimeout" ? { timedOut: true } : {}),
              },
              replayed: {
                chk: clean,
                report: judgeReplay({
                  moduleName: "KernelVectorRun",
                  fresh: false,
                  boundMs: 10,
                  durationMs: 1,
                  chk: {
                    ...clean,
                    code: kind === "replayRefused" ? 1 : 0,
                    stdout:
                      kind === "replaySilent"
                        ? ""
                        : "replaying KernelVectorRun\n",
                  },
                }),
              },
              compiledDigest: kind === "oleanUnread" ? undefined : "a",
              checkedDigest:
                kind === "oleanUnread"
                  ? undefined
                  : (CHECKED_DIGEST.get(kind) ?? "a"),
            });
            assert.strictEqual(
              got === undefined,
              kind === "complete" || kind === "surroundingNoise",
              JSON.stringify({ kind, count, at, got })
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...AUDIT_KINDS]);
    }),
  { timeout: 30_000 }
);

it.effect(
  "leanchecker replay passes only when the process names the module it replayed",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0xec70_4e91,
        runs: 400,
        gen: (t) => ({
          kind: t.pick(REPLAY_KINDS) ?? "complete",
          fresh: t.int(0, 1) === 1,
          moduleName: `Mod${String(t.int(0, 99))}.Leaf`,
          boundMs: t.int(1000, 5000),
          at: t.int(0, 1000),
        }),
        prop: ({ kind, fresh, moduleName, boundMs, at }) =>
          Effect.sync(() => {
            seen.add(kind);
            const line = (name: string, isFresh: boolean) =>
              `replaying ${name}${isFresh ? " with --fresh" : ""}`;
            const good = line(moduleName, fresh);
            const stdout = {
              complete: `${good}\n`,
              extraOutput: `note\n${good}\nreplaying Other\n`,
              silent: "",
              stderrOnly: "",
              otherModule: line("Other", fresh),
              prefixModule: line(`${moduleName}.Sub`, fresh),
              otherMode: line(moduleName, !fresh),
              repeated: `${good}\n${good}`,
              exitCode: good,
              killed: good,
              overBound: good,
            }[kind];
            const report = judgeReplay({
              moduleName,
              fresh,
              boundMs,
              durationMs: kind === "overBound" ? boundMs + 1 + at : at,
              chk: {
                code: kind === "exitCode" ? 1 : 0,
                stdout,
                stderr: kind === "stderrOnly" ? good : "",
                ...(kind === "killed" ? { timedOut: true } : {}),
              },
            });
            assert.strictEqual(
              report.passed,
              kind === "complete" || kind === "extraOutput",
              JSON.stringify({ kind, report })
            );
            assert.strictEqual(
              report.timedOut,
              kind === "killed" || kind === "overBound"
            );
            assert.deepStrictEqual(
              buildLeancheckerReplayArgs({ moduleName, fresh }),
              fresh ? ["-v", "--fresh", moduleName] : ["-v", moduleName]
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...REPLAY_KINDS]);
    }),
  { timeout: 30_000 }
);

it.effect(
  "kernel vector modules render every value as a raw Lean literal and check it by reflexivity",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0xec70_1ea2,
        runs: 500,
        gen: (t) => ({
          arg: t.int(0, 2) === 0 ? drawSequence(t) : drawValue(t, 2),
          expected: drawValue(t, 2),
        }),
        prop: ({ arg, expected }) =>
          Effect.sync(() => {
            const [a, e] = Arr.map([arg, expected], (v) =>
              settled(renderAeneasLeanLiteral(v))
            );
            assert.deepStrictEqual(readLean(arg.type, a ?? ""), arg.value);
            assert.deepStrictEqual(
              readLean(expected.type, e ?? ""),
              expected.value
            );
            const entry = {
              leanName: "Spec.f",
              renderedArgs: [a ?? ""],
              renderedExpected: e ?? "",
              returnType: "T",
            };
            assert.strictEqual(
              kernelVectorModule({
                imports: ["Spec", "Helper"],
                vectors: [entry, entry],
              }),
              `import Spec\nimport Helper\ntheorem psVec0 : (_root_.Spec.f ${a ?? ""} : T) = (${e ?? ""} : T) := _root_.rfl\ntheorem psVec1 : (_root_.Spec.f ${a ?? ""} : T) = (${e ?? ""} : T) := _root_.rfl\n`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  { timeout: 30_000 }
);

it.effect(
  "kernel vector audits restate every vector and pin the exact theorem count and axioms",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0xec70_5c21,
        runs: 200,
        gen: (t) => ({
          nonce: `n${String(t.int(0, 1_000_000))}`,
          values: Arr.makeBy(t.int(1, 5), () => String(t.int(0, 1_000_000))),
        }),
        prop: (sample) => Effect.sync(() => assertKernelVectorAudit(sample)),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  { timeout: 30_000 }
);

it.effect(
  "vector digests and crate spec hashes bind every vector field and the policy",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0xec70_d19e,
        runs: 200,
        gen: (t) => ({
          change: t.pick(VECTOR_CHANGES) ?? "reordered",
          at: t.int(0, 2),
          values: Arr.makeBy(3, () => t.int(0, 1000)),
        }),
        prop: ({ change, at, values }) =>
          Effect.sync(() => {
            seen.add(change);
            const base = Arr.map(values, (n, k) => ({
              caseId: caseId(`k${String(k)}`),
              fnName: "add",
              args: [String(n), "2"],
              expected: String(n + 2),
            }));
            const altered = {
              fnName: { fnName: "sub" },
              args: { args: ["1001", "2"] },
              expected: { expected: "9999" },
              caseId: { caseId: caseId("renamed") },
            };
            const next =
              change === "reordered"
                ? Arr.reverse(base)
                : Arr.map(base, (v, k) =>
                    k === at ? { ...v, ...altered[change] } : v
                  );
            const hash = (
              vectors: typeof base,
              vectorPolicy?: "required" | "kernel" | "none"
            ) =>
              computeCrateSpecHash({
                crateSourceHash: "a",
                leanBundleHash: "b",
                extractionDigest: "c",
                signatures: [],
                vectors,
                aeneasModuleName: "M",
                allowedAxioms: ["propext"],
                coveragePolicy: "strict",
                vectorPolicy,
              });
            const digest = (vectors: typeof base) =>
              settled(typedVectorsDigest(vectors));
            assert.strictEqual(
              digest(base) === digest(next),
              change === "reordered"
            );
            assert.strictEqual(
              hash(base) === hash(next),
              change === "reordered"
            );
            assert.strictEqual(hash(base), hash(base, "required"));
            assert.strictEqual(
              Arr.dedupe([hash(base), hash(base, "kernel"), hash(base, "none")])
                .length,
              3
            );
            assert.strictEqual(
              hash([
                {
                  caseId: caseId("k1"),
                  fnName: "add",
                  args: ["1", "2"],
                  expected: "3",
                },
              ]),
              LEGACY_SPEC_HASH
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...VECTOR_CHANGES]);
    }),
  { timeout: 30_000 }
);

it.effect(
  "vector policy refuses empty, duplicate, and contradictory vector lists before any toolchain runs",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const workspaceRoot = yield* tinyWorkspace;
        const seen = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0xec70_0245,
          runs: 200,
          gen: (t) => {
            const count = t.int(0, 4);
            return {
              policy: POLICIES[t.int(0, POLICIES.length - 1)],
              duplicated: count > 1 && t.int(0, 2) === 0,
              vectors: Arr.map(indices(count), (k) => {
                const [a, b] = [t.int(0, 1_000_000), t.int(0, 1_000_000)];
                return {
                  caseId: `case-${String(k)}`,
                  args: [String(a), String(b)],
                  expected: String(Math.max(a, b)),
                };
              }),
            };
          },
          prop: ({ policy, duplicated, vectors }) =>
            Effect.gen(function* () {
              const list = duplicated
                ? Arr.map(vectors, (v, k) =>
                    k === vectors.length - 1 ? { ...v, caseId: "case-0" } : v
                  )
                : vectors;
              const request = tinyRequest({
                vectors: list,
                vectorPolicy: policy,
              });
              const reason = refusal(policy, list.length, duplicated);
              seen.add(`${policy ?? "default"}:${reason ?? "accepted"}`);
              const prepared = prepareCrateRealization({
                workspaceRoot,
                request,
              });
              const label = JSON.stringify({ policy, list });
              if (reason === undefined) {
                assert(prepared._tag === "Ok", label);
                assert.strictEqual(
                  prepared.data.vectorPolicy,
                  policy ?? "required"
                );
                assert.strictEqual(
                  prepared.data.validatedVectors.length,
                  list.length
                );
                assert.strictEqual(
                  prepared.data.vectorsDigest,
                  policy === "none"
                    ? undefined
                    : Result.getOrUndefined(
                        typedVectorsDigest(prepared.data.req.vectors)
                      )
                );
                return;
              }
              const assertRefused = (got: {
                readonly _tag: string;
                readonly stage?: string;
                readonly reason?: string;
                readonly diagnostics?: ReadonlyArray<{ readonly code: string }>;
              }) => {
                assert.strictEqual(got._tag, "Rejected", label);
                assert.strictEqual(got.stage, "validate", label);
                assert.isTrue(Str.includes(reason)(got.reason ?? ""), label);
                assert.strictEqual(
                  got.diagnostics?.[0]?.code,
                  "CRATE_INVALID_VECTOR"
                );
              };
              assertRefused(
                prepared._tag === "Ok" ? { _tag: prepared._tag } : prepared
              );
              assertRefused(
                yield* runCrateRustRealization({ workspaceRoot, request })
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const enforced = [
          "accepted",
          "At least one conformance vector is required",
          "Duplicate conformance vector caseId",
        ];
        assert.sameMembers(
          [...seen],
          [
            ...Arr.flatMap(["default", "required", "kernel"], (p) =>
              Arr.map(enforced, (r) => `${p}:${r}`)
            ),
            "none:accepted",
            "none:forbids conformance vectors",
          ]
        );
      })
    ),
  { timeout: 30_000 }
);
