import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import { CaseId } from "@proofseam/core/contract";
import {
  buildLeancheckerReplayArgs,
  computeCrateSpecHash,
  judgeReplay,
  kernelVectorAuditScript,
  kernelVectorFailure,
  kernelVectorModule,
  prepareCrateRealization,
  prepareRustSyntax,
  renderAeneasLeanLiteral,
  runCrateRustRealization,
  type RustType,
  typedVectorsDigest,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import type { Tape } from "../tape-replay.fake.ts";
import { tinyRequest, tinyWorkspace } from "./tiny-crate.fake.ts";

await Effect.runPromise(prepareRustSyntax());

const caseId = Schema.decodeSync(CaseId);

const LEGACY_SPEC_HASH =
  "sha256:654af56ae591ffdc713db3832f5f4a949c8d6806c74a86f9a726555c9ce861e2";

const POLICIES = [undefined, "required", "kernel", "none"] as const;

const indices = (count: number) => (count === 0 ? [] : Arr.range(0, count - 1));

const settled = <A, E>(result: Result.Result<A, E>): A => {
  if (Result.isFailure(result)) throw new Error(JSON.stringify(result));
  return result.success;
};

const refusal = (
  policy: (typeof POLICIES)[number],
  count: number,
  duplicated: boolean
) => {
  if (policy === "none")
    return count === 0 ? undefined : "forbids conformance vectors";
  if (count === 0) return "At least one conformance vector is required";
  return duplicated ? "Duplicate conformance vector caseId" : undefined;
};

const VECTOR_CHANGES = [
  "reordered",
  "fnName",
  "args",
  "expected",
  "caseId",
] as const;

const WIDTHS = [8, 16, 32, 64, 128] as const;

const drawValue = (
  t: Tape,
  depth: number
): { readonly type: RustType; readonly value: Schema.Json } => {
  const kind = depth === 0 ? t.int(0, 2) : t.int(0, 5);
  if (kind === 0) {
    return {
      type: { kind: "scalar", scalar: "bool" },
      value: t.int(0, 1) === 1,
    };
  }
  if (kind < 3) {
    const bits = t.pick(WIDTHS) ?? 8;
    const signed = kind === 1;
    const span = 1n << BigInt(bits);
    const low = signed ? -(span / 2n) : 0n;
    const offset =
      [0n, span - 1n, span / 2n, BigInt(t.int(0, 255))][t.int(0, 3)] ?? 0n;
    return {
      type: { kind: "scalar", scalar: `${signed ? "i" : "u"}${bits}` },
      value: String(low + offset),
    };
  }
  const [a, b] = [drawValue(t, depth - 1), drawValue(t, depth - 1)];
  if (kind === 3)
    return {
      type: { kind: "tuple", elements: [a.type, b.type] },
      value: [a.value, b.value],
    };
  if (kind === 4)
    return {
      type: { kind: "option", inner: a.type },
      value: t.int(0, 1) === 1 ? { some: a.value } : { none: true },
    };
  return {
    type: { kind: "result", ok: a.type, err: b.type },
    value: t.int(0, 1) === 1 ? { ok: a.value } : { err: b.value },
  };
};

const splitLean = (text: string): ReadonlyArray<string> => {
  if (text === "[]") return [];
  const parts: Array<string> = [];
  let [nesting, start] = [0, 1];
  for (let k = 1; k < text.length - 1; k += 1) {
    if (text[k] === "(" || text[k] === "[") nesting += 1;
    if (text[k] === ")" || text[k] === "]") nesting -= 1;
    if (text[k] === "," && nesting === 0) {
      parts.push(Str.slice(start, k)(text));
      start = k + 2;
    }
  }
  parts.push(Str.slice(start, -1)(text));
  return parts;
};

const drawElements = (t: Tape, type: RustType): ReadonlyArray<Schema.Json> =>
  Arr.makeBy(t.int(0, 3), () => {
    if (type.kind !== "scalar") assert.fail("sequence element must be scalar");
    return type.scalar === "bool" ? t.int(0, 1) === 1 : String(t.int(0, 127));
  });

const drawSequence = (t: Tape) => {
  const element: RustType = {
    kind: "scalar",
    scalar: t.pick(["bool", "u8", "i64"]) ?? "u8",
  };
  const value = drawElements(t, element);
  return t.int(0, 1) === 1
    ? { type: { kind: "slice", element } as const, value }
    : {
        type: { kind: "array", element, length: value.length } as const,
        value,
      };
};

const readLean = (type: RustType, text: string): Schema.Json => {
  if (type.kind === "scalar") {
    if (type.scalar === "bool") return text === "_root_.Bool.true";
    const head = `(_root_.Aeneas.Std.${Str.capitalize(type.scalar)}.`;
    assert.isTrue(Str.startsWith(head)(text), text);
    const body = Str.slice(head.length)(text);
    const nat = /^ofNat \(nat_lit (\d+)\)\)$/u.exec(body)?.[1];
    if (nat !== undefined) return nat;
    const int =
      /^ofInt \(_root_\.Int\.(ofNat|negSucc) \(nat_lit (\d+)\)\)\)$/u.exec(
        body
      );
    if (int === null) assert.fail(`unreadable Lean integer ${text}`);
    const digits = BigInt(int[2] ?? "0");
    return String(int[1] === "negSucc" ? -digits - 1n : digits);
  }
  const list =
    type.kind === "array"
      ? /^\(_root_\.Aeneas\.Std\.Array\.from (\[.*\]) _root_\.rfl\)$/u.exec(
          text
        )
      : /^\(_root_\.Aeneas\.Std\.Slice\.from (\[.*\]) \(by scalar_tac\)\)$/u.exec(
          text
        );
  if (type.kind === "array" || type.kind === "slice") {
    const body = list?.[1];
    if (body === undefined) assert.fail(`unreadable Lean sequence ${text}`);
    return Arr.map(splitLean(body), (x) => readLean(type.element, x));
  }
  if (type.kind === "tuple") {
    const parts = splitLean(text);
    assert.strictEqual(parts.length, type.elements.length, text);
    return Arr.map(type.elements, (el, k) => readLean(el, parts[k] ?? ""));
  }
  if (text === "_root_.Option.none") return { none: true };
  const tags =
    type.kind === "option"
      ? ([["some", "Option.some", type.inner]] as const)
      : ([
          ["ok", "Aeneas.Std.core.result.Result.Ok", type.ok],
          ["err", "Aeneas.Std.core.result.Result.Err", type.err],
        ] as const);
  for (const [key, constructor, inner] of tags) {
    const head = `(_root_.${constructor} `;
    if (Str.startsWith(head)(text))
      return { [key]: readLean(inner, Str.slice(head.length, -1)(text)) };
  }
  assert.fail(`unreadable Lean literal ${text}`);
};

const AUDIT_KINDS = [
  "complete",
  "surroundingNoise",
  "emptyOutput",
  "missingTheorem",
  "missingDone",
  "onlyDone",
  "repeatedTheorem",
  "reordered",
  "renamedTheorem",
  "extraTheorem",
  "trailingTheorem",
  "foreignNonce",
  "wrongTotal",
  "zeroVectors",
  "auditExit",
  "auditTimeout",
  "replayRefused",
  "replaySilent",
  "oleanChanged",
  "oleanUnread",
] as const;

type AuditKind = (typeof AUDIT_KINDS)[number];

const CHECKED_DIGEST = new Map<AuditKind, string>([["oleanChanged", "b"]]);

const auditLines = (
  kind: AuditKind,
  nonce: string,
  count: number,
  at: number
): ReadonlyArray<string> => {
  const rows = Arr.map(indices(count), (k) => `VEC:${nonce}:psVec${String(k)}`);
  const done = `VEC_DONE:${nonce}:${String(count)}`;
  const full = [...rows, done];
  switch (kind) {
    case "surroundingNoise":
      return ["note", ...full, ""];
    case "emptyOutput":
      return [];
    case "missingTheorem":
      return Arr.filter(full, (_, k) => k !== at);
    case "missingDone":
      return rows;
    case "onlyDone":
      return [done];
    case "repeatedTheorem":
      return [...Arr.map(rows, () => rows[at] ?? ""), done];
    case "reordered":
      return [...Arr.reverse(rows), done];
    case "renamedTheorem":
      return Arr.map(full, (row, k) => (k === at ? `${row}x` : row));
    case "extraTheorem":
      return [...rows, `VEC:${nonce}:psVec${String(count)}`, done];
    case "trailingTheorem":
      return [...full, `VEC:${nonce}:psVec${String(count)}`];
    case "foreignNonce":
      return auditLines("complete", `${nonce}0`, count, at);
    case "wrongTotal":
      return [...rows, `VEC_DONE:${nonce}:${String(count + 1)}`];
    case "complete":
    case "zeroVectors":
    case "auditExit":
    case "auditTimeout":
    case "replayRefused":
    case "replaySilent":
    case "oleanChanged":
    case "oleanUnread":
      return full;
  }
};

const REPLAY_KINDS = [
  "complete",
  "extraOutput",
  "silent",
  "stderrOnly",
  "otherModule",
  "prefixModule",
  "otherMode",
  "repeated",
  "exitCode",
  "killed",
  "overBound",
] as const;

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
  30_000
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
  30_000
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
  30_000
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
        prop: ({ nonce, values }) =>
          Effect.sync(() => {
            const vectors = Arr.map(values, (value) => ({
              leanName: "Spec.f",
              renderedArgs: [`(arg ${value})`],
              renderedExpected: `(want ${value})`,
              returnType: "T",
            }));
            const lines = Str.split("\n")(
              kernelVectorAuditScript({
                nonce,
                imports: ["Spec"],
                vectors,
                allowedAxioms: ["propext", "Quot.sound"],
              })
            );
            const has = (part: string) =>
              assert.strictEqual(
                Arr.filter(lines, Str.includes(part)).length,
                1,
                part
              );
            const source = Str.split("\n")(
              kernelVectorModule({ imports: ["Spec"], vectors })
            );
            for (const [k, value] of values.entries()) {
              const statement = `(_root_.Spec.f (arg ${value}) : T) = ((want ${value}) : T)`;
              assert.strictEqual(
                source[k + 1],
                `theorem psVec${String(k)} : ${statement} := _root_.rfl`
              );
              has(`def psWant${nonce}x${String(k)} : Prop := ${statement}`);
              has(
                `(\`psVec${String(k)}, \`psWant${nonce}x${String(k)}, \`psCheck${nonce}x${String(k)})`
              );
            }
            has("import KernelVectorRun");
            has(
              `.size != ${String(values.length)} then _root_.Lean.throwError`
            );
            has("[`propext, `Quot.sound]");
            has("thmDecl ⟨⟨chk, [], .const want []⟩, ti.value, [chk]⟩");
            has(`| .ok _ => _root_.IO.println s!"VEC:${nonce}:{nm}"`);
            has("| .error _ => _root_.Lean.throwError");
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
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
  30_000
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
                assert.strictEqual(prepared._tag, "Ok", label);
                if (prepared._tag !== "Ok") return;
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
  30_000
);
