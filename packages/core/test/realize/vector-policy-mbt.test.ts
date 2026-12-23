import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import { CaseId } from "@proofseam/core/contract";
import {
  computeCrateSpecHash,
  kernelVectorModule,
  prepareCrateRealization,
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

import type { Tape } from "../tape-replay.ts";
import { tinyRequest, tinyWorkspace } from "./tiny-crate.ts";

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

const VECTOR_CHANGES = [
  "reordered",
  "fnName",
  "args",
  "expected",
  "caseId",
] as const;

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
  if (type.kind === "tuple") {
    const parts: Array<string> = [];
    let [nesting, start] = [0, 1];
    for (let k = 1; k < text.length - 1; k += 1) {
      if (text[k] === "(") nesting += 1;
      if (text[k] === ")") nesting -= 1;
      if (text[k] === "," && nesting === 0) {
        parts.push(Str.slice(start, k)(text));
        start = k + 2;
      }
    }
    parts.push(Str.slice(start, -1)(text));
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

it.effect(
  "kernel vector modules render every value as a raw Lean literal and check it by reflexivity",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0xec70_1ea2,
        runs: 500,
        gen: (t) => ({
          arg: drawValue(t, 2),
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
