import { assert } from "@effect/vitest";
import {
  kernelVectorAuditScript,
  kernelVectorModule,
  type RustType,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import type * as Schema from "effect/Schema";
import * as Str from "effect/String";

import type { Tape } from "../../tape-replay.fake.ts";

export const LEGACY_SPEC_HASH =
  "sha256:654af56ae591ffdc713db3832f5f4a949c8d6806c74a86f9a726555c9ce861e2";

export const POLICIES = [undefined, "required", "kernel", "none"] as const;

export const indices = (count: number) =>
  count === 0 ? [] : Arr.range(0, count - 1);

export const settled = <A, E>(result: Result.Result<A, E>): A => {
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

export const VECTOR_CHANGES = [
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

export const drawSequence = (t: Tape) => {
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

export const AUDIT_KINDS = [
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

export type AuditKind = (typeof AUDIT_KINDS)[number];

export const CHECKED_DIGEST = new Map<AuditKind, string>([
  ["oleanChanged", "b"],
]);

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

export const REPLAY_KINDS = [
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

export const assertKernelVectorAudit = ({
  nonce,
  values,
}: {
  readonly nonce: string;
  readonly values: ReadonlyArray<string>;
}): void => {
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
    assert.strictEqual(Arr.filter(lines, Str.includes(part)).length, 1, part);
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
  has(`.size != ${String(values.length)} then _root_.Lean.throwError`);
  has("[`propext, `Quot.sound]");
  has("thmDecl ⟨⟨chk, [], .const want []⟩, ti.value, [chk]⟩");
  has(`| .ok _ => _root_.IO.println s!"VEC:${nonce}:{nm}"`);
  has("| .error _ => _root_.Lean.throwError");
};

export const vectorPolicyOps = {
  auditLines,
  drawValue,
  readLean,
  refusal,
};
