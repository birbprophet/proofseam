import * as A from "effect/Array";
import * as N from "effect/Number";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/String";

import {
  encodeTraceJson,
  parseStrictJson,
  sha256Digest,
} from "../contract/index.ts";
import { isRec } from "./proc.ts";
import {
  type Declaration,
  type Field,
  normTolerance,
  readTraceDeclarations,
  validValue,
} from "./trace-declaration.ts";
import { diffTrace } from "./trace-diff.ts";

interface Capture {
  readonly stdout: Uint8Array;
  readonly exitCode: number | null;
  readonly elapsedMs: number;
  readonly timedOut: boolean;
  readonly truncated: boolean;
}
interface Row {
  readonly tick: number;
  readonly state: Record<string, unknown>;
}
const decode = (d: Declaration, c: Capture, side: string) =>
  R.gen(function* () {
    if (
      c.exitCode !== 0 ||
      c.timedOut !== false ||
      c.truncated !== false ||
      !Number.isFinite(c.elapsedMs) ||
      c.elapsedMs < 0 ||
      c.elapsedMs > d.timeout_ms
    )
      return yield* R.fail(
        `${side}: failed, incomplete or timed out (exit ${String(c.exitCode)})`
      );
    if (!(c.stdout instanceof Uint8Array) || c.stdout.byteLength > d.max_bytes)
      return yield* R.fail(`${side}: invalid or oversized output`);
    const text = yield* R.try({
      try: () =>
        new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(
          c.stdout
        ),
      catch: () => `${side}: invalid UTF-8`,
    });
    if (!S.endsWith("\n")(text))
      return yield* R.fail(`${side}: missing final newline`);
    const lines = A.dropRight(S.split(text, /\r?\n/u), 1);
    if (typeof d.rows !== "number") {
      const end = lines.pop();
      const trailer: R.Result<unknown, unknown> = parseStrictJson(end ?? "");
      if (
        R.isFailure(trailer) ||
        !isRec(trailer.success) ||
        Rec.keys(trailer.success).length !== 1 ||
        trailer.success["end"] !== lines.length
      )
        return yield* R.fail(`${side}: missing or incorrect end count`);
    }
    const bounds =
      typeof d.rows === "number" ? { min: d.rows, max: d.rows } : d.rows;
    if (!N.between(lines.length, { minimum: bounds.min, maximum: bounds.max }))
      return yield* R.fail(
        `${side}: unexpected row count ${String(lines.length)}`
      );
    const rows: Array<Row> = [];
    for (const [tick, line] of lines.entries()) {
      const at = `${side} tick ${String(tick)}`;
      const row: unknown = yield* R.mapError(
        parseStrictJson(line),
        (e) => `${at}: ${e.message}`
      );
      if (
        !isRec(row) ||
        Rec.keys(row).length !== 2 ||
        row["tick"] !== tick ||
        !isRec(row["state"])
      )
        return yield* R.fail(`${at}: expected consecutive tick and state`);
      const state = row["state"];
      if (Rec.keys(state).length !== d.fields.length)
        return yield* R.fail(`${at}: wrong field count`);
      for (const f of d.fields)
        if (!Rec.has(state, f.name) || !validValue({ f, v: state[f.name] }))
          return yield* R.fail(`${at}: invalid ${f.type} field ${f.name}`);
      rows.push({ tick, state });
    }
    return rows;
  });

const unit = (q: ReadonlyArray<number>) => {
  const n = Math.hypot(...q);
  return A.map(q, (x) => x / n);
};
const angle = (a: ReadonlyArray<number>, b: ReadonlyArray<number>) => {
  const [q, p] = [unit(a), unit(b)];
  const chord = (sign: number) =>
    Math.hypot(...A.zipWith(q, p, (x, y) => x + sign * y));
  const [minus, plus] = [chord(-1), chord(1)];
  return 4 * Math.atan2(Math.min(minus, plus), Math.max(minus, plus));
};
const distance = (f: Field, a: unknown, b: unknown) => {
  if (a === b) return 0;
  if (typeof a === "number" && typeof b === "number") {
    const delta = Math.abs(a - b);
    return f.comparator === "rel"
      ? delta / Math.max(Math.abs(a), Math.abs(b))
      : delta;
  }
  if (
    A.isArray(a) &&
    A.isArray(b) &&
    A.every(a, (x): x is number => typeof x === "number") &&
    A.every(b, (x): x is number => typeof x === "number")
  )
    return angle(a, b);
  if (
    (f.type === "i64" || f.type === "u64") &&
    typeof a === "string" &&
    typeof b === "string"
  ) {
    const n = BigInt(a) - BigInt(b);
    return n < 0n ? -n : n;
  }
  return 1;
};
const compare = (
  d: Declaration,
  ref: ReadonlyArray<Row>,
  port: ReadonlyArray<Row>
) => {
  const stats = A.map(d.fields, (f) => ({
    ...f,
    comparator: f.comparator ?? "exact",
    ...(f.type === "quaternion" ? { normTolerance } : {}),
    largest: 0 as number | bigint,
  }));
  const projected = A.map(port, (row, i) => {
    const state = { ...row.state };
    const other = ref[i];
    if (other !== undefined)
      for (const f of stats) {
        const a = other.state[f.name];
        const delta = distance(f, a, state[f.name]);
        if (delta > f.largest) f.largest = delta;
        if (delta <= (f.epsilon ?? 0)) state[f.name] = a;
      }
    return { tick: row.tick, state };
  });
  const entry = (argv: ReadonlyArray<string>) => ({
    entrypoint: encodeTraceJson(argv),
    digest: sha256Digest(encodeTraceJson(argv)),
  });
  const receipt = diffTrace(ref, projected, {
    seamId: d.name,
    reference: entry(d.reference),
    port: entry(d.candidate),
  });
  return {
    verdict: receipt.verdict,
    divergence: receipt.firstDivergence,
    fields: A.map(stats, (f) => ({
      ...f,
      largest: typeof f.largest === "bigint" ? String(f.largest) : f.largest,
    })),
  };
};

export const compareDeclaredTrace = (input: {
  readonly source: string;
  readonly name: string;
  readonly reference: Capture;
  readonly candidate: Capture;
}) =>
  R.gen(function* () {
    const declarations = yield* readTraceDeclarations(input.source);
    const found = A.findFirst(declarations, (x) => x.name === input.name);
    if (found._tag === "None")
      return yield* R.fail(`unknown trace-diff: ${input.name}`);
    const d = found.value;
    const ref = yield* decode(d, input.reference, "reference");
    const port = yield* decode(d, input.candidate, "candidate");
    const witnesses = [];
    for (const hit of d.must_hit) {
      const find = (rows: ReadonlyArray<Row>) =>
        A.findFirst(
          rows,
          (r) =>
            encodeTraceJson(r.state[hit.field]) === encodeTraceJson(hit.value)
        );
      const [r, p] = [find(ref), find(port)];
      if (r._tag === "None" || p._tag === "None")
        return yield* R.fail(
          `must_hit ${hit.name} missing on ${r._tag === "None" ? "reference" : "candidate"}`
        );
      witnesses.push({
        name: hit.name,
        reference: r.value.tick,
        candidate: p.value.tick,
      });
    }
    const result = compare(d, ref, port);
    const killed = [];
    if (result.verdict === "equivalent") {
      const seen = new Set<string>();
      for (const fault of d.faults ?? []) {
        const { tick, field, value, name } = fault;
        const row = port[tick];
        const expected = ref[tick];
        if (!row || !expected) return yield* R.fail(`unreached fault ${name}`);
        const changed = { tick, state: { ...row.state, [field]: value } };
        if (encodeTraceJson(row) === encodeTraceJson(changed))
          return yield* R.fail(`no-op fault ${name}`);
        const bytes = encodeTraceJson(changed);
        if (seen.has(bytes)) return yield* R.fail(`duplicate fault ${name}`);
        seen.add(bytes);
        const div = compare(d, [expected], [changed]).divergence;
        if (
          div?.phase !== "state" ||
          div.tick !== tick ||
          (div.fieldPath !== `state.${field}` &&
            !S.startsWith(`state.${field}[`)(div.fieldPath))
        )
          return yield* R.fail(`undetected fault ${name} at ${field}`);
        killed.push({ name, tick, field });
      }
    }
    return {
      name: d.name,
      scope: "examples" as const,
      rows: { reference: ref.length, candidate: port.length },
      witnesses,
      killed,
      ...result,
    };
  });
