import * as A from "effect/Array";
import * as N from "effect/Number";
import * as O from "effect/Option";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/String";

import {
  encodeTraceJson,
  parseStrictJson,
  sha256Digest,
  type TraceDivergence,
} from "../contract/index.ts";
import { refusal, type DeclarationError } from "./declared-file.ts";
import { isRec, type RecVal } from "./proc.ts";
import {
  type Declaration,
  domainWide,
  readTraceDeclarations,
  validValue,
} from "./trace-declaration.ts";
import { diffTrace } from "./trace-diff.ts";
import { measure, normTolerance } from "./trace-distance.ts";

export interface TraceCapture {
  readonly stdout: Uint8Array;
  readonly exitCode: number | null;
  readonly elapsedMs: number;
  readonly timedOut: boolean;
  readonly truncated: boolean;
}
interface Row {
  readonly tick: number;
  readonly state: Record<string, RecVal>;
}
const decode = (
  d: Declaration,
  c: TraceCapture,
  side: "reference" | "candidate"
) =>
  R.gen(function* () {
    const fail = (
      code: DeclarationError["code"],
      reason: string,
      line?: number,
      field?: string,
      column = 1
    ) =>
      refusal({
        side,
        code,
        reason,
        ...(line === undefined ? {} : { position: { line, column } }),
        ...(field === undefined ? {} : { field }),
      });
    if (
      c.exitCode !== 0 ||
      c.timedOut !== false ||
      c.truncated !== false ||
      !Number.isFinite(c.elapsedMs) ||
      c.elapsedMs < 0 ||
      c.elapsedMs > d.timeout_ms
    )
      return yield* R.fail(
        fail(
          "producer",
          `${side}: failed, incomplete or timed out (exit ${String(c.exitCode)})`
        )
      );
    if (!(c.stdout instanceof Uint8Array) || c.stdout.byteLength > d.max_bytes)
      return yield* R.fail(
        fail("output", `${side}: invalid or oversized output`)
      );
    const text = yield* R.try({
      try: () =>
        new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(
          c.stdout
        ),
      catch: () => fail("output", `${side}: invalid UTF-8`),
    });
    if (!S.endsWith("\n")(text))
      return yield* R.fail(fail("framing", `${side}: missing final newline`));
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
        return yield* R.fail(
          fail("framing", `${side}: missing or incorrect end count`)
        );
    }
    const bounds =
      typeof d.rows === "number" ? { min: d.rows, max: d.rows } : d.rows;
    if (!N.between(lines.length, { minimum: bounds.min, maximum: bounds.max }))
      return yield* R.fail(
        fail("framing", `${side}: unexpected row count ${String(lines.length)}`)
      );
    const rows: Array<Row> = [];
    for (const [tick, line] of lines.entries()) {
      const at = `${side} tick ${String(tick)}`;
      const row: unknown = yield* R.mapError(parseStrictJson(line), (e) =>
        fail("row", `${at}: ${e.message}`, tick + 1, e.key, e.offset + 1)
      );
      if (
        !isRec(row) ||
        Rec.keys(row).length !== 2 ||
        row["tick"] !== tick ||
        !isRec(row["state"])
      )
        return yield* R.fail(
          fail("row", `${at}: expected consecutive tick and state`, tick + 1)
        );
      const state = row["state"];
      if (Rec.keys(state).length !== d.fields.length)
        return yield* R.fail(fail("row", `${at}: wrong field count`, tick + 1));
      for (const f of d.fields)
        if (!Rec.has(state, f.name) || !validValue({ f, v: state[f.name] }))
          return yield* R.fail(
            fail(
              "row",
              `${at}: invalid ${f.type} field ${f.name}`,
              tick + 1,
              f.name
            )
          );
      rows.push({ tick, state });
    }
    return rows;
  });

const matches = (
  hit: { readonly op?: string; readonly value: unknown },
  actual: unknown
) => {
  if (typeof actual === "string" && typeof hit.value === "string") {
    const x = BigInt(actual),
      y = BigInt(hit.value);
    return hit.op === "gte" ? x >= y : x <= y;
  }
  return (
    typeof actual === "number" &&
    typeof hit.value === "number" &&
    (hit.op === "gte" ? actual >= hit.value : actual <= hit.value)
  );
};
const indexWitnesses = (rows: ReadonlyArray<Row>) => {
  const indexes = new Map<
    string,
    (hit: Declaration["must_hit"][number]) => O.Option<Row>
  >();
  return (hit: Declaration["must_hit"][number]) => {
    const { field } = hit;
    const key = hit.op ?? "eq";
    const id = key + ":" + field;
    const cached = indexes.get(id);
    if (cached) return cached(hit);
    const first = new Map<string, Row>();
    const records: Array<Row> = [];
    for (const row of rows) {
      const actual = row.state[field];
      if (key === "eq") {
        const value = encodeTraceJson(actual);
        if (!first.has(value)) first.set(value, row);
      } else {
        const last = records.at(-1);
        if (!last || matches({ op: key, value: last.state[field] }, actual))
          records.push(row);
      }
    }
    const find = (condition: typeof hit) => {
      if (key === "eq")
        return O.fromNullishOr(first.get(encodeTraceJson(condition.value)));
      let lo = 0,
        hi = records.length;
      while (lo < hi) {
        const mid = Math.floor((lo + hi) / 2);
        if (matches(condition, records[mid]?.state[field])) hi = mid;
        else lo = mid + 1;
      }
      return O.fromNullishOr(records[lo]);
    };
    indexes.set(id, find);
    return find(hit);
  };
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
    largest: (f.type === "i64" || f.type === "u64" ? 0n : 0) as number | bigint,
  }));
  const projected = A.map(port, (row, i) => {
    const state = { ...row.state };
    const other = ref[i];
    if (other !== undefined)
      for (const f of stats) {
        const a = other.state[f.name];
        const { delta, equal } = measure({ f, a, b: state[f.name] });
        if (delta > f.largest) f.largest = delta;
        if (equal) state[f.name] = a;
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

export const boundDivergence = ({
  div,
  field,
  tick,
}: {
  readonly field: string;
  readonly tick: number;
  readonly div: Pick<TraceDivergence, "phase" | "tick" | "fieldPath"> | null;
}) =>
  div?.phase === "state" &&
  div.tick === tick &&
  (div.fieldPath === `state.${field}` ||
    S.startsWith(`state.${field}[`)(div.fieldPath));
export const compareDeclaredTrace = (input: {
  readonly source: string;
  readonly name: string;
  readonly reference: TraceCapture;
  readonly candidate: TraceCapture;
}) =>
  R.gen(function* () {
    const declarations = yield* readTraceDeclarations(input.source);
    const found = A.findFirst(declarations, (x) => x.name === input.name);
    if (found._tag === "None")
      return yield* R.fail(
        refusal({
          code: "section",
          field: input.name,
          reason: `unknown trace-diff: ${input.name}`,
        })
      );
    const d = found.value;
    const ref = yield* decode(d, input.reference, "reference");
    const port = yield* decode(d, input.candidate, "candidate");
    const witnesses = [];
    const fields = new Map(A.map(d.fields, (f) => [f.name, f] as const));
    const referenceHit = indexWitnesses(ref),
      candidateHit = indexWitnesses(port);
    for (const hit of d.must_hit) {
      const [r, p] = [referenceHit(hit), candidateHit(hit)];
      const f = fields.get(hit.field);
      if (r._tag === "None" || p._tag === "None")
        return yield* R.fail(
          refusal({
            code: "coverage",
            field: hit.field,
            side: r._tag === "None" ? "reference" : "candidate",
            reason: `must_hit ${hit.name} missing on ${r._tag === "None" ? "reference" : "candidate"}`,
          })
        );
      witnesses.push({
        name: hit.name,
        ...(f && domainWide({ f, hit }) ? { domainWide: true } : {}),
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
        const reject = (reason: string) =>
          R.fail(
            refusal({
              code: "fault",
              side: "candidate",
              field,
              position: { line: tick + 1, column: 1 },
              reason,
            })
          );
        const row = port[tick];
        const expected = ref[tick];
        if (!row || !expected) return yield* reject(`unreached fault ${name}`);
        const changed = { tick, state: { ...row.state, [field]: value } };
        if (encodeTraceJson(row) === encodeTraceJson(changed))
          return yield* reject(`no-op fault ${name}`);
        const bytes = encodeTraceJson(changed);
        if (seen.has(bytes)) return yield* reject(`duplicate fault ${name}`);
        seen.add(bytes);
        const div = compare(d, [expected], [changed]).divergence;
        if (!boundDivergence({ div, tick, field }))
          return yield* reject(`undetected fault ${name} at ${field}`);
        const f = fields.get(field);
        const absDelta =
          f?.comparator === "abs"
            ? measure({
                f,
                a: expected.state[field],
                b: value,
              }).delta
            : undefined;
        killed.push({
          name,
          tick,
          field,
          ...(absDelta === undefined
            ? {}
            : {
                detectedAbsoluteDifference:
                  typeof absDelta === "bigint" ? String(absDelta) : absDelta,
              }),
        });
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

export type DeclaredTraceReport = R.Result.Success<
  ReturnType<typeof compareDeclaredTrace>
>;
