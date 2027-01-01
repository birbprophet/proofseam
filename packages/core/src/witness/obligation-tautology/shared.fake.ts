import type * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as R from "effect/Record";

import { partitionControls } from "../../split-suite.fake.ts";
import { collectDiagnostics } from "../dx.ts";
import { controls } from "../obligation-controls.fake.ts";

export const it = partitionControls(R.values(controls).flat());

export const IMPORTS = `import { Verify, checkTape } from "@milkenjoyer/formal/mbt";
import * as fc from "fast-check";
import { assert, expect } from "@effect/vitest";
import * as Effect from "effect/Effect";
`;
export const MARK = "§";
export const OPEN_MARK = "¶";
export const MANY_BRANCHES = Arr.join(
  Arr.makeBy(8, (i) => `...(f(${i}) ? [fc.integer()] : [fc.nat()])`),
  ", "
);
export type Code = C.ProofseamDiagnosticCode;
export const CIRCULAR = "PROOFSEAM_CIRCULAR_OBLIGATION";
export const VACUOUS = "PROOFSEAM_VACUOUS_OBLIGATION";
export const UNRESOLVED = "PROOFSEAM_UNRESOLVED_OBLIGATION";

export const prop = (body: string) =>
  `fc.assert(fc.property(fc.integer(), fc.integer(), (target, other) => {\n${body}\n}));`;
const tape = (gen: string, body: string) =>
  `checkTape({ gen: (t) => { ${gen} }, prop: (${body} });`;
const chain = (depth: number, from: string) =>
  Arr.join(
    Arr.makeBy(
      depth,
      (i) => `const c${i} = ${i === 0 ? from : `c${i - 1}`};\n`
    ),
    ""
  );
export const last = (depth: number) => `c${depth - 1}`;
export const model = (o: {
  readonly init: string;
  readonly step: string;
  readonly check: string;
}) => `const picked = pick();
Verify.model({ spec: {
  init: () => (${o.init}),
  clone: (dst, src) => { dst.installed = src.installed; dst.target = src.target; },
  actions: (state, out) => { out.push(1); },
  step: (state, action, out) => { ${o.step} return true; },
  key: (state) => String(state.target),
  properties: [{ name: "installed", check: (state) => ${o.check} }],
} });`;

export type Case = (depth: number) => string;
const steps = (count: number, step: string) =>
  Arr.join(Arr.replicate(step, count), "\n");
type Callable = (...args: ReadonlyArray<unknown>) => unknown;
export const isCallable = (x: unknown): x is Callable =>
  typeof x === "function";
type RecVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | symbol
  | Callable
  | ReadonlyArray<RecVal>
  | { readonly [key: string]: RecVal };
export const isRecord = (x: unknown): x is Record<string, RecVal> =>
  (typeof x === "object" && x !== null) || isCallable(x);
const caseAt = <T>(cases: ReadonlyArray<T>, run: number): T =>
  Arr.getUnsafe(cases, run % cases.length);
export const scan = (source: string) =>
  Arr.map(
    collectDiagnostics({ source, filename: "suite.mbt.test.ts" }),
    ({ code, line }) => ({ code, line })
  );

export const sharedOps = { caseAt, chain, steps, tape };
