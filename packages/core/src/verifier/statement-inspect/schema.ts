import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";

import * as C from "../../contract/index.ts";
import { sortStr } from "../types.ts";

export const STATEMENT_INSPECT_SCHEMA_VERSION = "statement-inspect/1" as const;
export const MAX_STATEMENT_CLOSURE_CONSTS = 4_096;

export const StatementConstantKind = Schema.Literals([
  "theorem",
  "def",
  "abbrev",
  "opaque",
  "axiom",
  "inductive",
  "constructor",
  "recursor",
  "quot",
]);
export type StatementConstantKind = typeof StatementConstantKind.Type;

export const StatementSandboxTag = Schema.Literals([
  "sandbox-exec",
  "bwrap",
  "none",
]);
export type StatementSandboxTag = typeof StatementSandboxTag.Type;

export const StatementClosureEntry = Schema.Struct({
  name: C.WellFormedString,
  module: C.WellFormedString,
  kind: StatementConstantKind,
  levelParams: Schema.Array(Schema.String),
  elaboratedType: Schema.String,
  rawType: Schema.String,
  elaboratedValue: Schema.NullOr(Schema.String),
  rawValue: Schema.NullOr(Schema.String),
  axioms: Schema.Array(Schema.String),
  references: Schema.Array(Schema.String),
});
export type StatementClosureEntry = typeof StatementClosureEntry.Type;

export const InspectedTheoremStatement = Schema.Struct({
  name: C.WellFormedString,
  module: C.WellFormedString,
  levelParams: Schema.Array(Schema.String),
  elaboratedType: Schema.String,
  rawType: Schema.String,
  statementHash: C.Sha256Digest,
  transitiveClosureHash: C.Sha256Digest,
  axioms: Schema.Array(Schema.String),
  directReferences: Schema.Array(Schema.String),
  closureNames: Schema.Array(Schema.String),
});
export type InspectedTheoremStatement = typeof InspectedTheoremStatement.Type;

export const StatementInspectReport = Schema.Struct({
  schemaVersion: Schema.Literal(STATEMENT_INSPECT_SCHEMA_VERSION),
  moduleName: C.WellFormedString,
  specHash: C.Sha256Digest,
  toolchain: C.WellFormedString,
  backend: Schema.Literal("lean4"),
  zeroCache: Schema.Literal(true),
  cacheBypassed: Schema.Literal(true),
  cacheHits: Schema.Literal(0),
  sandbox: StatementSandboxTag,
  memGuard: Schema.String,
  theorems: Schema.Array(InspectedTheoremStatement),
  importedTheorems: Schema.optionalKey(
    Schema.NonEmptyArray(InspectedTheoremStatement)
  ),
  expectedAxioms: Schema.optionalKey(
    Schema.NonEmptyArray(InspectedTheoremStatement)
  ),
  closure: Schema.Array(StatementClosureEntry),
  reportDigest: C.Sha256Digest,
});
export type StatementInspectReport = typeof StatementInspectReport.Type;

export const StatementInspectRequest = Schema.Struct({
  moduleName: C.WellFormedString,
  sourcePath: C.WellFormedString,
  theorems: Schema.optionalKey(Schema.Array(C.WellFormedString)),
  specHash: Schema.optionalKey(C.WellFormedString),
  includeImports: Schema.optionalKey(Schema.Boolean),
});
export type StatementInspectRequest = typeof StatementInspectRequest.Type;

export const StatementInspectErrorCode = Schema.Literals([
  "missing-theorem",
  "forbidden-syntax",
  "opaque-declaration",
  "unexpected-axiom",
  "unaudited-import",
  "unresolved-dependency",
  "budget-exceeded",
  "spoofing",
  "invalid-input",
]);
export type StatementInspectErrorCode = typeof StatementInspectErrorCode.Type;

export class StatementInspectParseError extends Schema.TaggedError<
  StatementInspectParseError,
  { readonly brand: unique symbol }
>()("StatementInspectParseError", {
  code: StatementInspectErrorCode,
  message: Schema.String,
}) {}

const sortUnique = (xs: ReadonlyArray<string>) => Arr.dedupe(sortStr(xs));

export const computeStatementHash = (input: {
  readonly name: string;
  readonly levelParams: ReadonlyArray<string>;
  readonly rawType: string;
}): C.Sha256Digest =>
  C.sha256Digest(
    C.canonicalJson({
      schema: "statement-inspect-stmt/1",
      name: input.name,
      levelParams: [...input.levelParams],
      rawType: input.rawType,
    })
  );

const canonicalDefSorted = (d: StatementClosureEntry): string =>
  C.canonicalJson({
    name: d.name,
    module: d.module,
    kind: d.kind,
    levelParams: [...d.levelParams],
    rawType: d.rawType,
    rawValue: d.rawValue,
    axioms: d.axioms,
    references: d.references,
  });

const canonicalDef = (d: StatementClosureEntry): string =>
  C.canonicalJson({
    name: d.name,
    module: d.module,
    kind: d.kind,
    levelParams: [...d.levelParams],
    rawType: d.rawType,
    rawValue: d.rawValue,
    axioms: sortUnique(d.axioms),
    references: sortUnique(d.references),
  });

export const computeTransitiveClosureHash = (input: {
  readonly toolchain: string;
  readonly name: string;
  readonly levelParams: ReadonlyArray<string>;
  readonly rawType: string;
  readonly axioms: ReadonlyArray<string>;
  readonly definitions: ReadonlyArray<StatementClosureEntry>;
}): C.Sha256Digest => {
  const ordered = Arr.sortWith(input.definitions, (d) => d.name, Order.String);
  let defsJson = "";
  for (let i = 0; i < ordered.length; i += 1) {
    const d = ordered[i];
    if (d === undefined) continue;
    if (i > 0) defsJson += ",";
    defsJson += canonicalDef(d);
  }
  const thmJson = C.canonicalJson({
    name: input.name,
    levelParams: [...input.levelParams],
    rawType: input.rawType,
    axioms: sortUnique(input.axioms),
  });
  return C.sha256Digest(
    `{"definitions":[${defsJson}],"schema":"statement-inspect-closure/1","theorem":${thmJson},"toolchain":${C.canonicalJson(input.toolchain)}}`
  );
};

export const statementInspectSchemaOps = {
  canonicalDefSorted,
  sortUnique,
};
