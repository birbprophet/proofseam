import { createHash } from "node:crypto";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import { badAx, joinCsv, sortStr, STD_AX } from "../types.ts";
import { scanOps } from "./scan.ts";
import {
  computeStatementHash,
  InspectedTheoremStatement,
  MAX_STATEMENT_CLOSURE_CONSTS,
  STATEMENT_INSPECT_SCHEMA_VERSION,
  StatementClosureEntry,
  StatementInspectParseError,
  StatementInspectReport,
  statementInspectSchemaOps,
  StatementSandboxTag,
} from "./schema.ts";

const { parseErr } = scanOps;
const { canonicalDefSorted, sortUnique } = statementInspectSchemaOps;
const RawThmLine = Schema.Struct({
  name: C.WellFormedString,
  module: C.WellFormedString,
  levelParams: Schema.Array(Schema.String),
  elaboratedType: Schema.String,
  rawType: Schema.String,
  axioms: Schema.Array(Schema.String),
  directReferences: Schema.Array(Schema.String),
});
type RawThmLine = typeof RawThmLine.Type;
const decThm = Schema.decodeUnknownResult(Schema.fromJsonString(RawThmLine));
const decDef = Schema.decodeUnknownResult(
  Schema.fromJsonString(StatementClosureEntry)
);
export const computeStatementReportDigest = (input: {
  readonly moduleName: string;
  readonly specHash: C.Sha256Digest;
  readonly toolchain: string;
  readonly theorems: ReadonlyArray<InspectedTheoremStatement>;
  readonly importedTheorems?:
    | ReadonlyArray<InspectedTheoremStatement>
    | undefined;
  readonly expectedAxioms?:
    | ReadonlyArray<InspectedTheoremStatement>
    | undefined;
  readonly closure: ReadonlyArray<StatementClosureEntry>;
}): C.Sha256Digest =>
  C.sha256Digest(
    C.canonicalJson({
      schema: STATEMENT_INSPECT_SCHEMA_VERSION,
      moduleName: input.moduleName,
      specHash: input.specHash,
      toolchain: input.toolchain,
      theorems: Arr.map(
        Arr.sortWith(input.theorems, (t) => t.name, Order.String),
        (t) => ({
          name: t.name,
          statementHash: t.statementHash,
          transitiveClosureHash: t.transitiveClosureHash,
        })
      ),
      ...(input.importedTheorems === undefined
        ? {}
        : {
            importedTheorems: Arr.map(
              Arr.sortWith(input.importedTheorems, (t) => t.name, Order.String),
              (t) => ({
                module: t.module,
                name: t.name,
                statementHash: t.statementHash,
                transitiveClosureHash: t.transitiveClosureHash,
              })
            ),
          }),
      ...(input.expectedAxioms === undefined
        ? {}
        : {
            expectedAxioms: Arr.map(
              Arr.sortWith(input.expectedAxioms, (t) => t.name, Order.String),
              (t) => [
                t.module,
                t.name,
                t.statementHash,
                t.transitiveClosureHash,
              ]
            ),
          }),
      closureCount: input.closure.length,
    })
  );
const computeClosureForTheorem = (
  directRefs: ReadonlyArray<string>,
  byName: ReadonlyMap<string, StatementClosureEntry>
): Result.Result<Array<StatementClosureEntry>, StatementInspectParseError> => {
  const seen = new Set<string>();
  const todo = [...directRefs];
  const entries: Array<StatementClosureEntry> = [];
  for (let i = 0; i < todo.length; i += 1) {
    const name = todo[i] ?? "";
    if (seen.has(name)) continue;
    const entry = byName.get(name);
    if (entry === undefined)
      return Result.fail(
        parseErr(
          "spoofing",
          `Statement closure missing referenced constant: ${name}`
        )
      );
    seen.add(name);
    entries.push(entry);
    if (entries.length > MAX_STATEMENT_CLOSURE_CONSTS)
      return Result.fail(
        parseErr(
          "budget-exceeded",
          `Statement transitive closure exceeds ${String(MAX_STATEMENT_CLOSURE_CONSTS)} constants`
        )
      );
    for (const ref of entry.references) {
      if (!seen.has(ref)) todo.push(ref);
    }
  }
  return Result.succeed(Arr.sortWith(entries, (e) => e.name, Order.String));
};
export const statementClosure = (input: {
  readonly directRefs: ReadonlyArray<string>;
  readonly byName: ReadonlyMap<string, StatementClosureEntry>;
}) => computeClosureForTheorem(input.directRefs, input.byName);
export interface ParseStatementInspectorInput {
  readonly output: string;
  readonly nonce: string;
  readonly expectedVersion: string;
  readonly toolchain: string;
  readonly moduleName: string;
  readonly specHash: C.Sha256Digest;
  readonly closureModules: ReadonlyArray<string>;
  readonly stdAllowedPrefixes: ReadonlyArray<string>;
  readonly metaRoots?: ReadonlySet<string> | undefined;
  readonly expectedAxioms?: ReadonlyArray<string> | undefined;
  readonly requestedTheorems?: ReadonlyArray<string> | undefined;
  readonly includeImports?: boolean | undefined;
  readonly sandbox: StatementSandboxTag;
  readonly memGuard: string;
}
const isStdAllowed = (m: string, prefixes: ReadonlyArray<string>) =>
  m === "Init" ||
  Str.startsWith("Init.")(m) ||
  Arr.some(prefixes, (p) => m === p || Str.startsWith(`${p}.`)(m));
export const parseStatementInspectorOutput = (
  input: ParseStatementInspectorInput
): Result.Result<StatementInspectReport, StatementInspectParseError> => {
  const norm = Str.replace(/\r\n?/gu, "\n")(input.output);
  if (!Str.endsWith("\n")(norm))
    return Result.fail(parseErr("spoofing", "Inspector output truncated"));
  const lines = Str.split("\n")(Str.slice(0, -1)(norm));
  if (
    lines[0] !== `${input.nonce}:START:${input.expectedVersion}` ||
    lines[lines.length - 1] !== `${input.nonce}:END`
  )
    return Result.fail(
      parseErr("spoofing", "Inspector framing spoofing or version mismatch")
    );
  const closureSet = new Set(input.closureModules);
  const seenMods = new Set<string>();
  const rawThms: Array<RawThmLine> = [];
  const seenThms = new Set<string>();
  const rawAxioms: Array<RawThmLine> = [];
  const seenAxioms = new Set<string>();
  const defs = new Map<string, StatementClosureEntry>();
  const [modPrefix, thmPrefix, axmPrefix, defPrefix] = [
    `${input.nonce}:MOD:`,
    `${input.nonce}:THM:`,
    `${input.nonce}:AXM:`,
    `${input.nonce}:DEF:`,
  ];
  const extraAx = new Set(
    Arr.filter(input.expectedAxioms ?? [], (a) => !STD_AX.has(a))
  );
  const badAxioms = new Set<string>();
  const checkAxioms = (label: string, axs: ReadonlyArray<string>) => {
    for (const ax of axs) {
      if (badAx(ax))
        return parseErr(
          "unexpected-axiom",
          `${label} depends on forbidden axiom ${ax}`
        );
      if (!STD_AX.has(ax) && !extraAx.has(ax)) badAxioms.add(ax);
    }
    return undefined;
  };
  let phase: "mod" | "thm" | "axm" | "def" = "mod";
  for (let i = 1; i < lines.length - 1; i += 1) {
    const line = lines[i] ?? "";
    if (Str.startsWith(modPrefix)(line)) {
      if (phase !== "mod")
        return Result.fail(parseErr("spoofing", "Out-of-order MOD line"));
      const mod = Str.slice(modPrefix.length)(line);
      if (closureSet.has(mod)) seenMods.add(mod);
      else if (!isStdAllowed(mod, input.stdAllowedPrefixes))
        return Result.fail(
          parseErr("unaudited-import", `Unaudited module in closure: ${mod}`)
        );
      continue;
    }
    if (Str.startsWith(thmPrefix)(line)) {
      if (phase === "axm" || phase === "def")
        return Result.fail(parseErr("spoofing", "Out-of-order THM line"));
      phase = "thm";
      const parsed = decThm(Str.slice(thmPrefix.length)(line));
      if (Result.isFailure(parsed))
        return Result.fail(
          parseErr(
            "spoofing",
            `Malformed THM payload: ${parsed.failure.message}`
          )
        );
      const thm = parsed.success;
      const isImported =
        input.includeImports === true && closureSet.has(thm.module);
      if (thm.module !== input.moduleName && !isImported)
        return Result.fail(
          parseErr("spoofing", `Theorem module mismatch: ${thm.module}`)
        );
      if (seenThms.has(thm.name))
        return Result.fail(
          parseErr("spoofing", `Duplicate theorem entry: ${thm.name}`)
        );
      seenThms.add(thm.name);
      const axErrFound = checkAxioms(`Theorem ${thm.name}`, thm.axioms);
      if (axErrFound !== undefined) return Result.fail(axErrFound);
      rawThms.push({
        ...thm,
        axioms: sortUnique(thm.axioms),
        directReferences: sortUnique(thm.directReferences),
      });
      continue;
    }
    if (Str.startsWith(axmPrefix)(line)) {
      if (phase === "def")
        return Result.fail(parseErr("spoofing", "Out-of-order AXM line"));
      phase = "axm";
      const parsed = decThm(Str.slice(axmPrefix.length)(line));
      if (Result.isFailure(parsed))
        return Result.fail(
          parseErr(
            "spoofing",
            `Malformed AXM payload: ${parsed.failure.message}`
          )
        );
      const axiom = parsed.success;
      if (
        STD_AX.has(axiom.name) ||
        !closureSet.has(axiom.module) ||
        !axiom.axioms.includes(axiom.name)
      )
        return Result.fail(
          parseErr("spoofing", `Inconsistent axiom entry: ${axiom.name}`)
        );
      if (seenThms.has(axiom.name) || seenAxioms.has(axiom.name))
        return Result.fail(
          parseErr("spoofing", `Duplicate axiom entry: ${axiom.name}`)
        );
      seenAxioms.add(axiom.name);
      const axErrFound = checkAxioms(`Axiom ${axiom.name}`, axiom.axioms);
      if (axErrFound !== undefined) return Result.fail(axErrFound);
      rawAxioms.push({
        ...axiom,
        axioms: sortUnique(axiom.axioms),
        directReferences: sortUnique(axiom.directReferences),
      });
      continue;
    }
    if (Str.startsWith(defPrefix)(line)) {
      phase = "def";
      const parsed = decDef(Str.slice(defPrefix.length)(line));
      if (Result.isFailure(parsed))
        return Result.fail(
          parseErr(
            "spoofing",
            `Malformed DEF payload: ${parsed.failure.message}`
          )
        );
      const def = parsed.success;
      if (defs.has(def.name))
        return Result.fail(
          parseErr("spoofing", `Duplicate closure entry: ${def.name}`)
        );
      if (
        def.kind === "opaque" &&
        closureSet.has(def.module) &&
        input.metaRoots?.has(Str.split(".")(def.module)[0]) !== true
      )
        return Result.fail(
          parseErr(
            "opaque-declaration",
            `Opaque declaration forbidden: ${def.name}`
          )
        );
      const axErrFound = checkAxioms(`Definition ${def.name}`, def.axioms);
      if (axErrFound !== undefined) return Result.fail(axErrFound);
      defs.set(def.name, {
        ...def,
        axioms: sortUnique(def.axioms),
        references: sortUnique(def.references),
      });
      continue;
    }
    return Result.fail(
      parseErr("spoofing", "Unexpected inspector output line")
    );
  }
  if (seenMods.size !== closureSet.size)
    return Result.fail(parseErr("spoofing", "Module closure mismatch"));
  if (rawThms.length === 0)
    return Result.fail(
      parseErr(
        "missing-theorem",
        `No theorems returned for ${input.moduleName}`
      )
    );
  if (input.requestedTheorems !== undefined)
    for (const reqName of input.requestedTheorems)
      if (!seenThms.has(reqName))
        return Result.fail(
          parseErr(
            "missing-theorem",
            `Requested theorem ${reqName} missing from inspector output`
          )
        );
  if (badAxioms.size > 0)
    return Result.fail(
      parseErr(
        "unexpected-axiom",
        `Unexpected Lean axioms: ${joinCsv(sortStr([...badAxioms]))}`
      )
    );
  const unstated = Arr.filter(
    sortUnique(Arr.flatMap(rawThms, (t) => t.axioms)),
    (ax) => !STD_AX.has(ax) && !seenAxioms.has(ax)
  );
  if (unstated.length > 0)
    return Result.fail(
      parseErr("spoofing", `Axioms without a stated type: ${joinCsv(unstated)}`)
    );
  if (defs.size > MAX_STATEMENT_CLOSURE_CONSTS)
    return Result.fail(
      parseErr(
        "budget-exceeded",
        `Statement transitive closure exceeds ${String(MAX_STATEMENT_CLOSURE_CONSTS)} constants`
      )
    );
  const defJson = new Map<string, string>();
  for (const [defName, defEntry] of defs)
    defJson.set(defName, canonicalDefSorted(defEntry));
  const prefixHashers = new Map<string, ReturnType<typeof createHash>>();
  const stated: Array<InspectedTheoremStatement> = [];
  for (const thm of Arr.sortWith(
    [...rawThms, ...rawAxioms],
    (t) => t.name,
    Order.String
  )) {
    const closureRes = computeClosureForTheorem(thm.directReferences, defs);
    if (Result.isFailure(closureRes)) return Result.fail(closureRes.failure);
    const closureDefs = closureRes.success;
    const closureNames = Arr.map(closureDefs, (d) => d.name);
    const closureKey = C.canonicalJson(closureNames);
    const cachedBase = prefixHashers.get(closureKey);
    let hasher: ReturnType<typeof createHash>;
    if (cachedBase !== undefined) {
      hasher = cachedBase.copy();
    } else {
      const fresh = createHash("sha256");
      fresh.update('{"definitions":[');
      let first = true;
      for (const d of closureDefs) {
        if (!first) fresh.update(",");
        first = false;
        fresh.update(defJson.get(d.name) ?? canonicalDefSorted(d));
      }
      fresh.update('],"schema":"statement-inspect-closure/1","theorem":');
      prefixHashers.set(closureKey, fresh);
      hasher = fresh.copy();
    }
    hasher.update(
      C.canonicalJson({
        name: thm.name,
        levelParams: [...thm.levelParams],
        rawType: thm.rawType,
        axioms: thm.axioms,
      })
    );
    hasher.update(',"toolchain":');
    hasher.update(C.canonicalJson(input.toolchain));
    hasher.update("}");
    const transitiveClosureHash: C.Sha256Digest = `sha256:${hasher.digest("hex")}`;
    stated.push({
      name: thm.name,
      module: thm.module,
      levelParams: [...thm.levelParams],
      elaboratedType: thm.elaboratedType,
      rawType: thm.rawType,
      statementHash: computeStatementHash({
        name: thm.name,
        levelParams: thm.levelParams,
        rawType: thm.rawType,
      }),
      transitiveClosureHash,
      axioms: [...thm.axioms],
      directReferences: [...thm.directReferences],
      closureNames,
    });
  }
  const theorems = Arr.filter(stated, (t) => !seenAxioms.has(t.name));
  const axioms = Arr.filter(stated, (t) => seenAxioms.has(t.name));
  const expectedAxioms = Arr.isArrayNonEmpty(axioms) ? axioms : undefined;
  const own = Arr.filter(theorems, (t) => t.module === input.moduleName);
  const imported = Arr.filter(theorems, (t) => t.module !== input.moduleName);
  const importedTheorems = Arr.isArrayNonEmpty(imported) ? imported : undefined;
  const closure = Arr.sortWith([...defs.values()], (d) => d.name, Order.String);
  return Result.succeed({
    schemaVersion: STATEMENT_INSPECT_SCHEMA_VERSION,
    moduleName: input.moduleName,
    specHash: input.specHash,
    toolchain: input.toolchain,
    backend: "lean4",
    zeroCache: true,
    cacheBypassed: true,
    cacheHits: 0,
    sandbox: input.sandbox,
    memGuard: input.memGuard,
    theorems: own,
    ...(importedTheorems === undefined ? {} : { importedTheorems }),
    ...(expectedAxioms === undefined ? {} : { expectedAxioms }),
    closure,
    reportDigest: computeStatementReportDigest({
      moduleName: input.moduleName,
      specHash: input.specHash,
      toolchain: input.toolchain,
      theorems: own,
      importedTheorems,
      expectedAxioms,
      closure,
    }),
  });
};
export const formatStatementInspectReport = (
  report: StatementInspectReport
): string => {
  const imported = report.importedTheorems ?? [];
  const importedCount =
    imported.length === 0 ? "" : `${String(imported.length)} imported, `;
  const lines: Array<string> = [
    `verify --show: ${report.moduleName} (${String(report.theorems.length)} theorem${report.theorems.length === 1 ? "" : "s"}, ${importedCount}${String(report.closure.length)} closure defs)`,
    `  toolchain: ${report.toolchain} | sandbox: ${report.sandbox} | mem: ${report.memGuard}`,
    `  cacheBypassed: true | cacheHits: 0 | zeroCache: true`,
    `  specHash: ${report.specHash}`,
    `  reportDigest: ${report.reportDigest}`,
  ];
  const axioms = report.expectedAxioms ?? [];
  const axiomNames = new Set(Arr.map(axioms, (axiom) => axiom.name));
  for (const thm of [...report.theorems, ...imported, ...axioms]) {
    lines.push(
      ``,
      `${axiomNames.has(thm.name) ? "axiom" : "theorem"} ${thm.name}${thm.module === report.moduleName ? "" : ` (${thm.module})`}`,
      `  statementHash: ${thm.statementHash}`,
      `  transitiveClosureHash: ${thm.transitiveClosureHash}`,
      `  axioms: ${thm.axioms.length === 0 ? "none" : joinCsv(thm.axioms)}`,
      `  elaboratedType: ${thm.elaboratedType}`,
      `  closure (${String(thm.closureNames.length)}): ${thm.closureNames.length === 0 ? "none" : joinCsv(thm.closureNames)}`
    );
  }
  const localDefs = Arr.filter(
    report.closure,
    (d) => d.module === report.moduleName
  );
  const importedDefs = Arr.filter(
    report.closure,
    (d) => d.module !== report.moduleName
  );
  if (localDefs.length > 0) {
    lines.push(``, `local closure definitions (${String(localDefs.length)}):`);
    for (const d of localDefs) {
      lines.push(`  ${d.kind} ${d.name} : ${d.elaboratedType}`);
      if (d.elaboratedValue !== null) lines.push(`    := ${d.elaboratedValue}`);
    }
  }
  if (importedDefs.length > 0) {
    lines.push(
      ``,
      `imported closure definitions (${String(importedDefs.length)}):`
    );
    for (const d of importedDefs) {
      lines.push(`  ${d.kind} ${d.name} (${d.module}) : ${d.elaboratedType}`);
      if (d.elaboratedValue !== null) lines.push(`    := ${d.elaboratedValue}`);
    }
  }
  return Arr.join(lines, "\n");
};
