import { createHash } from "node:crypto";

import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { isBoundedLeanOption, isSafeLeanOption } from "./lean-driver.ts";
import { badAx, joinCsv, sortStr, STD_AX } from "./types.ts";

export { OLEAN_EXTENSIONS } from "./lean-driver.ts";
export { OLEAN_CODES } from "./types.ts";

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

const parseErr = (code: StatementInspectErrorCode, message: string) =>
  StatementInspectParseError.make({ code, message });

const FORBIDDEN_TOKENS = new Set([
  "sorry",
  "admit",
  "unsafe",
  "partial",
  "opaque",
  "meta",
  "native_decide",
  "bv_decide",
  "bv_decide?",
  "bv_decide_push",
  "bv_check",
  "include_str",
  "dbg_trace",
  "run_tac",
  "run_meta",
  "run_elab",
  "run_cmd",
  "elab",
  "elab_rules",
  "macro",
  "macro_rules",
  "syntax",
  "notation",
  "infix",
  "infixl",
  "infixr",
  "prefix",
  "postfix",
  "initialize",
  "builtin_initialize",
  "implemented_by",
  "extern",
  "set_option",
  "println!",
  "panic!",
  "assert!",
  "debug_assert!",
  "unreachable!",
  "#eval",
  "#print",
  "#check",
]);
const FORBIDDEN_IDENTS = new Set([
  "sorry",
  "sorryAx",
  "IO",
  "BaseIO",
  "EIO",
  "EST",
  "System",
  "Lean",
  "Lake",
  "Macro",
  "dbgTrace",
  "dbgTraceVal",
  "dbgTraceIfShared",
  "dbgStackTrace",
  "dbgStackTraceIf",
  "dbgSleep",
  "unsafeIO",
  "unsafeBaseIO",
  "unsafeEIO",
  "unsafeCast",
  "println",
  "panic",
  "ofReduceBool",
  "ofReduceNat",
  "trustCompiler",
  "native",
]);

const isIdentStart = (ch: string) => /[\p{L}_#]/u.test(ch);
const isIdentCont = (ch: string) => /[\p{L}\p{N}_'!?]/u.test(ch);
const GUIL_IDENT_RE = /^[\p{L}_][\p{L}\p{N}_'!?]*$/u;
const checkIdentToken = (
  tok: string,
  path: string
): StatementInspectParseError | undefined => {
  const parts = Str.split(".")(tok);
  let code: StatementInspectErrorCode | undefined;
  if (tok === "opaque") code = "opaque-declaration";
  else if (
    FORBIDDEN_TOKENS.has(tok) ||
    Arr.some(parts, (x) => FORBIDDEN_IDENTS.has(x))
  )
    code = "forbidden-syntax";
  else if (Arr.some(parts, badAx)) code = "unexpected-axiom";
  return code === undefined
    ? undefined
    : parseErr(code, `Forbidden identifier ${tok} in ${path}`);
};

const TRIVIA_RE = /[ \t\r\n]+|--[^\n]*/y;
const OPTION_NAME_RE = /[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*/y;
const OPTION_VALUE_RE = /(?:true|false)(?![\p{L}\p{N}_'!?.«])/uy;
const OPTION_NUMBER_RE = /[0-9]+(?![\p{L}\p{N}_'!?.«])/uy;
const matchAt = (r: RegExp, raw: string, at: number) => {
  r.lastIndex = at;
  return r.exec(raw)?.[0];
};
const skipTrivia = (raw: string, from: number): number => {
  let i = from;
  for (;;) {
    const plain = matchAt(TRIVIA_RE, raw, i);
    if (plain !== undefined) i += plain.length;
    else if (Str.startsWith("/-")(Str.slice(i, i + 2)(raw))) {
      let depth = 0;
      do {
        const pair = Str.slice(i, i + 2)(raw);
        if (pair === "") return i;
        if (pair === "/-") depth += 1;
        else if (pair === "-/") depth -= 1;
        i += pair === "/-" || pair === "-/" ? 2 : 1;
      } while (depth > 0);
    } else return i;
  }
};
const safeOptionEnd = (raw: string, from: number): number | undefined => {
  const nameAt = skipTrivia(raw, from);
  const name = matchAt(OPTION_NAME_RE, raw, nameAt);
  if (name === undefined) return undefined;
  const nameEnd = nameAt + name.length;
  const valueAt = skipTrivia(raw, nameEnd);
  const digits = matchAt(OPTION_NUMBER_RE, raw, valueAt);
  if (digits !== undefined)
    return isBoundedLeanOption({ name, digits })
      ? valueAt + digits.length
      : undefined;
  const value = matchAt(OPTION_VALUE_RE, raw, valueAt);
  if (value === undefined || valueAt === nameEnd) return undefined;
  return isSafeLeanOption({ name, value: value === "true" })
    ? valueAt + value.length
    : undefined;
};

export const scanStatementSource = ({
  raw,
  path,
}: {
  readonly raw: string;
  readonly path: string;
}): Result.Result<void, StatementInspectParseError> => {
  if (raw.length > 1_048_576 || Str.includes("\0")(raw))
    return Result.fail(parseErr("invalid-input", `Invalid file: ${path}`));
  let i = 0;
  let prevWasIdent = false;
  while (i < raw.length) {
    const [ch, nx] = [raw[i] ?? "", raw[i + 1] ?? ""];
    if (ch === " " || ch === "\t" || ch === "\r" || ch === "\n") {
      i += 1;
      prevWasIdent = false;
      continue;
    }
    if (ch === "-" && nx === "-") {
      while (i < raw.length && raw[i] !== "\n") i += 1;
      prevWasIdent = false;
      continue;
    }
    if (ch === "/" && nx === "-") {
      let depth = 1;
      i += 2;
      while (i < raw.length && depth > 0) {
        const [c0, c1] = [raw[i] ?? "", raw[i + 1] ?? ""];
        if (c0 === "/" && c1 === "-") {
          depth += 1;
          i += 2;
        } else if (c0 === "-" && c1 === "/") {
          depth -= 1;
          i += 2;
        } else i += 1;
      }
      if (depth > 0)
        return Result.fail(
          parseErr("forbidden-syntax", `Unterminated block comment in ${path}`)
        );
      prevWasIdent = false;
      continue;
    }
    if (ch === "r" && !prevWasIdent) {
      let hashes = 0;
      let j = i + 1;
      while (j < raw.length && raw[j] === "#") {
        hashes += 1;
        j += 1;
      }
      if (raw[j] === '"') {
        const closer = `"${Str.repeat(hashes)("#")}`;
        const relEnd = Str.indexOf(closer)(Str.slice(j + 1)(raw));
        if (Option.isNone(relEnd))
          return Result.fail(
            parseErr("forbidden-syntax", `Unterminated raw string in ${path}`)
          );
        i = j + 1 + relEnd.value + closer.length;
        prevWasIdent = false;
        continue;
      }
    }
    if (ch === '"') {
      i += 1;
      let closed = false;
      while (i < raw.length) {
        const sc = raw[i] ?? "";
        if (sc === "\\") {
          i += 2;
          continue;
        }
        i += 1;
        if (sc === '"') {
          closed = true;
          break;
        }
      }
      if (!closed)
        return Result.fail(
          parseErr("forbidden-syntax", `Unterminated string literal in ${path}`)
        );
      prevWasIdent = false;
      continue;
    }
    if (ch === "'" && !prevWasIdent) {
      i += 1;
      while (i < raw.length) {
        const cc = raw[i] ?? "";
        if (cc === "\\") {
          i += 2;
          continue;
        }
        i += 1;
        if (cc === "'") break;
      }
      prevWasIdent = false;
      continue;
    }
    if (ch === "«") {
      const rel = Str.indexOf("»")(Str.slice(i + 1)(raw));
      const close = Option.isNone(rel) ? -1 : i + 1 + rel.value;
      const body = close < 0 ? "" : Str.slice(i + 1, close)(raw);
      if (close < 0 || !GUIL_IDENT_RE.test(body))
        return Result.fail(
          parseErr("forbidden-syntax", `Forbidden guillemet in ${path}`)
        );
      const err = checkIdentToken(body, path);
      if (err !== undefined) return Result.fail(err);
      i = close + 1;
      prevWasIdent = true;
      continue;
    }
    if (ch === "»")
      return Result.fail(
        parseErr("forbidden-syntax", `Guillemet forbidden in ${path}`)
      );
    if (isIdentStart(ch)) {
      const start = i;
      i += 1;
      while (i < raw.length) {
        const cc = raw[i] ?? "";
        if (isIdentCont(cc)) i += 1;
        else if (cc === "." && isIdentStart(raw[i + 1] ?? "")) i += 2;
        else break;
      }
      const tok = Str.slice(start, i)(raw);
      const optionEnd =
        tok === "set_option" ? safeOptionEnd(raw, i) : undefined;
      if (optionEnd !== undefined) {
        i = optionEnd;
        prevWasIdent = true;
        continue;
      }
      const err = checkIdentToken(tok, path);
      if (err !== undefined) return Result.fail(err);
      prevWasIdent = true;
      continue;
    }
    i += 1;
    prevWasIdent = false;
  }
  return Result.void;
};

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

export const buildStatementInspectorSource = (
  stdAllowedPrefixes: ReadonlyArray<string>
): string => {
  const stdList = Arr.join(
    Arr.map(stdAllowedPrefixes, (p) => `\`${p}`),
    ", "
  );
  return `import Lean.Environment
import Lean.PrettyPrinter
open Lean Meta

private local instance : MonadEnv (ReaderT Environment IO) := ⟨read, fun _ => pure ()⟩

def stdOk (m : Name) : Bool :=
  (\`Init).isPrefixOf m || ([${stdList}] : List Name).any (·.isPrefixOf m)

def metaRoots : List Name := []
def isMetaModule (m : Name) : Bool := metaRoots.any (·.isPrefixOf m)

def isForbiddenAx (n : Name) : Bool :=
  let s := n.toString
  (n matches .str _ "sorryAx") || s == "Lean.ofReduceBool" || s == "Lean.ofReduceNat" ||
    s == "Lean.trustCompiler" || (s.splitOn ".").contains "_native"

def isIndAux (env : Environment) : Name → Bool
  | .str p s =>
    ("noConfusionType ctorIdx ctorElimType elim ofNat mk inj injEq sizeOf_spec _sizeOf_1 _sizeOf_inst _flat_ctor".splitOn " ").contains s &&
      match env.find? p with
      | some (.inductInfo _) => true
      | some (.ctorInfo _) => true
      | _ => false
  | _ => false

def dieCode {α : Type} (code : String) (msg : String) : IO α :=
  throw <| IO.userError s!"{code} {msg}"

def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc seg => Name.mkStr acc seg) Name.anonymous

def constKind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo di => match di.hints with | .abbrev => "abbrev" | _ => "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

partial def normExprMemo (memo : IO.Ref (ExprMap String)) (e : Expr) : IO (Except String String) := do
  if let some s := (← memo.get)[e]? then return .ok s
  let res ← match e with
    | .bvar i => pure (.ok s!"B{i}")
    | .sort u => pure (.ok s!"S({u})")
    | .const n ls => pure (.ok s!"C({n},{ls})")
    | .app f a => do
      match ← normExprMemo memo f with
      | .error err => pure (.error err)
      | .ok fs =>
        match ← normExprMemo memo a with
        | .error err => pure (.error err)
        | .ok as => pure (.ok s!"A({fs},{as})")
    | .lam _ t b _ => do
      match ← normExprMemo memo t with
      | .error err => pure (.error err)
      | .ok ts =>
        match ← normExprMemo memo b with
        | .error err => pure (.error err)
        | .ok bs => pure (.ok s!"L({ts},{bs})")
    | .forallE _ t b _ => do
      match ← normExprMemo memo t with
      | .error err => pure (.error err)
      | .ok ts =>
        match ← normExprMemo memo b with
        | .error err => pure (.error err)
        | .ok bs => pure (.ok s!"F({ts},{bs})")
    | .letE _ t v b _ => do
      match ← normExprMemo memo t with
      | .error err => pure (.error err)
      | .ok ts =>
        match ← normExprMemo memo v with
        | .error err => pure (.error err)
        | .ok vs =>
          match ← normExprMemo memo b with
          | .error err => pure (.error err)
          | .ok bs => pure (.ok s!"E({ts},{vs},{bs})")
    | .lit (.natVal n) => pure (.ok s!"N{n}")
    | .lit (.strVal s) => pure (.ok s!"Q{s.toUTF8.toList}")
    | .mdata _ inner => normExprMemo memo inner
    | .proj n i inner => do
      match ← normExprMemo memo inner with
      | .error err => pure (.error err)
      | .ok is => pure (.ok s!"P({n},{i},{is})")
    | .fvar _ => pure (.error "unexpected fvar in kernel expression")
    | .mvar _ => pure (.error "unexpected mvar in kernel expression")
  if let .ok s := res then
    memo.modify (·.insert e s)
  return res

def ppExprFull (env : Environment) (e : Expr) : IO String := do
  let opts := Options.empty
    |>.setBool \`pp.all true
    |>.setBool \`pp.notation false
    |>.setBool \`pp.fullNames true
    |>.setBool \`pp.explicit true
    |>.setBool \`pp.universes true
    |>.setBool \`pp.mvars false
    |>.setBool \`pp.unicode.fun false
    |>.setBool \`pp.proofs true
    |>.setBool \`pp.deepTerms true
  let m : MetaM String := do
    let fmt ← ppExpr e
    pure (fmt.pretty 100000)
  match ← ((m.run {} {}).run { fileName := "", fileMap := default, options := opts } { env }).toIO' with
  | .ok ((s, _), _) => pure s
  | .error err => dieCode "process-failed" (← err.toMessageData.toString)

def refsOfMemo (env : Environment) (memo : IO.Ref (Std.HashMap Name (List Name))) (c : Name) (ci : ConstantInfo) : IO (List Name) := do
  if let some rs := (← memo.get)[c]? then return rs
  let addRefs (s : NameSet) (e : Expr) : NameSet :=
    e.getUsedConstantsAsSet.foldl (fun acc n => acc.insert n) s
  let s : NameSet := match ci with
    | .defnInfo di => addRefs (addRefs {} di.type) di.value
    | .inductInfo ii =>
      let s1 := addRefs {} ii.type
      ii.ctors.foldl (fun acc ct =>
        let acc := acc.insert ct
        match env.find? ct with
        | some cti => addRefs acc cti.type
        | none => acc) s1
    | .thmInfo ti => addRefs {} ti.type
    | .opaqueInfo oi => addRefs {} oi.type
    | _ => addRefs {} ci.type
  let rs := s.toList.mergeSort (fun a b => a.toString <= b.toString)
  memo.modify (·.insert c rs)
  return rs

def modOf (env : Environment) (fallback : Name) (c : Name) : String :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]!.toString
  | none => fallback.toString

def toJsonArr (xs : List String) : Json :=
  Json.arr (xs.map Json.str).toArray

structure AxiomMemo where
  done : Std.HashMap Name (Array Name) := {}
  strings : Std.HashMap Name (List String) := {}
  idx : Std.HashMap Name Nat := {}
  low : Std.HashMap Name Nat := {}
  onStack : NameSet := {}
  stack : Array Name := #[]
  partialAx : Array NameSet := #[]
  nextIdx : Nat := 0

def axiomDirectDeps (env : Environment) (c : Name) : NameSet :=
  let add (s : NameSet) (e : Expr) : NameSet :=
    e.getUsedConstantsAsSet.foldl (fun acc n => acc.insert n) s
  match env.find? c with
  | some (.axiomInfo v) => add {} v.type
  | some (.defnInfo v) => add (add {} v.type) v.value
  | some (.thmInfo v) => add (add {} v.type) v.value
  | some (.opaqueInfo v) => add (add {} v.type) v.value
  | some (.quotInfo _) => {}
  | some (.ctorInfo v) => add {} v.type
  | some (.recInfo v) => add {} v.type
  | some (.inductInfo v) =>
    v.ctors.foldl (fun acc ct => acc.insert ct) (add {} v.type)
  | none => {}

partial def tarjanAxioms (env : Environment) (memo : IO.Ref AxiomMemo) (c : Name) : IO (Array Name) := do
  let m0 ← memo.get
  if let some axs := m0.done[c]? then return axs
  if m0.onStack.contains c then return #[]
  let myIdx := m0.nextIdx
  let framePos := m0.stack.size
  let myAx : NameSet := match env.find? c with
    | some (.axiomInfo _) => NameSet.empty.insert c
    | _ => {}
  memo.modify fun st => { st with
    idx := st.idx.insert c myIdx
    low := st.low.insert c myIdx
    onStack := st.onStack.insert c
    stack := st.stack.push c
    partialAx := st.partialAx.push myAx
    nextIdx := myIdx + 1
  }
  let deps := axiomDirectDeps env c
  for dep in deps do
    let dDone? ← do
      let st ← memo.get
      pure st.done[dep]?
    if let some dAxs := dDone? then
      memo.modify fun s => { s with
        partialAx := s.partialAx.modify framePos (fun acc => dAxs.foldl (fun a x => a.insert x) acc)
      }
    else
      let depInfo ← do
        let st ← memo.get
        pure (st.idx[dep]?, st.onStack.contains dep)
      match depInfo with
      | (some depIdx, true) =>
        memo.modify fun s =>
          let curLow := s.low[c]?.getD myIdx
          if depIdx < curLow then { s with low := s.low.insert c depIdx } else s
      | (some _, false) => pure ()
      | (none, _) =>
        let _ ← tarjanAxioms env memo dep
        let dDone2? ← do
          let st ← memo.get
          pure st.done[dep]?
        if let some dAxs := dDone2? then
          memo.modify fun s => { s with
            partialAx := s.partialAx.modify framePos (fun acc => dAxs.foldl (fun a x => a.insert x) acc)
          }
        else
          memo.modify fun s =>
            let depLow := s.low[dep]?.getD myIdx
            let curLow := s.low[c]?.getD myIdx
            if depLow < curLow then { s with low := s.low.insert c depLow } else s
  let stFinal ← memo.get
  let myLow := stFinal.low[c]?.getD myIdx
  if myLow == myIdx then
    let mut sccMembers : List Name := []
    let mut found : NameSet := {}
    let mut stPop := stFinal
    repeat
      let some v := stPop.stack.back? | break
      let va := stPop.partialAx.back?.getD {}
      stPop := { stPop with
        stack := stPop.stack.pop
        partialAx := stPop.partialAx.pop
        onStack := stPop.onStack.erase v
      }
      sccMembers := v :: sccMembers
      found := va.foldl (fun a x => a.insert x) found
      if v == c then break
    let axs := found.toArray.qsort Name.lt
    let done := sccMembers.foldl (fun d n => d.insert n axs) stPop.done
    memo.set { stPop with done }
    return axs
  return #[]

def axiomsOf (env : Environment) (memo : IO.Ref AxiomMemo) (c : Name) : IO (Array Name) :=
  tarjanAxioms env memo c

def collectAxMemo (env : Environment) (memo : IO.Ref AxiomMemo) (c : Name) : IO (List String) := do
  let axs ← axiomsOf env memo c
  for ax in axs do
    if isForbiddenAx ax then
      dieCode "unexpected-axiom" s!"{c} depends on forbidden axiom {ax}"
  if let some cached := (← memo.get).strings[c]? then return cached
  let out := (axs.toList.map toString).eraseDups.mergeSort (· <= ·)
  memo.modify fun m => { m with strings := m.strings.insert c out }
  pure out

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let nonce :: targetStr :: modCountStr :: rest := args
    | dieCode "invalid-input" "bad inspector arguments"
  let some modCount := modCountStr.toNat?
    | dieCode "invalid-input" "bad module count"
  if rest.length < modCount then
    dieCode "invalid-input" "truncated module list"
  let mods := rest.take modCount
  let withImports := rest.drop modCount == ["--imports"]
  let requested := if withImports then [] else rest.drop modCount
  let targetMod := parseName targetStr
  let env := (← importModules (mods.toArray.map fun m => { module := parseName m, importAll := true }) {} (loadExts := false)).setExporting false
  let modSet : NameSet := mods.foldl (fun s m => s.insert (parseName m)) {}
  for m in env.header.moduleNames do
    if !stdOk m && !modSet.contains m then
      dieCode "unaudited-import" s!"unaudited module {m}"
  for ms in mods do
    let mn := parseName ms
    if isMetaModule mn then continue
    let some idx := env.getModuleIdx? mn | dieCode "spoofing" s!"missing module {ms}"
    for c in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? c | dieCode "unresolved-dependency" s!"missing local constant {c}"
      match ci with
      | .opaqueInfo _ => dieCode "opaque-declaration" s!"opaque declaration forbidden: {c}"
      | _ => pure ()
      if isExtern env c then
        dieCode "forbidden-syntax" s!"extern declaration forbidden: {c}"
  let some targetIdx := env.getModuleIdx? targetMod
    | dieCode "spoofing" s!"missing target module {targetStr}"
  let targetConsts := env.header.moduleData[targetIdx.toNat]!.constNames
  let targetConstSet : NameSet := targetConsts.foldl (·.insert ·) {}
  let publicTheorems := fun (cs : Array Name) => cs.toList.filter fun c =>
    match env.find? c with
    | some (.thmInfo _) => !c.isInternal && !isPrivateName c && !isIndAux env c
    | _ => false
  let imported : List Name ←
    if withImports then
      let others ← (mods.filter (· != targetStr)).mapM fun ms => do
        let some idx := env.getModuleIdx? (parseName ms) | dieCode "spoofing" s!"missing module {ms}"
        if isMetaModule (parseName ms) then return []
        pure (publicTheorems env.header.moduleData[idx.toNat]!.constNames)
      pure others.flatten
    else pure []
  let targets : List Name ←
    if requested.isEmpty then
      let auto := publicTheorems targetConsts
      if auto.isEmpty && imported.isEmpty then
        dieCode "missing-theorem" s!"no public theorems found in {targetStr}"
      pure (auto ++ imported)
    else
      requested.mapM fun r => do
        let tn := parseName r
        if !targetConstSet.contains tn then
          dieCode "missing-theorem" s!"theorem {r} not found in {targetStr}"
        match env.find? tn with
        | some (.thmInfo _) => pure tn
        | some _ => dieCode "missing-theorem" s!"declaration {r} in {targetStr} is not a theorem"
        | none => dieCode "missing-theorem" s!"theorem {r} missing from environment"
  let targets := targets.eraseDups.mergeSort fun a b => a.toString <= b.toString
  IO.println s!"{nonce}:START:{Lean.versionString}"
  for m in env.header.moduleNames do
    if !(\`Init).isPrefixOf m then
      IO.println s!"{nonce}:MOD:{m}"
  let axMemo ← IO.mkRef ({} : AxiomMemo)
  let refsMemo ← IO.mkRef ({} : Std.HashMap Name (List Name))
  let normMemo ← IO.mkRef ({} : ExprMap String)
  let mut used : NameSet := {}
  for t in targets do
    for ax in ← collectAxMemo env axMemo t do
      used := used.insert (parseName ax)
  let mut declared : List Name := []
  for ms in mods do
    let some idx := env.getModuleIdx? (parseName ms) | dieCode "spoofing" s!"missing module {ms}"
    for c in env.header.moduleData[idx.toNat]!.constNames do
      if let some (.axiomInfo _) := env.find? c then
        if requested.isEmpty || used.contains c then
          declared := c :: declared
  let axioms := declared.eraseDups.mergeSort fun a b => a.toString <= b.toString
  let mut seen : NameSet := {}
  let mut todo : List Name := []
  for (tag, t) in targets.map (("THM", ·)) ++ axioms.map (("AXM", ·)) do
    let some ti := env.find? t | dieCode "missing-theorem" s!"missing statement {t}"
    let axs ← collectAxMemo env axMemo t
    let directRefs := ti.type.getUsedConstantsAsSet.toList.mergeSort fun a b => a.toString <= b.toString
    let raw ← match ← normExprMemo normMemo ti.type with
      | .ok r => pure r
      | .error e => dieCode "spoofing" e
    let pp ← ppExprFull env ti.type
    let j := Json.mkObj [
      ("name", Json.str t.toString),
      ("module", Json.str (modOf env targetMod t)),
      ("levelParams", toJsonArr (ti.levelParams.map toString)),
      ("elaboratedType", Json.str pp),
      ("rawType", Json.str raw),
      ("axioms", toJsonArr axs),
      ("directReferences", toJsonArr (directRefs.map toString))
    ]
    IO.println s!"{nonce}:{tag}:{j.compress}"
    for r in directRefs do
      todo := r :: todo
  let mut count := 0
  while let c :: rest := todo do
    todo := rest
    if seen.contains c then continue
    count := count + 1
    if count > ${String(MAX_STATEMENT_CLOSURE_CONSTS)} then
      dieCode "budget-exceeded" s!"statement transitive closure exceeds ${String(MAX_STATEMENT_CLOSURE_CONSTS)} constants"
    seen := seen.insert c
    let some ci := env.find? c
      | dieCode "unresolved-dependency" s!"missing constant {c} in transitive closure"
    let refs ← refsOfMemo env refsMemo c ci
    for r in refs do
      if !seen.contains r then
        todo := r :: todo
  let ordered := seen.toList.mergeSort fun a b => a.toString <= b.toString
  for c in ordered do
    let some ci := env.find? c
      | dieCode "unresolved-dependency" s!"missing constant {c}"
    let axs ← collectAxMemo env axMemo c
    let refs ← refsOfMemo env refsMemo c ci
    let rawT ← match ← normExprMemo normMemo ci.type with
      | .ok r => pure r
      | .error e => dieCode "spoofing" e
    let ppT ← ppExprFull env ci.type
    let (ppV, rawV) ← match ci with
      | .defnInfo di => do
        let rv ← match ← normExprMemo normMemo di.value with
          | .ok r => pure r
          | .error e => dieCode "spoofing" e
        let pv ← ppExprFull env di.value
        pure (Json.str pv, Json.str rv)
      | _ => pure (Json.null, Json.null)
    let j := Json.mkObj [
      ("name", Json.str c.toString),
      ("module", Json.str (modOf env targetMod c)),
      ("kind", Json.str (constKind ci)),
      ("levelParams", toJsonArr (ci.levelParams.map toString)),
      ("elaboratedType", Json.str ppT),
      ("rawType", Json.str rawT),
      ("elaboratedValue", ppV),
      ("rawValue", rawV),
      ("axioms", toJsonArr axs),
      ("references", toJsonArr (refs.map toString))
    ]
    IO.println s!"{nonce}:DEF:{j.compress}"
  IO.println s!"{nonce}:END"
`;
};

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
