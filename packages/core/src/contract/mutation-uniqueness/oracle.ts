import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import type {
  MutationUniquenessViolationCode,
  OracleBinding,
  OracleKind,
  SeamMutationObservation,
} from "./schema.ts";

interface AstNodeShape {
  readonly type?: unknown;
  readonly name?: unknown;
  readonly computed?: unknown;
  readonly property?: unknown;
  readonly object?: unknown;
  readonly value?: unknown;
  readonly cooked?: unknown;
  readonly expressions?: unknown;
  readonly quasis?: unknown;
  readonly callee?: unknown;
  readonly arguments?: unknown;
  readonly id?: unknown;
  readonly properties?: unknown;
  readonly key?: unknown;
  readonly body?: unknown;
  readonly program?: unknown;
  readonly expression?: unknown;
  readonly argument?: unknown;
  readonly optional?: unknown;
}

const isAstNode = (value: unknown): value is AstNodeShape =>
  typeof value === "object" && value !== null && !Arr.isArray(value);

const MBT_TARGET_RE = /\.mbt\.test\.(?:ts|mts|js|mjs)$/u;
const PROP_TARGET_RE = /\.(?:prop|mbt)\.test\.(?:ts|mts|js|mjs)$/u;
const SPOCK_TARGET_RE = /\.spock$/u;

export interface OracleCheckOutcome {
  readonly ok: boolean;
  readonly code?: MutationUniquenessViolationCode;
  readonly message?: string;
}

export const isOracleTargetValidForKind = (input: {
  readonly kind: OracleKind;
  readonly target: string;
}): boolean => {
  if (input.kind === "mbt") return MBT_TARGET_RE.test(input.target);
  if (input.kind === "property") return PROP_TARGET_RE.test(input.target);
  return SPOCK_TARGET_RE.test(input.target);
};

const expectedOraclePattern = (kind: OracleKind): string => {
  if (kind === "spock") return "*.spock";
  if (kind === "mbt") return "*.mbt.test.{ts,js}";
  return "*.prop.test.{ts,js} or *.mbt.test.{ts,js}";
};

const charAt = (src: string, idx: number): string =>
  Option.getOrElse(Str.charAt(idx)(src), () => "");

const extractSpockIdentifiers = (src: string): ReadonlySet<string> => {
  const idents = new Set<string>();
  let i = 0;
  const n = src.length;
  while (i < n) {
    const ch = charAt(src, i);
    if (ch === "/" && charAt(src, i + 1) === "/") {
      i += 2;
      while (i < n && charAt(src, i) !== "\n") i += 1;
      continue;
    }
    if (ch === "#") {
      i += 1;
      while (i < n && charAt(src, i) !== "\n") i += 1;
      continue;
    }
    if (ch === "/" && charAt(src, i + 1) === "*") {
      i += 2;
      while (i < n && !(charAt(src, i) === "*" && charAt(src, i + 1) === "/")) {
        i += 1;
      }
      i += 2;
      continue;
    }
    if (ch === '"' || ch === "'") {
      const q = ch;
      i += 1;
      while (i < n && charAt(src, i) !== q) {
        i += charAt(src, i) === "\\" ? 2 : 1;
      }
      i += 1;
      continue;
    }
    if (/[A-Za-z_]/u.test(ch)) {
      const start = i;
      i += 1;
      while (i < n && /[A-Za-z0-9_]/u.test(charAt(src, i))) i += 1;
      const ident = Str.slice(start, i)(src);
      idents.add(ident);
      if (charAt(src, i) === ":" && charAt(src, i + 1) === ":") {
        const subStart = i + 2;
        let j = subStart;
        while (j < n && /[A-Za-z0-9_]/u.test(charAt(src, j))) j += 1;
        if (j > subStart) {
          const sub = Str.slice(subStart, j)(src);
          idents.add(sub);
          idents.add(`${ident}::${sub}`);
          i = j;
        }
      }
      continue;
    }
    i += 1;
  }
  return idents;
};

const verifySpockOracleSource = (
  oracle: OracleBinding,
  content: string
): OracleCheckOutcome => {
  const idents = extractSpockIdentifiers(content);
  if (idents.size === 0) {
    return {
      ok: false,
      code: "oracle-check-unbound",
      message: `Spock oracle ${oracle.target} contains no executable declarations`,
    };
  }
  const tail = Str.includes("::")(oracle.check)
    ? Str.split("::")(oracle.check).at(-1)
    : undefined;
  const bound =
    idents.has(oracle.check) || (tail !== undefined && idents.has(tail));
  if (!bound) {
    return {
      ok: false,
      code: "oracle-check-unbound",
      message: `Spock oracle ${oracle.target} does not declare check ${oracle.check}`,
    };
  }
  return { ok: true };
};

const TEST_CASE_ROOTS: ReadonlySet<string> = new Set(["it", "test"]);
const SUITE_ROOTS: ReadonlySet<string> = new Set(["describe", "suite"]);
const SKIPPED_PROPS: ReadonlySet<string> = new Set([
  "skip",
  "todo",
  "skipIf",
  "runIf",
]);
const CONDITIONAL_PROPS: ReadonlySet<string> = new Set(["each", "for"]);
const SKIPPED_OPTION_KEYS: ReadonlySet<string> = new Set([
  "skip",
  "todo",
  "skipIf",
  "runIf",
]);
const FUNCTION_NODE_TYPES: ReadonlySet<string> = new Set([
  "FunctionDeclaration",
  "FunctionExpression",
  "ArrowFunctionExpression",
  "ObjectMethod",
  "ClassMethod",
  "ClassPrivateMethod",
]);
const TERMINATING_STATEMENT_TYPES: ReadonlySet<string> = new Set([
  "ReturnStatement",
  "ThrowStatement",
  "BreakStatement",
  "ContinueStatement",
]);
const TRANSPARENT_EXPR_WRAPPERS: ReadonlySet<string> = new Set([
  "ParenthesizedExpression",
  "TSAsExpression",
  "TSSatisfiesExpression",
  "TSNonNullExpression",
  "TSTypeAssertion",
]);

const readStaticString = (node: unknown): string | undefined => {
  if (!isAstNode(node)) return undefined;
  if (node.type === "StringLiteral" && typeof node.value === "string")
    return node.value;
  if (
    node.type === "TemplateLiteral" &&
    Arr.isArray(node.expressions) &&
    node.expressions.length === 0 &&
    Arr.isArray(node.quasis) &&
    node.quasis.length === 1 &&
    isAstNode(node.quasis[0]) &&
    isAstNode(node.quasis[0].value) &&
    typeof node.quasis[0].value.cooked === "string"
  )
    return node.quasis[0].value.cooked;
  return undefined;
};

const readCalleeChain = (
  node: unknown
):
  | { readonly root: string; readonly props: ReadonlyArray<string> }
  | undefined => {
  if (!isAstNode(node)) return undefined;
  if (node.type === "Identifier" && typeof node.name === "string") {
    return { root: node.name, props: [] };
  }
  if (node.type === "CallExpression") {
    if (node.optional === true) return undefined;
    return readCalleeChain(node.callee);
  }
  if (node.type === "MemberExpression") {
    if (node.optional === true) return undefined;
    const base = readCalleeChain(node.object);
    if (base === undefined) return undefined;
    if (
      node.computed !== true &&
      isAstNode(node.property) &&
      node.property.type === "Identifier" &&
      typeof node.property.name === "string"
    ) {
      return {
        root: base.root,
        props: [...base.props, node.property.name],
      };
    }
    if (node.computed === true) {
      const propName = readStaticString(node.property);
      if (propName !== undefined) {
        return {
          root: base.root,
          props: [...base.props, propName],
        };
      }
    }
  }
  return undefined;
};

const isCallbackFunctionNode = (node: unknown): node is AstNodeShape =>
  isAstNode(node) &&
  (node.type === "ArrowFunctionExpression" ||
    node.type === "FunctionExpression");

const isPlausibleCallback = (node: unknown): boolean => {
  if (!isAstNode(node) || typeof node.type !== "string") return false;
  if (
    node.type === "ArrowFunctionExpression" ||
    node.type === "FunctionExpression" ||
    node.type === "MemberExpression" ||
    node.type === "CallExpression"
  ) {
    return true;
  }
  if (node.type === "Identifier") {
    return node.name !== "undefined";
  }
  return false;
};

const isStaticFalseOrNullish = (node: unknown): boolean => {
  if (!isAstNode(node)) return false;
  if (node.type === "BooleanLiteral") return node.value === false;
  if (node.type === "NullLiteral") return true;
  if (node.type === "Identifier" && node.name === "undefined") return true;
  return false;
};

const isStaticTrue = (node: unknown): boolean =>
  isAstNode(node) && node.type === "BooleanLiteral" && node.value === true;

const readObjectPropertyKey = (prop: AstNodeShape): string | undefined => {
  if (prop.computed === true) {
    return readStaticString(prop.key);
  }
  if (!isAstNode(prop.key)) return undefined;
  if (prop.key.type === "Identifier" && typeof prop.key.name === "string") {
    return prop.key.name;
  }
  if (prop.key.type === "StringLiteral" && typeof prop.key.value === "string") {
    return prop.key.value;
  }
  return undefined;
};

const hasSkippedOrUnknownOptions = (node: unknown): boolean => {
  if (!isAstNode(node)) return true;
  if (node.type === "NumericLiteral") return false;
  if (node.type === "Identifier" && node.name === "undefined") return false;
  if (node.type !== "ObjectExpression") return true;
  const props = Arr.isArray(node.properties) ? node.properties : null;
  if (props === null) return true;
  for (const prop of props) {
    if (!isAstNode(prop)) return true;
    if (prop.type === "SpreadElement") return true;
    const key = readObjectPropertyKey(prop);
    if (key === undefined) return true;
    if (prop.type === "ObjectMethod") {
      if (SKIPPED_OPTION_KEYS.has(key)) return true;
      continue;
    }
    if (prop.type !== "ObjectProperty") return true;
    if (key === "runIf") {
      if (!isStaticTrue(prop.value)) return true;
    } else if (SKIPPED_OPTION_KEYS.has(key)) {
      if (!isStaticFalseOrNullish(prop.value)) return true;
    }
  }
  return false;
};

const hasSuiteSkippedOptions = (
  args: ReadonlyArray<unknown>,
  startIdx: number
): boolean => {
  for (let i = startIdx; i < args.length; i += 1) {
    const arg = args[i];
    if (isCallbackFunctionNode(arg)) continue;
    if (hasSkippedOrUnknownOptions(arg)) return true;
  }
  return false;
};

const classifyTestArgs = (
  args: ReadonlyArray<unknown>
): "active" | "skipped" | "invalid" => {
  if (args.length < 2) return "skipped";
  if (args.length > 3) return "invalid";
  for (const arg of args) {
    if (isAstNode(arg) && arg.type === "SpreadElement") return "invalid";
  }
  if (args.length === 2) {
    const second = args[1];
    if (isAstNode(second) && second.type === "ObjectExpression") {
      return hasSkippedOrUnknownOptions(second) ? "skipped" : "invalid";
    }
    return isPlausibleCallback(second) ? "active" : "invalid";
  }
  const second = args[1];
  const third = args[2];
  if (isCallbackFunctionNode(second)) {
    return hasSkippedOrUnknownOptions(third) ? "skipped" : "active";
  }
  if (isPlausibleCallback(third)) {
    return hasSkippedOrUnknownOptions(second) ? "skipped" : "active";
  }
  if (isPlausibleCallback(second)) {
    return hasSkippedOrUnknownOptions(third) ? "skipped" : "active";
  }
  return "invalid";
};

const containsDirectExit = (node: unknown, depth = 0): boolean => {
  if (node === null || typeof node !== "object") return false;
  if (depth > 64) return true;
  if (Arr.isArray(node)) {
    return Arr.some(node, (item) => containsDirectExit(item, depth + 1));
  }
  if (!isAstNode(node)) return false;
  if (typeof node.type === "string") {
    if (FUNCTION_NODE_TYPES.has(node.type)) return false;
    if (TERMINATING_STATEMENT_TYPES.has(node.type)) return true;
  }
  for (const [key, child] of Object.entries(node)) {
    if (
      key === "loc" ||
      key === "start" ||
      key === "end" ||
      key === "extra" ||
      key === "comments" ||
      key === "tokens"
    )
      continue;
    if (containsDirectExit(child, depth + 1)) return true;
  }
  return false;
};

const unwrapExpression = (node: unknown): AstNodeShape | undefined => {
  let cur = node;
  let hops = 0;
  while (isAstNode(cur) && hops < 16) {
    if (cur.type === "AwaitExpression") {
      cur = cur.argument;
      hops += 1;
      continue;
    }
    if (
      typeof cur.type === "string" &&
      TRANSPARENT_EXPR_WRAPPERS.has(cur.type)
    ) {
      cur = cur.expression;
      hops += 1;
      continue;
    }
    return cur;
  }
  return undefined;
};

const verifyJsOracleSource = (
  oracle: OracleBinding,
  content: string
): OracleCheckOutcome => {
  let ast: unknown;
  try {
    ast = parse(content, {
      sourceType: "module",
      plugins: ["typescript", "jsx"],
      errorRecovery: false,
    });
  } catch (err) {
    return {
      ok: false,
      code: "oracle-check-unbound",
      message: `Oracle ${oracle.target} failed to parse: ${err instanceof Error ? err.message : String(err)}`,
    };
  }

  const state = { matchedActive: false, matchedSkipped: false };

  const walkCallbackBody = (
    cb: AstNodeShape,
    depth: number,
    inSkippedSuite: boolean
  ): void => {
    if (depth > 96 || !isAstNode(cb.body)) return;
    if (cb.body.type === "BlockStatement" && Arr.isArray(cb.body.body)) {
      walkStatementList(cb.body.body, depth + 1, inSkippedSuite);
      return;
    }
    walkUnconditionalExpr(cb.body, depth + 1, inSkippedSuite);
  };

  const walkUnconditionalExpr = (
    rawExpr: unknown,
    depth: number,
    inSkippedSuite: boolean
  ): void => {
    if (depth > 96) return;
    const expr = unwrapExpression(rawExpr);
    if (expr === undefined || expr.type !== "CallExpression") return;
    if (expr.optional === true) return;
    const chain = readCalleeChain(expr.callee);
    if (chain === undefined) return;
    if (Arr.some(chain.props, (p) => CONDITIONAL_PROPS.has(p))) return;
    const args = Arr.isArray(expr.arguments) ? expr.arguments : [];
    const isSkippedCall = Arr.some(chain.props, (p) => SKIPPED_PROPS.has(p));

    if (SUITE_ROOTS.has(chain.root)) {
      const optionsSkipped = hasSuiteSkippedOptions(args, 1);
      const nextSkipped = inSkippedSuite || isSkippedCall || optionsSkipped;
      const label = readStaticString(args[0]);
      if (label === oracle.check && nextSkipped) {
        state.matchedSkipped = true;
      }
      for (let i = 1; i < args.length; i += 1) {
        const arg = args[i];
        if (isCallbackFunctionNode(arg)) {
          walkCallbackBody(arg, depth + 1, nextSkipped);
        }
      }
      return;
    }

    if (TEST_CASE_ROOTS.has(chain.root)) {
      if (Arr.some(chain.props, (p) => p === "layer")) {
        const startIdx = isCallbackFunctionNode(args[0]) ? 0 : 1;
        const optionsSkipped = hasSuiteSkippedOptions(args, startIdx);
        const nextSkipped = inSkippedSuite || isSkippedCall || optionsSkipped;
        for (let i = startIdx; i < args.length; i += 1) {
          const arg = args[i];
          if (isCallbackFunctionNode(arg)) {
            walkCallbackBody(arg, depth + 1, nextSkipped);
          }
        }
        return;
      }
      const nextSkipped = inSkippedSuite || isSkippedCall;
      const label = readStaticString(args[0]);
      if (label === oracle.check) {
        const argStatus = classifyTestArgs(args);
        if (
          argStatus === "skipped" ||
          (argStatus === "active" && nextSkipped)
        ) {
          state.matchedSkipped = true;
        } else if (argStatus === "active") {
          state.matchedActive = true;
        }
      }
    }
  };

  const walkStatementList = (
    stmts: ReadonlyArray<unknown>,
    depth: number,
    inSkippedSuite: boolean
  ): boolean => {
    if (depth > 96) return true;
    for (const stmt of stmts) {
      if (!isAstNode(stmt) || typeof stmt.type !== "string") continue;
      if (TERMINATING_STATEMENT_TYPES.has(stmt.type)) return true;
      if (stmt.type === "BlockStatement" && Arr.isArray(stmt.body)) {
        if (walkStatementList(stmt.body, depth + 1, inSkippedSuite)) {
          return true;
        }
        continue;
      }
      if (stmt.type === "ExpressionStatement") {
        walkUnconditionalExpr(stmt.expression, depth + 1, inSkippedSuite);
        continue;
      }
      if (containsDirectExit(stmt)) return true;
    }
    return false;
  };

  if (
    isAstNode(ast) &&
    isAstNode(ast.program) &&
    Arr.isArray(ast.program.body)
  ) {
    walkStatementList(ast.program.body, 0, false);
  }

  if (state.matchedSkipped && !state.matchedActive) {
    return {
      ok: false,
      code: "oracle-check-unbound",
      message: `Oracle check "${oracle.check}" in ${oracle.target} is skipped or todo`,
    };
  }
  if (!state.matchedActive) {
    return {
      ok: false,
      code: "oracle-check-unbound",
      message: `Oracle ${oracle.target} does not contain active bound check "${oracle.check}"`,
    };
  }
  return { ok: true };
};

export const verifyOracleBinding = (input: {
  readonly oracle: OracleBinding;
  readonly oracleSource: string | null | undefined;
}): OracleCheckOutcome => {
  const { oracle, oracleSource } = input;
  if (
    !isOracleTargetValidForKind({ kind: oracle.kind, target: oracle.target })
  ) {
    return {
      ok: false,
      code: "invalid-oracle-binding",
      message: `Oracle target ${oracle.target} is not a valid ${oracle.kind} oracle (expected ${expectedOraclePattern(oracle.kind)})`,
    };
  }
  if (oracleSource === undefined || oracleSource === null) {
    return {
      ok: false,
      code: "oracle-missing",
      message: `Bound oracle file missing or unreadable: ${oracle.target}`,
    };
  }
  if (oracle.kind === "spock") {
    return verifySpockOracleSource(oracle, oracleSource);
  }
  return verifyJsOracleSource(oracle, oracleSource);
};

export const verifySeamObservation = (input: {
  readonly id: string;
  readonly oracle: OracleBinding;
  readonly observation: SeamMutationObservation | undefined;
}): OracleCheckOutcome => {
  const { id, oracle, observation } = input;
  if (observation === undefined) {
    return {
      ok: false,
      code: "observation-missing",
      message: `Seam mutation ${id} is missing explicit kill observation for oracle ${oracle.target}`,
    };
  }
  if (observation.timedOut === true) {
    return {
      ok: false,
      code: "oracle-timed-out",
      message: `Seam mutation ${id} timed out under oracle ${oracle.target}`,
    };
  }
  if (observation.exitCode === 0 || !observation.killed) {
    return {
      ok: false,
      code: "mutant-survived",
      message: `Seam mutation ${id} survived oracle ${oracle.target} (exitCode=${String(observation.exitCode)}, killed=${String(observation.killed)})`,
    };
  }
  if (
    observation.killedBy !== undefined &&
    observation.killedBy !== oracle.check
  ) {
    return {
      ok: false,
      code: "oracle-attribution-mismatch",
      message: `Seam mutation ${id} killed by "${observation.killedBy}" instead of bound check "${oracle.check}"`,
    };
  }
  return { ok: true };
};
