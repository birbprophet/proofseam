import * as Result from "effect/Result";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import type { WorkflowYamlError, YamlLine } from "./workflow-yaml-helpers.ts";
import {
  FLOW_UNSAFE_PLAIN_RE,
  MAX_WORKFLOW_YAML_DEPTH,
  workflowYamlHelpers,
} from "./workflow-yaml-helpers.ts";

const { fail, stripInlineComment, trimBlank } = workflowYamlHelpers;

interface FlowParseHooks {
  readonly parseQuotedScalar: (
    raw: string,
    line: number
  ) => Result.Result<
    { readonly value: string; readonly next: number },
    WorkflowYamlError
  >;
  readonly parsePlainScalar: (
    raw: string,
    line: number
  ) => Result.Result<S.Json, WorkflowYamlError>;
  readonly readFlowMapKey: (input: {
    readonly raw: string;
    readonly pos: number;
    readonly len: number;
    readonly line: number;
    readonly seen: Set<string>;
  }) => Result.Result<
    { readonly key: string; readonly pos: number },
    WorkflowYamlError
  >;
}

const parseFlowValueWith = (
  raw: string,
  line: number,
  depth: number,
  hooks: FlowParseHooks
): Result.Result<S.Json, WorkflowYamlError> => {
  let pos = 0;
  const len = raw.length;
  const skipWs = () => {
    while (pos < len && (raw[pos] === " " || raw[pos] === "\t")) pos += 1;
  };

  const readVal = (d: number): Result.Result<S.Json, WorkflowYamlError> => {
    if (d > MAX_WORKFLOW_YAML_DEPTH)
      return fail("max-depth-exceeded", "YAML nesting depth exceeded", line);
    skipWs();
    if (pos >= len)
      return fail("invalid-yaml", "Unexpected end of flow collection", line);
    const ch = raw[pos] ?? "";
    if (ch === "&" || ch === "*")
      return fail(
        "anchor-alias-forbidden",
        "YAML anchors and aliases are forbidden in flow collections",
        line
      );
    if (ch === "{") return readMap(d + 1);
    if (ch === "[") return readSeq(d + 1);
    if (ch === "'" || ch === '"') {
      const q = hooks.parseQuotedScalar(Str.slice(pos)(raw), line);
      if (Result.isFailure(q)) return q;
      pos += q.success.next;
      return Result.succeed(q.success.value);
    }
    const start = pos;
    while (pos < len) {
      const c = raw[pos] ?? "";
      if (c === "," || c === "]" || c === "}") break;
      pos += 1;
    }
    const plain = Str.slice(start, pos)(raw);
    if (FLOW_UNSAFE_PLAIN_RE.test(plain))
      return fail("invalid-yaml", "Ambiguous plain scalar in flow", line);
    return hooks.parsePlainScalar(plain, line);
  };

  const readSeq = (
    d: number
  ): Result.Result<S.JsonArray, WorkflowYamlError> => {
    if (d > MAX_WORKFLOW_YAML_DEPTH)
      return fail("max-depth-exceeded", "YAML nesting depth exceeded", line);
    pos += 1;
    skipWs();
    const out: Array<S.Json> = [];
    if (pos < len && raw[pos] === "]") {
      pos += 1;
      return Result.succeed(out);
    }
    while (pos < len) {
      if (raw[pos] === ",")
        return fail("invalid-yaml", "Empty flow sequence entry", line);
      const v = readVal(d);
      if (Result.isFailure(v)) return Result.fail(v.failure);
      out.push(v.success);
      skipWs();
      if (pos < len && raw[pos] === ",") {
        pos += 1;
        skipWs();
        if (pos < len && raw[pos] === "]") {
          pos += 1;
          return Result.succeed(out);
        }
        continue;
      }
      if (pos < len && raw[pos] === "]") {
        pos += 1;
        return Result.succeed(out);
      }
      return fail("invalid-yaml", "Expected ',' or ']' in flow sequence", line);
    }
    return fail("invalid-yaml", "Unterminated flow sequence", line);
  };

  const readMap = (
    d: number
  ): Result.Result<S.JsonObject, WorkflowYamlError> => {
    if (d > MAX_WORKFLOW_YAML_DEPTH)
      return fail("max-depth-exceeded", "YAML nesting depth exceeded", line);
    pos += 1;
    skipWs();
    const out: Record<string, S.Json> = {};
    const seen = new Set<string>();
    if (pos < len && raw[pos] === "}") {
      pos += 1;
      return Result.succeed(out);
    }
    while (pos < len) {
      skipWs();
      const keyRes = hooks.readFlowMapKey({ raw, pos, len, line, seen });
      if (Result.isFailure(keyRes)) return Result.fail(keyRes.failure);
      const { key } = keyRes.success;
      pos = keyRes.success.pos;
      skipWs();
      if (pos >= len || raw[pos] !== ":")
        return fail("invalid-yaml", "Expected ':' in flow mapping", line);
      pos += 1;
      const v = readVal(d);
      if (Result.isFailure(v)) return Result.fail(v.failure);
      Object.defineProperty(out, key, {
        value: v.success,
        enumerable: true,
        configurable: true,
        writable: true,
      });
      skipWs();
      if (pos < len && raw[pos] === ",") {
        pos += 1;
        skipWs();
        if (pos < len && raw[pos] === "}") {
          pos += 1;
          return Result.succeed(out);
        }
        continue;
      }
      if (pos < len && raw[pos] === "}") {
        pos += 1;
        return Result.succeed(out);
      }
      return fail("invalid-yaml", "Expected ',' or '}' in flow mapping", line);
    }
    return fail("invalid-yaml", "Unterminated flow mapping", line);
  };

  const val = readVal(depth);
  if (Result.isFailure(val)) return val;
  skipWs();
  if (pos !== len)
    return fail(
      "invalid-yaml",
      "Trailing characters after flow collection",
      line
    );
  return val;
};

interface BlockParseHooks {
  readonly lines: ReadonlyArray<YamlLine>;
  readonly getIdx: () => number;
  readonly incIdx: () => void;
  readonly skipTrivia: () => WorkflowYamlError | undefined;
  readonly isBlockScalarHeader: (text: string) => boolean;
  readonly parseBlockScalar: (
    header: string,
    parentIndent: number,
    headerLine: number
  ) => Result.Result<string, WorkflowYamlError>;
  readonly parseFlowValue: (
    raw: string,
    line: number,
    depth: number
  ) => Result.Result<S.Json, WorkflowYamlError>;
  readonly parseQuotedScalar: (
    raw: string,
    line: number
  ) => Result.Result<
    { readonly value: string; readonly next: number },
    WorkflowYamlError
  >;
  readonly parsePlainScalar: (
    raw: string,
    line: number
  ) => Result.Result<S.Json, WorkflowYamlError>;
  readonly splitMappingEntry: (
    content: string,
    line: number
  ) => Result.Result<
    { readonly key: string; readonly rest: string } | undefined,
    WorkflowYamlError
  >;
  readonly parseSeqDashItem: (
    ln: YamlLine,
    seqIndent: number
  ) => Result.Result<
    { readonly itemContent: string; readonly itemIndent: number },
    WorkflowYamlError
  >;
  readonly checkMappingKey: (
    entry: { readonly key: string; readonly rest: string },
    seen: Set<string>,
    lineNo: number
  ) => Result.Result<void, WorkflowYamlError>;
}

const createBlockParser = (hooks: BlockParseHooks) => {
  const { lines } = hooks;

  const parseInlineValue = (
    rest: string,
    parentIndent: number,
    lineNo: number,
    depth: number
  ): Result.Result<S.Json, WorkflowYamlError> => {
    if (hooks.isBlockScalarHeader(rest)) {
      return hooks.parseBlockScalar(rest, parentIndent, lineNo);
    }
    const stripped = stripInlineComment(rest);
    if (stripped === "") return Result.succeed(null);
    const first = stripped[0] ?? "";
    if (first === "{" || first === "[")
      return hooks.parseFlowValue(stripped, lineNo, depth);
    if (first === "'" || first === '"') {
      const q = hooks.parseQuotedScalar(stripped, lineNo);
      if (Result.isFailure(q)) return q;
      const tail = trimBlank(Str.slice(q.success.next)(stripped));
      if (tail !== "")
        return fail(
          "invalid-yaml",
          "Trailing tokens after quoted scalar",
          lineNo
        );
      return Result.succeed(q.success.value);
    }
    return hooks.parsePlainScalar(stripped, lineNo);
  };

  const parseBlock = (
    minIndent: number,
    depth: number
  ): Result.Result<S.Json, WorkflowYamlError> => {
    if (depth > MAX_WORKFLOW_YAML_DEPTH)
      return fail(
        "max-depth-exceeded",
        "YAML nesting depth exceeded",
        lines[hooks.getIdx()]?.lineNo ?? 1
      );
    const trivErr = hooks.skipTrivia();
    if (trivErr !== undefined) return Result.fail(trivErr);
    const first = lines[hooks.getIdx()];
    if (first === undefined || first.indent < minIndent)
      return Result.succeed(null);
    if (
      first.content === "-" ||
      Str.startsWith("- ")(first.content) ||
      Str.startsWith("-\t")(first.content)
    ) {
      return parseSequence(first.indent, depth);
    }
    const split = hooks.splitMappingEntry(first.content, first.lineNo);
    if (Result.isFailure(split)) return Result.fail(split.failure);
    if (split.success !== undefined) {
      return parseMapping(first.indent, depth);
    }
    hooks.incIdx();
    return parseInlineValue(first.content, minIndent - 1, first.lineNo, depth);
  };

  const parseSequence = (
    seqIndent: number,
    depth: number
  ): Result.Result<S.JsonArray, WorkflowYamlError> => {
    if (depth > MAX_WORKFLOW_YAML_DEPTH)
      return fail(
        "max-depth-exceeded",
        "YAML nesting depth exceeded",
        lines[hooks.getIdx()]?.lineNo ?? 1
      );
    const out: Array<S.Json> = [];
    while (hooks.getIdx() < lines.length) {
      const trivErr = hooks.skipTrivia();
      if (trivErr !== undefined) return Result.fail(trivErr);
      const ln = lines[hooks.getIdx()];
      if (ln === undefined || ln.indent < seqIndent) break;
      if (ln.indent > seqIndent)
        return fail(
          "invalid-yaml",
          "Unexpected indentation inside sequence",
          ln.lineNo
        );
      if (
        ln.content !== "-" &&
        !Str.startsWith("- ")(ln.content) &&
        !Str.startsWith("-\t")(ln.content)
      )
        break;
      const itemRes = hooks.parseSeqDashItem(ln, seqIndent);
      if (Result.isFailure(itemRes)) return Result.fail(itemRes.failure);
      const { itemContent, itemIndent } = itemRes.success;
      hooks.incIdx();

      if (itemContent === "" || Str.startsWith("#")(itemContent)) {
        const nextTriv = hooks.skipTrivia();
        if (nextTriv !== undefined) return Result.fail(nextTriv);
        const nxt = lines[hooks.getIdx()];
        if (nxt === undefined || nxt.indent <= seqIndent) {
          out.push(null);
        } else {
          const val = parseBlock(seqIndent + 1, depth + 1);
          if (Result.isFailure(val)) return Result.fail(val.failure);
          out.push(val.success);
        }
        continue;
      }

      if (hooks.isBlockScalarHeader(itemContent)) {
        const scalar = hooks.parseBlockScalar(
          itemContent,
          seqIndent,
          ln.lineNo
        );
        if (Result.isFailure(scalar)) return Result.fail(scalar.failure);
        out.push(scalar.success);
        continue;
      }

      const split = hooks.splitMappingEntry(itemContent, ln.lineNo);
      if (Result.isFailure(split)) return Result.fail(split.failure);
      if (split.success !== undefined) {
        const mapped = parseMappingWithFirst(
          itemIndent,
          split.success,
          ln.lineNo,
          depth + 1
        );
        if (Result.isFailure(mapped)) return Result.fail(mapped.failure);
        out.push(mapped.success);
        continue;
      }

      const inlineVal = parseInlineValue(
        itemContent,
        seqIndent,
        ln.lineNo,
        depth + 1
      );
      if (Result.isFailure(inlineVal)) return Result.fail(inlineVal.failure);
      out.push(inlineVal.success);
    }
    return Result.succeed(out);
  };

  const readMappingEntryValue = (
    keyIndent: number,
    rest: string,
    lineNo: number,
    depth: number
  ): Result.Result<S.Json, WorkflowYamlError> => {
    if (rest !== "" && !Str.startsWith("#")(rest)) {
      return parseInlineValue(rest, keyIndent, lineNo, depth + 1);
    }
    const nextTriv = hooks.skipTrivia();
    if (nextTriv !== undefined) return Result.fail(nextTriv);
    const nxt = lines[hooks.getIdx()];
    if (nxt === undefined) return Result.succeed(null);
    if (nxt.indent > keyIndent) {
      return parseBlock(keyIndent + 1, depth + 1);
    }
    if (
      nxt.indent === keyIndent &&
      (nxt.content === "-" || Str.startsWith("- ")(nxt.content))
    ) {
      return parseSequence(keyIndent, depth + 1);
    }
    return Result.succeed(null);
  };

  const parseMappingWithFirst = (
    mapIndent: number,
    firstEntry: { readonly key: string; readonly rest: string },
    firstLineNo: number,
    depth: number
  ): Result.Result<S.JsonObject, WorkflowYamlError> => {
    if (depth > MAX_WORKFLOW_YAML_DEPTH)
      return fail(
        "max-depth-exceeded",
        "YAML nesting depth exceeded",
        firstLineNo
      );
    const out: Record<string, S.Json> = {};
    const seen = new Set<string>();
    const addEntry = (
      entry: { readonly key: string; readonly rest: string },
      lineNo: number
    ): Result.Result<void, WorkflowYamlError> => {
      const keyCheck = hooks.checkMappingKey(entry, seen, lineNo);
      if (Result.isFailure(keyCheck)) return keyCheck;
      const val = readMappingEntryValue(mapIndent, entry.rest, lineNo, depth);
      if (Result.isFailure(val)) return Result.fail(val.failure);
      Object.defineProperty(out, entry.key, {
        value: val.success,
        enumerable: true,
        configurable: true,
        writable: true,
      });
      return Result.void;
    };

    const firstRes = addEntry(firstEntry, firstLineNo);
    if (Result.isFailure(firstRes)) return Result.fail(firstRes.failure);

    while (hooks.getIdx() < lines.length) {
      const trivErr = hooks.skipTrivia();
      if (trivErr !== undefined) return Result.fail(trivErr);
      const ln = lines[hooks.getIdx()];
      if (ln === undefined || ln.indent < mapIndent) break;
      if (ln.indent > mapIndent)
        return fail(
          "invalid-yaml",
          "Unexpected indentation inside mapping",
          ln.lineNo
        );
      const split = hooks.splitMappingEntry(ln.content, ln.lineNo);
      if (Result.isFailure(split)) return Result.fail(split.failure);
      if (split.success === undefined)
        return fail(
          "invalid-yaml",
          "Expected mapping key: value entry",
          ln.lineNo
        );
      hooks.incIdx();
      const res = addEntry(split.success, ln.lineNo);
      if (Result.isFailure(res)) return Result.fail(res.failure);
    }
    return Result.succeed(out);
  };

  const parseMapping = (
    mapIndent: number,
    depth: number
  ): Result.Result<S.JsonObject, WorkflowYamlError> => {
    const ln = lines[hooks.getIdx()];
    if (ln === undefined)
      return fail("invalid-yaml", "Unexpected end of mapping", 1);
    const split = hooks.splitMappingEntry(ln.content, ln.lineNo);
    if (Result.isFailure(split)) return Result.fail(split.failure);
    if (split.success === undefined)
      return fail("invalid-yaml", "Expected mapping entry", ln.lineNo);
    hooks.incIdx();
    return parseMappingWithFirst(mapIndent, split.success, ln.lineNo, depth);
  };

  return { parseBlock };
};

export const workflowYamlBlocks = {
  createBlockParser,
  parseFlowValueWith,
};
