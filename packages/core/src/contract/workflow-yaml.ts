import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export const MAX_WORKFLOW_YAML_BYTES = 1_048_576;
export const MAX_WORKFLOW_YAML_DEPTH = 64;

export const WorkflowYamlErrorCode = S.Literals([
  "empty-input",
  "invalid-yaml",
  "duplicate-yaml-key",
  "tab-indentation-forbidden",
  "anchor-alias-forbidden",
  "merge-key-forbidden",
  "multi-document-unsupported",
  "max-depth-exceeded",
  "ill-formed-string",
]);
export type WorkflowYamlErrorCode = typeof WorkflowYamlErrorCode.Type;

export class WorkflowYamlError extends S.TaggedError<
  WorkflowYamlError,
  { readonly brand: unique symbol }
>()("WorkflowYamlError", {
  code: WorkflowYamlErrorCode,
  message: S.String,
  line: S.Number,
}) {}

const mkErr = (code: WorkflowYamlErrorCode, message: string, line: number) =>
  WorkflowYamlError.make({ code, message, line });

const fail = (code: WorkflowYamlErrorCode, message: string, line: number) =>
  Result.fail(mkErr(code, message, line));

const BLOCK_SCALAR_RE = /^([|>])([+-]?)([1-9]?)(?:\s+#.*)?$/u;
const BLOCK_SCALAR_ALT_RE = /^([|>])([1-9])([+-]?)(?:\s+#.*)?$/u;
const NUMBER_RE = /^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?$/u;
const ANCHOR_ALIAS_RE = /^[&*][^\s,[\]{}]+/u;

const stripInlineComment = (raw: string): string => {
  let quote: "" | "'" | '"' = "";
  for (let i = 0; i < raw.length; i += 1) {
    const ch = raw[i] ?? "";
    if (quote === "'") {
      if (ch === "'") {
        if (raw[i + 1] === "'") {
          i += 1;
          continue;
        }
        quote = "";
      }
      continue;
    }
    if (quote === '"') {
      if (ch === "\\") {
        i += 1;
        continue;
      }
      if (ch === '"') quote = "";
      continue;
    }
    if (ch === "'" || ch === '"') {
      quote = ch;
      continue;
    }
    if (ch === "#" && (i === 0 || raw[i - 1] === " " || raw[i - 1] === "\t")) {
      return Str.trimEnd(Str.slice(0, i)(raw));
    }
  }
  return Str.trimEnd(raw);
};

const parseQuotedScalar = (
  raw: string,
  line: number
): Result.Result<
  { readonly value: string; readonly next: number },
  WorkflowYamlError
> => {
  const quote = raw[0];
  if (quote === "'") {
    let out = "";
    let i = 1;
    while (i < raw.length) {
      const ch = raw[i] ?? "";
      if (ch === "'") {
        if (raw[i + 1] === "'") {
          out += "'";
          i += 2;
          continue;
        }
        return Result.succeed({ value: out, next: i + 1 });
      }
      out += ch;
      i += 1;
    }
    return fail("invalid-yaml", "Unterminated single-quoted scalar", line);
  }
  if (quote === '"') {
    let out = "";
    let i = 1;
    while (i < raw.length) {
      const ch = raw[i] ?? "";
      if (ch === "\\") {
        i += 1;
        if (i >= raw.length)
          return fail(
            "invalid-yaml",
            "Unterminated escape in double-quoted scalar",
            line
          );
        const esc = raw[i] ?? "";
        i += 1;
        if (esc === '"') out += '"';
        else if (esc === "\\") out += "\\";
        else if (esc === "/") out += "/";
        else if (esc === "n") out += "\n";
        else if (esc === "r") out += "\r";
        else if (esc === "t") out += "\t";
        else if (esc === "b") out += "\b";
        else if (esc === "f") out += "\f";
        else if (esc === "u") {
          const hex = Str.slice(i, i + 4)(raw);
          if (!/^[0-9a-fA-F]{4}$/u.test(hex))
            return fail(
              "invalid-yaml",
              "Invalid \\u escape in YAML string",
              line
            );
          out += String.fromCharCode(Number.parseInt(hex, 16));
          i += 4;
        } else {
          out += esc;
        }
        continue;
      }
      if (ch === '"') return Result.succeed({ value: out, next: i + 1 });
      out += ch;
      i += 1;
    }
    return fail("invalid-yaml", "Unterminated double-quoted scalar", line);
  }
  return fail("invalid-yaml", "Expected quoted scalar", line);
};

const parsePlainScalar = (
  raw: string,
  line: number
): Result.Result<S.Json, WorkflowYamlError> => {
  const trimmed = Str.trim(raw);
  if (ANCHOR_ALIAS_RE.test(trimmed))
    return fail(
      "anchor-alias-forbidden",
      "YAML anchors and aliases are forbidden in security-checked workflows",
      line
    );
  if (trimmed === "" || trimmed === "null" || trimmed === "~")
    return Result.succeed(null);
  if (trimmed === "true") return Result.succeed(true);
  if (trimmed === "false") return Result.succeed(false);
  if (NUMBER_RE.test(trimmed)) {
    const n = Number(trimmed);
    if (Number.isFinite(n)) return Result.succeed(n);
  }
  return Result.succeed(trimmed);
};

const parseFlowValue = (
  raw: string,
  line: number,
  depth: number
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
      const q = parseQuotedScalar(Str.slice(pos)(raw), line);
      if (Result.isFailure(q)) return q;
      pos += q.success.next;
      return Result.succeed(q.success.value);
    }
    const start = pos;
    let braceExpr = 0;
    while (pos < len) {
      const c = raw[pos] ?? "";
      if (c === "$" && raw[pos + 1] === "{" && raw[pos + 2] === "{") {
        braceExpr += 1;
        pos += 3;
        continue;
      }
      if (braceExpr > 0 && c === "}" && raw[pos + 1] === "}") {
        braceExpr -= 1;
        pos += 2;
        continue;
      }
      if (braceExpr === 0 && (c === "," || c === "]" || c === "}")) break;
      pos += 1;
    }
    return parsePlainScalar(Str.slice(start, pos)(raw), line);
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
      let key: string;
      const ch = raw[pos] ?? "";
      if (ch === "'" || ch === '"') {
        const q = parseQuotedScalar(Str.slice(pos)(raw), line);
        if (Result.isFailure(q)) return Result.fail(q.failure);
        key = q.success.value;
        pos += q.success.next;
      } else {
        const start = pos;
        while (pos < len) {
          const c = raw[pos] ?? "";
          if (c === ":" || c === "," || c === "}") break;
          pos += 1;
        }
        key = Str.trim(Str.slice(start, pos)(raw));
      }
      if (key === "")
        return fail("invalid-yaml", "Empty key in flow mapping", line);
      if (key === "<<")
        return fail(
          "merge-key-forbidden",
          "YAML merge key '<<' is forbidden",
          line
        );
      if (seen.has(key))
        return fail(
          "duplicate-yaml-key",
          `Duplicate YAML mapping key: ${key}`,
          line
        );
      seen.add(key);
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

const splitMappingEntry = (
  content: string,
  line: number
): Result.Result<
  { readonly key: string; readonly rest: string } | undefined,
  WorkflowYamlError
> => {
  if (content === "") return Result.succeed(undefined);
  const first = content[0] ?? "";
  if (first === "'" || first === '"') {
    const q = parseQuotedScalar(content, line);
    if (Result.isFailure(q)) return Result.fail(q.failure);
    const after = Str.trimStart(Str.slice(q.success.next)(content));
    if (
      after[0] === ":" &&
      (after.length === 1 || after[1] === " " || after[1] === "\t")
    ) {
      return Result.succeed({
        key: q.success.value,
        rest: Str.trimStart(Str.slice(1)(after)),
      });
    }
    return Result.succeed(undefined);
  }
  let braceExpr = 0;
  for (let i = 0; i < content.length; i += 1) {
    const ch = content[i] ?? "";
    if (ch === "$" && content[i + 1] === "{" && content[i + 2] === "{") {
      braceExpr += 1;
      i += 2;
      continue;
    }
    if (braceExpr > 0 && ch === "}" && content[i + 1] === "}") {
      braceExpr -= 1;
      i += 1;
      continue;
    }
    if (
      braceExpr === 0 &&
      ch === ":" &&
      (i + 1 === content.length ||
        content[i + 1] === " " ||
        content[i + 1] === "\t")
    ) {
      const key = Str.trim(Str.slice(0, i)(content));
      if (key === "") return fail("invalid-yaml", "Empty mapping key", line);
      return Result.succeed({
        key,
        rest: Str.trimStart(Str.slice(i + 1)(content)),
      });
    }
  }
  return Result.succeed(undefined);
};

interface YamlLine {
  readonly lineNo: number;
  readonly raw: string;
  readonly indent: number;
  readonly content: string;
}

export const parseWorkflowYaml = (
  raw: string
): Result.Result<S.Json, WorkflowYamlError> => {
  if (typeof raw !== "string")
    return fail("invalid-yaml", "Workflow YAML must be a string", 1);
  if (raw.length > MAX_WORKFLOW_YAML_BYTES)
    return fail("invalid-yaml", "Workflow YAML exceeds size limit", 1);
  if (!raw.isWellFormed() || Str.includes("\0")(raw))
    return fail(
      "ill-formed-string",
      "Workflow YAML contains NUL or lone surrogate",
      1
    );
  const normalized = Str.replace(/\r\n?/g, "\n")(raw);
  const rawLines = Str.split("\n")(normalized);
  const lines: Array<YamlLine> = [];
  for (let i = 0; i < rawLines.length; i += 1) {
    const text = rawLines[i] ?? "";
    let spaces = 0;
    while (spaces < text.length && text[spaces] === " ") spaces += 1;
    lines.push({
      lineNo: i + 1,
      raw: text,
      indent: spaces,
      content: Str.slice(spaces)(text),
    });
  }

  let idx = 0;
  let seenDocStart = false;

  const isBlankOrComment = (ln: YamlLine): boolean => {
    const trimmed = Str.trim(ln.content);
    return trimmed === "" || Str.startsWith("#")(trimmed);
  };

  const checkIndentNoTabs = (ln: YamlLine): WorkflowYamlError | undefined => {
    if (ln.content[0] === "\t")
      return mkErr(
        "tab-indentation-forbidden",
        "Tab indentation is forbidden in workflow YAML",
        ln.lineNo
      );
    return undefined;
  };

  const skipTrivia = (): WorkflowYamlError | undefined => {
    while (idx < lines.length) {
      const ln = lines[idx];
      if (ln === undefined) break;
      const tabErr = checkIndentNoTabs(ln);
      if (tabErr !== undefined) return tabErr;
      if (isBlankOrComment(ln)) {
        idx += 1;
        continue;
      }
      const trimmed = Str.trim(ln.content);
      if (ln.indent === 0 && trimmed === "---") {
        if (seenDocStart)
          return mkErr(
            "multi-document-unsupported",
            "Multi-document YAML streams are forbidden",
            ln.lineNo
          );
        seenDocStart = true;
        idx += 1;
        continue;
      }
      if (ln.indent === 0 && trimmed === "...") {
        return mkErr(
          "multi-document-unsupported",
          "Explicit document end markers are forbidden",
          ln.lineNo
        );
      }
      break;
    }
    return undefined;
  };

  const parseBlockScalar = (
    header: string,
    parentIndent: number,
    headerLine: number
  ): Result.Result<string, WorkflowYamlError> => {
    const m1 = BLOCK_SCALAR_RE.exec(header);
    const m2 = m1 === null ? BLOCK_SCALAR_ALT_RE.exec(header) : null;
    const style = m1?.[1] ?? m2?.[1];
    const chomp = m1?.[2] ?? m2?.[3] ?? "";
    const explicitDigit = m1?.[3] ?? m2?.[2] ?? "";
    if (style === undefined)
      return fail(
        "invalid-yaml",
        `Invalid block scalar header: ${header}`,
        headerLine
      );
    let blockIndent =
      explicitDigit === "" ? -1 : parentIndent + Number(explicitDigit);
    const collected: Array<string> = [];
    while (idx < lines.length) {
      const ln = lines[idx];
      if (ln === undefined) break;
      const isBlank = Str.trim(ln.raw) === "";
      if (isBlank) {
        if (blockIndent !== -1 && ln.raw.length > blockIndent) {
          collected.push(Str.slice(blockIndent)(ln.raw));
        } else {
          collected.push("");
        }
        idx += 1;
        continue;
      }
      let leadSpaces = 0;
      while (leadSpaces < ln.raw.length && ln.raw[leadSpaces] === " ")
        leadSpaces += 1;
      if (blockIndent === -1) {
        if (leadSpaces <= parentIndent) break;
        blockIndent = leadSpaces;
      } else if (leadSpaces < blockIndent) {
        break;
      }
      collected.push(Str.slice(blockIndent)(ln.raw));
      idx += 1;
    }
    let trailingBlanks = 0;
    while (collected.length > 0 && collected[collected.length - 1] === "") {
      collected.pop();
      trailingBlanks += 1;
    }
    let body: string;
    if (style === "|") {
      body = Arr.join(collected, "\n");
    } else {
      const parts: Array<string> = [];
      for (let i = 0; i < collected.length; i += 1) {
        const cur = collected[i] ?? "";
        if (i === 0) {
          parts.push(cur);
        } else if (cur === "") {
          parts.push("\n");
        } else if ((collected[i - 1] ?? "") === "") {
          parts.push(cur);
        } else {
          parts.push(` ${cur}`);
        }
      }
      body = Arr.join(parts, "");
    }
    if (chomp === "-") return Result.succeed(body);
    if (chomp === "+")
      return Result.succeed(
        collected.length === 0
          ? Str.repeat(trailingBlanks)("\n")
          : `${body}\n${Str.repeat(trailingBlanks)("\n")}`
      );
    return Result.succeed(collected.length === 0 ? "" : `${body}\n`);
  };

  const parseInlineValue = (
    rest: string,
    parentIndent: number,
    lineNo: number,
    depth: number
  ): Result.Result<S.Json, WorkflowYamlError> => {
    if (BLOCK_SCALAR_RE.test(rest) || BLOCK_SCALAR_ALT_RE.test(rest)) {
      return parseBlockScalar(rest, parentIndent, lineNo);
    }
    const stripped = stripInlineComment(rest);
    if (stripped === "") return Result.succeed(null);
    const first = stripped[0] ?? "";
    if (first === "{" || first === "[")
      return parseFlowValue(stripped, lineNo, depth);
    if (first === "'" || first === '"') {
      const q = parseQuotedScalar(stripped, lineNo);
      if (Result.isFailure(q)) return q;
      const tail = Str.trim(Str.slice(q.success.next)(stripped));
      if (tail !== "")
        return fail(
          "invalid-yaml",
          "Trailing tokens after quoted scalar",
          lineNo
        );
      return Result.succeed(q.success.value);
    }
    return parsePlainScalar(stripped, lineNo);
  };

  const parseBlock = (
    minIndent: number,
    depth: number
  ): Result.Result<S.Json, WorkflowYamlError> => {
    if (depth > MAX_WORKFLOW_YAML_DEPTH)
      return fail(
        "max-depth-exceeded",
        "YAML nesting depth exceeded",
        lines[idx]?.lineNo ?? 1
      );
    const trivErr = skipTrivia();
    if (trivErr !== undefined) return Result.fail(trivErr);
    const first = lines[idx];
    if (first === undefined || first.indent < minIndent)
      return Result.succeed(null);
    if (
      first.content === "-" ||
      Str.startsWith("- ")(first.content) ||
      Str.startsWith("-\t")(first.content)
    ) {
      return parseSequence(first.indent, depth);
    }
    const split = splitMappingEntry(first.content, first.lineNo);
    if (Result.isFailure(split)) return Result.fail(split.failure);
    if (split.success !== undefined) {
      return parseMapping(first.indent, depth);
    }
    idx += 1;
    return parseInlineValue(first.content, first.indent, first.lineNo, depth);
  };

  const parseSequence = (
    seqIndent: number,
    depth: number
  ): Result.Result<S.JsonArray, WorkflowYamlError> => {
    if (depth > MAX_WORKFLOW_YAML_DEPTH)
      return fail(
        "max-depth-exceeded",
        "YAML nesting depth exceeded",
        lines[idx]?.lineNo ?? 1
      );
    const out: Array<S.Json> = [];
    while (idx < lines.length) {
      const trivErr = skipTrivia();
      if (trivErr !== undefined) return Result.fail(trivErr);
      const ln = lines[idx];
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
      if (Str.startsWith("-\t")(ln.content))
        return fail(
          "tab-indentation-forbidden",
          "Tab after sequence dash is forbidden",
          ln.lineNo
        );
      const afterDash = Str.slice(1)(ln.content);
      let extraSpaces = 0;
      while (extraSpaces < afterDash.length && afterDash[extraSpaces] === " ")
        extraSpaces += 1;
      const itemContent = Str.slice(extraSpaces)(afterDash);
      const itemIndent = seqIndent + 1 + extraSpaces;
      idx += 1;

      if (itemContent === "" || Str.startsWith("#")(itemContent)) {
        const nextTriv = skipTrivia();
        if (nextTriv !== undefined) return Result.fail(nextTriv);
        const nxt = lines[idx];
        if (nxt === undefined || nxt.indent <= seqIndent) {
          out.push(null);
        } else {
          const val = parseBlock(seqIndent + 1, depth + 1);
          if (Result.isFailure(val)) return Result.fail(val.failure);
          out.push(val.success);
        }
        continue;
      }

      if (
        BLOCK_SCALAR_RE.test(itemContent) ||
        BLOCK_SCALAR_ALT_RE.test(itemContent)
      ) {
        const scalar = parseBlockScalar(itemContent, seqIndent, ln.lineNo);
        if (Result.isFailure(scalar)) return Result.fail(scalar.failure);
        out.push(scalar.success);
        continue;
      }

      const split = splitMappingEntry(itemContent, ln.lineNo);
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
    const nextTriv = skipTrivia();
    if (nextTriv !== undefined) return Result.fail(nextTriv);
    const nxt = lines[idx];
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
      if (entry.key === "<<")
        return fail(
          "merge-key-forbidden",
          "YAML merge key '<<' is forbidden",
          lineNo
        );
      if (seen.has(entry.key))
        return fail(
          "duplicate-yaml-key",
          `Duplicate YAML mapping key: ${entry.key}`,
          lineNo
        );
      seen.add(entry.key);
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

    while (idx < lines.length) {
      const trivErr = skipTrivia();
      if (trivErr !== undefined) return Result.fail(trivErr);
      const ln = lines[idx];
      if (ln === undefined || ln.indent < mapIndent) break;
      if (ln.indent > mapIndent)
        return fail(
          "invalid-yaml",
          "Unexpected indentation inside mapping",
          ln.lineNo
        );
      const split = splitMappingEntry(ln.content, ln.lineNo);
      if (Result.isFailure(split)) return Result.fail(split.failure);
      if (split.success === undefined)
        return fail(
          "invalid-yaml",
          "Expected mapping key: value entry",
          ln.lineNo
        );
      idx += 1;
      const res = addEntry(split.success, ln.lineNo);
      if (Result.isFailure(res)) return Result.fail(res.failure);
    }
    return Result.succeed(out);
  };

  const parseMapping = (
    mapIndent: number,
    depth: number
  ): Result.Result<S.JsonObject, WorkflowYamlError> => {
    const ln = lines[idx];
    if (ln === undefined)
      return fail("invalid-yaml", "Unexpected end of mapping", 1);
    const split = splitMappingEntry(ln.content, ln.lineNo);
    if (Result.isFailure(split)) return Result.fail(split.failure);
    if (split.success === undefined)
      return fail("invalid-yaml", "Expected mapping entry", ln.lineNo);
    idx += 1;
    return parseMappingWithFirst(mapIndent, split.success, ln.lineNo, depth);
  };

  const initErr = skipTrivia();
  if (initErr !== undefined) return Result.fail(initErr);
  if (idx >= lines.length)
    return fail("empty-input", "Workflow YAML input is empty", 1);
  const root = parseBlock(0, 0);
  if (Result.isFailure(root)) return root;
  const tailErr = skipTrivia();
  if (tailErr !== undefined) return Result.fail(tailErr);
  if (idx < lines.length)
    return fail(
      "invalid-yaml",
      "Trailing content after workflow YAML root",
      lines[idx]?.lineNo ?? lines.length
    );
  return root;
};
