import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import { workflowYamlBlocks } from "./workflow-yaml-blocks.ts";
import type { WorkflowYamlError, YamlLine } from "./workflow-yaml-helpers.ts";
import {
  AMBIGUOUS_PLAIN_RE,
  ANCHOR_ALIAS_RE,
  CORE_NAMED_RE,
  DOCUMENT_MARKER_RE,
  FLOW_KEY_END_RE,
  FOREIGN_LINE_BREAK_RE,
  MAX_IMPLICIT_KEY_LENGTH,
  MAX_WORKFLOW_YAML_BYTES,
  NUMBER_RE,
  PLAIN_KEY_RE,
  UNSUPPORTED_UNICODE_RE,
  workflowYamlHelpers,
} from "./workflow-yaml-helpers.ts";

export {
  MAX_WORKFLOW_YAML_BYTES,
  MAX_WORKFLOW_YAML_DEPTH,
  WorkflowYamlError,
  WorkflowYamlErrorCode,
} from "./workflow-yaml-helpers.ts";

const { fail, mkErr, normalizeYamlLines, trimBlank, trimBlankStart } =
  workflowYamlHelpers;
const { createBlockParser, parseFlowValueWith } = workflowYamlBlocks;

const BLOCK_SCALAR_RE = /^([|>])([+-]?)([1-9]?)(?:[ \t]+#.*)?$/u;
const BLOCK_SCALAR_ALT_RE = /^([|>])([1-9])([+-]?)(?:[ \t]+#.*)?$/u;
const CORE_NUMBER_RE =
  /^(?:[-+]?(?:\.[0-9]+|[0-9]+(?:\.[0-9]*)?)(?:[eE][-+]?[0-9]+)?|0o[0-7]+|0x[0-9a-fA-F]+|[-+]?\.(?:inf|Inf|INF)|\.(?:nan|NaN|NAN))$/u;
const UNSAFE_CONTROL_RE = /(?![\t\n\r])\p{Cc}|[\ufeff\ufffe\uffff]/u;

const isTypedPlainKey = (key: string): boolean =>
  CORE_NAMED_RE.test(key) || CORE_NUMBER_RE.test(key);

const foldLines = (lines: ReadonlyArray<string>): string => {
  let out = "";
  let breaks = 0;
  let previous: string | undefined;
  for (const current of lines) {
    if (current === "") {
      breaks += 1;
      continue;
    }
    if (previous === undefined) out += Str.repeat(breaks)("\n");
    else if (/^[ \t]/u.test(previous) || /^[ \t]/u.test(current))
      out += Str.repeat(breaks + 1)("\n");
    else out += breaks === 0 ? " " : Str.repeat(breaks)("\n");
    out += current;
    previous = current;
    breaks = 0;
  }
  return out;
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
          if (UNSUPPORTED_UNICODE_RE.test(hex))
            return fail(
              "invalid-yaml",
              "Unsupported \\u escape in YAML string",
              line
            );
          out += String.fromCharCode(Number.parseInt(hex, 16));
          i += 4;
        } else {
          return fail(
            "invalid-yaml",
            "Unsupported escape in double-quoted scalar",
            line
          );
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
  const trimmed = trimBlank(raw);
  if (ANCHOR_ALIAS_RE.test(trimmed))
    return fail(
      "anchor-alias-forbidden",
      "YAML anchors and aliases are forbidden in security-checked workflows",
      line
    );
  if (/^(?:|~|null|Null|NULL)$/u.test(trimmed)) return Result.succeed(null);
  if (/^(?:true|True|TRUE)$/u.test(trimmed)) return Result.succeed(true);
  if (/^(?:false|False|FALSE)$/u.test(trimmed)) return Result.succeed(false);
  if (AMBIGUOUS_PLAIN_RE.test(trimmed))
    return fail("invalid-yaml", "Ambiguous plain scalar", line);
  if (NUMBER_RE.test(trimmed)) {
    const n = Number(trimmed);
    if (Number.isFinite(n)) return Result.succeed(n);
  }
  if (CORE_NUMBER_RE.test(trimmed))
    return fail("invalid-yaml", "Unsupported plain number form", line);
  return Result.succeed(trimmed);
};

const parseFlowValue = (
  raw: string,
  line: number,
  depth: number
): Result.Result<S.Json, WorkflowYamlError> =>
  parseFlowValueWith(raw, line, depth, {
    parseQuotedScalar,
    parsePlainScalar,
    readFlowMapKey: (input) => {
      const { raw: src, len, seen } = input;
      let { pos } = input;
      let key: string;
      const ch = src[pos] ?? "";
      if (ch === "'" || ch === '"') {
        const q = parseQuotedScalar(Str.slice(pos)(src), line);
        if (Result.isFailure(q)) return Result.fail(q.failure);
        key = q.success.value;
        pos += q.success.next;
      } else {
        const start = pos;
        while (pos < len) {
          const c = src[pos] ?? "";
          if (c === ":" || c === "," || c === "}") break;
          pos += 1;
        }
        key = trimBlank(Str.slice(start, pos)(src));
        if (key !== "" && !PLAIN_KEY_RE.test(key))
          return fail("invalid-yaml", "Unsupported plain key in flow", line);
        if (isTypedPlainKey(key))
          return fail("invalid-yaml", "Non-string plain key in flow", line);
        if (src[pos] === ":" && !FLOW_KEY_END_RE.test(src[pos + 1] ?? ""))
          return fail("invalid-yaml", "Expected space after flow key", line);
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
      return Result.succeed({ key, pos });
    },
  });

const splitMappingEntry = (
  content: string,
  line: number
): Result.Result<
  { readonly key: string; readonly rest: string } | undefined,
  WorkflowYamlError
> => {
  if (content === "") return Result.succeed(undefined);
  const first = content[0] ?? "";
  if (first === "{" || first === "[") return Result.succeed(undefined);
  if (first === "'" || first === '"') {
    const q = parseQuotedScalar(content, line);
    if (Result.isFailure(q)) return Result.fail(q.failure);
    const after = trimBlankStart(Str.slice(q.success.next)(content));
    if (
      after[0] === ":" &&
      (after.length === 1 || after[1] === " " || after[1] === "\t")
    ) {
      if (content.length - after.length > MAX_IMPLICIT_KEY_LENGTH)
        return fail("invalid-yaml", "Quoted mapping key is too long", line);
      return Result.succeed({
        key: q.success.value,
        rest: trimBlankStart(Str.slice(1)(after)),
      });
    }
    return Result.succeed(undefined);
  }
  let braceExpr = 0;
  for (let i = 0; i < content.length; i += 1) {
    const ch = content[i] ?? "";
    if (ch === "#" && (content[i - 1] === " " || content[i - 1] === "\t"))
      return Result.succeed(undefined);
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
      const key = trimBlank(Str.slice(0, i)(content));
      if (key === "") return fail("invalid-yaml", "Empty mapping key", line);
      if (!PLAIN_KEY_RE.test(key))
        return fail("invalid-yaml", "Unsupported plain mapping key", line);
      if (isTypedPlainKey(key))
        return fail("invalid-yaml", "Non-string plain mapping key", line);
      if (i > MAX_IMPLICIT_KEY_LENGTH)
        return fail("invalid-yaml", "Plain mapping key is too long", line);
      return Result.succeed({
        key,
        rest: trimBlankStart(Str.slice(i + 1)(content)),
      });
    }
  }
  return Result.succeed(undefined);
};

const parseSeqDashItem = (
  ln: YamlLine,
  seqIndent: number
): Result.Result<
  { readonly itemContent: string; readonly itemIndent: number },
  WorkflowYamlError
> => {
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
  if (extraSpaces > 0 && Str.startsWith("\t")(itemContent))
    return fail(
      "tab-indentation-forbidden",
      "Tab before sequence item content is forbidden",
      ln.lineNo
    );
  return Result.succeed({ itemContent, itemIndent });
};

const checkMappingKey = (
  entry: { readonly key: string; readonly rest: string },
  seen: Set<string>,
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
  return Result.void;
};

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
  if (FOREIGN_LINE_BREAK_RE.test(raw) || UNSAFE_CONTROL_RE.test(raw))
    return fail(
      "invalid-yaml",
      "Workflow YAML contains an unsupported control or line-break character",
      1
    );
  const lines = normalizeYamlLines(raw);

  let idx = 0;
  let seenDocStart = false;

  const isBlankOrComment = (ln: YamlLine): boolean => {
    const trimmed = trimBlank(ln.content);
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
      const trimmed = trimBlank(ln.content);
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
    if (explicitDigit !== "" && parentIndent < 0)
      return fail(
        "invalid-yaml",
        "Indentation indicator on a root block scalar is ambiguous",
        headerLine
      );
    let blockIndent =
      explicitDigit === "" ? -1 : parentIndent + Number(explicitDigit);
    const collected: Array<string> = [];
    const unterminated = (ln: YamlLine) =>
      chomp !== "-" && ln.raw !== "" && idx === lines.length - 1
        ? mkErr(
            "invalid-yaml",
            "Block scalar must end with a line break",
            ln.lineNo
          )
        : undefined;
    let deepestBlank = 0;
    while (idx < lines.length) {
      const ln = lines[idx];
      if (ln === undefined) break;
      if (ln.content === "") {
        if (idx === lines.length - 1 && ln.raw === "") break;
        const blankErr = unterminated(ln);
        if (blankErr !== undefined) return Result.fail(blankErr);
        if (blockIndent === -1)
          deepestBlank = Math.max(deepestBlank, ln.indent);
        collected.push(
          blockIndent === -1 ? "" : Str.slice(blockIndent)(ln.raw)
        );
        idx += 1;
        continue;
      }
      if (ln.indent <= parentIndent || ln.indent < blockIndent) {
        break;
      }
      if (blockIndent === -1) {
        blockIndent = ln.indent;
        if (deepestBlank > blockIndent)
          return fail(
            "invalid-yaml",
            "Leading blank line is indented deeper than the block scalar",
            ln.lineNo
          );
      }
      if (DOCUMENT_MARKER_RE.test(ln.raw))
        return fail(
          "multi-document-unsupported",
          "Document marker inside a block scalar",
          ln.lineNo
        );
      const endErr = unterminated(ln);
      if (endErr !== undefined) return Result.fail(endErr);
      collected.push(Str.slice(blockIndent)(ln.raw));
      idx += 1;
    }
    let trailingBlanks = 0;
    while (collected.length > 0 && collected[collected.length - 1] === "") {
      collected.pop();
      trailingBlanks += 1;
    }
    if (explicitDigit !== "" && /^ +$/u.test(collected.at(-1) ?? ""))
      return fail(
        "invalid-yaml",
        "Block scalar with an indentation indicator ends in an indented blank line",
        headerLine
      );
    const body =
      style === "|" ? Arr.join(collected, "\n") : foldLines(collected);
    if (chomp === "-") return Result.succeed(body);
    if (chomp === "+")
      return Result.succeed(
        collected.length === 0
          ? Str.repeat(trailingBlanks)("\n")
          : `${body}\n${Str.repeat(trailingBlanks)("\n")}`
      );
    return Result.succeed(collected.length === 0 ? "" : `${body}\n`);
  };

  const { parseBlock } = createBlockParser({
    lines,
    getIdx: () => idx,
    incIdx: () => {
      idx += 1;
    },
    skipTrivia,
    isBlockScalarHeader: (text) =>
      BLOCK_SCALAR_RE.test(text) || BLOCK_SCALAR_ALT_RE.test(text),
    parseBlockScalar,
    parseFlowValue,
    parseQuotedScalar,
    parsePlainScalar,
    splitMappingEntry,
    parseSeqDashItem,
    checkMappingKey,
  });

  const initErr = skipTrivia();
  if (initErr !== undefined) return Result.fail(initErr);
  seenDocStart = true;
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
