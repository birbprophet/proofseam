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

export interface YamlLine {
  readonly lineNo: number;
  readonly raw: string;
  readonly indent: number;
  readonly content: string;
}

export const NUMBER_RE = /^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?$/u;
export const CORE_NAMED_RE =
  /^(?:null|Null|NULL|true|True|TRUE|false|False|FALSE)$/u;
export const DOCUMENT_MARKER_RE = /^(?:---|\.\.\.)(?:[ \t]|$)/u;
export const MAX_IMPLICIT_KEY_LENGTH = 1024;
export const ANCHOR_ALIAS_RE = /^[&*][^\s,[\]{}]+/u;
export const PLAIN_KEY_RE =
  /^(?:<<|[A-Za-z0-9_](?:[A-Za-z0-9_./+@$-]| (?! ))*)$/u;
export const AMBIGUOUS_PLAIN_RE =
  /^(?:[!&*%@`|>,\]}[{"'#]|(?:[-?:]|---|\.\.\.)(?:[ \t]|$))|:(?:[ \t]|$)|[ \t]#/u;
export const FLOW_UNSAFE_PLAIN_RE = /["'#[{]/u;
export const FLOW_KEY_END_RE = /^[ \t,}]/u;
export const FOREIGN_LINE_BREAK_RE = /\r(?!\n)|[\u0085\u2028\u2029]/u;
export const UNSUPPORTED_UNICODE_RE = /^(?:0000|[dD][89a-fA-F])/u;

const mkErr = (code: WorkflowYamlErrorCode, message: string, line: number) =>
  WorkflowYamlError.make({ code, message, line });

const fail = (code: WorkflowYamlErrorCode, message: string, line: number) =>
  Result.fail(mkErr(code, message, line));

const trimBlank = (text: string): string =>
  Str.replace(/^[ \t]+|[ \t]+$/gu, "")(text);

const trimBlankStart = (text: string): string =>
  Str.replace(/^[ \t]+/u, "")(text);

const trimBlankEnd = (text: string): string =>
  Str.replace(/[ \t]+$/u, "")(text);

const stripInlineComment = (raw: string): string => {
  const quotable = /^["'[{]/u.test(raw);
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
    if (quotable && (ch === "'" || ch === '"')) {
      quote = ch;
      continue;
    }
    if (ch === "#" && (i === 0 || raw[i - 1] === " " || raw[i - 1] === "\t")) {
      return trimBlankEnd(Str.slice(0, i)(raw));
    }
  }
  return trimBlankEnd(raw);
};

const normalizeYamlLines = (raw: string): ReadonlyArray<YamlLine> => {
  const normalized = Str.replace(/\r\n/g, "\n")(raw);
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
  return lines;
};

export const workflowYamlHelpers = {
  fail,
  mkErr,
  normalizeYamlLines,
  stripInlineComment,
  trimBlank,
  trimBlankEnd,
  trimBlankStart,
};
