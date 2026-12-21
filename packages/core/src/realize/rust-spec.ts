import * as Arr from "effect/Array";
import * as Schema from "effect/Schema";
import * as SchemaIssue from "effect/SchemaIssue";
import * as Str from "effect/String";

import type { CaseId } from "../contract/index.ts";

interface ExpectedToolchainPinsConfig {
  readonly leanCommit?: string | undefined;
  readonly charonCommit?: string | undefined;
  readonly aeneasVersion?: string | undefined;
}

export interface NoStdRustRealizationConfig {
  readonly workspaceRoot: string;
  readonly leanBinary?: string;
  readonly lakeBinary?: string;
  readonly leancheckerBinary?: string;
  readonly lakeDirectory?: string;
  readonly charonBinary?: string;
  readonly aeneasBinary?: string;
  readonly aeneasLakePackagesDir?: string;
  readonly cargoBinary?: string;
  readonly expectedToolchainPins?: ExpectedToolchainPinsConfig | undefined;
}

export interface ConcreteDisagreement {
  readonly caseId: CaseId;
  readonly inputJson: string;
  readonly expectedJson: string;
  readonly rustOutputJson: string;
  readonly leanOutputJson: string;
}

const defaultIssueFmt = SchemaIssue.makeFormatterDefault();
const cleanWs = (s: string): string =>
  Str.trim(Str.replace(/(?:\\[rnt]|\s)+/gu, " ")(s));
const formatBracketPath = (s: string): string => {
  let out = "";
  let cursor = 0;
  for (const match of Str.matchAll(
    /\bat ((?:\[(?:"(?:[^"\\]|\\.)*"|\d+)\])+)/gu
  )(s)) {
    const start = match.index ?? cursor;
    const chain = match[1] ?? "";
    out += Str.slice(cursor, start)(s);
    const segs: Array<string> = [];
    for (const hit of Str.matchAll(/\[(?:"((?:[^"\\]|\\.)*)"|(\d+))\]/gu)(
      chain
    )) {
      segs.push(hit[1] ?? hit[2] ?? "");
    }
    out += `at ${Arr.join(segs, ".")}`;
    cursor = start + match[0].length;
  }
  return `${out}${Str.slice(cursor)(s)}`;
};

export const formatSchemaIssueSummary = (err: Schema.SchemaError): string => {
  const formatted = cleanWs(formatBracketPath(defaultIssueFmt(err.issue)));
  return formatted.length > 240
    ? `${Str.slice(0, 237)(formatted)}...`
    : formatted;
};

export const extractSchemaIssueFieldPath = (
  err: Schema.SchemaError
): string | undefined => {
  const formatted = cleanWs(formatBracketPath(defaultIssueFmt(err.issue)));
  const hit = /\bat\s+([^\s,;()]+)(?:\s|$)/u.exec(formatted);
  return hit?.[1];
};
