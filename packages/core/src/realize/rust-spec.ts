import * as Arr from "effect/Array";
import type * as Schema from "effect/Schema";
import * as SchemaIssue from "effect/SchemaIssue";
import * as Str from "effect/String";

import type { CaseId } from "../contract/index.ts";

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
  readonly expectedToolchainPins?:
    | {
        readonly leanCommit?: string | undefined;
        readonly charonCommit?: string | undefined;
        readonly aeneasVersion?: string | undefined;
      }
    | undefined;
}

export interface ConcreteDisagreement {
  readonly caseId: CaseId;
  readonly inputJson: string;
  readonly expectedJson: string;
  readonly rustOutputJson: string;
  readonly leanOutputJson: string;
}

const defaultIssueFmt = SchemaIssue.makeFormatterDefault();

const normalizeIssue = (err: Schema.SchemaError): string => {
  const s = defaultIssueFmt(err.issue);
  let out = "";
  let cur = 0;
  for (const m of Str.matchAll(/\bat ((?:\[(?:"(?:[^"\\]|\\.)*"|\d+)\])+)/gu)(
    s
  )) {
    const start = m.index ?? cur;
    out += Str.slice(cur, start)(s);
    const segs = Arr.map(
      Arr.fromIterable(
        Str.matchAll(/\[(?:"((?:[^"\\]|\\.)*)"|(\d+))\]/gu)(m[1] ?? "")
      ),
      (h) => h[1] ?? h[2] ?? ""
    );
    out += `at ${Arr.join(segs, ".")}`;
    cur = start + m[0].length;
  }
  return Str.trim(
    Str.replace(/(?:\\[rnt]|\s)+/gu, " ")(`${out}${Str.slice(cur)(s)}`)
  );
};

export const formatSchemaIssueSummary = (err: Schema.SchemaError): string => {
  const f = normalizeIssue(err);
  return f.length > 240 ? `${Str.slice(0, 237)(f)}...` : f;
};

export const extractSchemaIssueFieldPath = (
  err: Schema.SchemaError
): string | undefined =>
  /\bat\s+([^\s,;()]+)(?:\s|$)/u.exec(normalizeIssue(err))?.[1];
