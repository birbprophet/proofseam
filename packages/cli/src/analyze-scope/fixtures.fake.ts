import * as fs from "node:fs";
import * as path from "node:path";

import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { putFile } from "../consumer-harness.fake.ts";
import { AnalyzeReport, runCli } from "../index.ts";

export const BASELINE = "proofseam-baseline.json";
const CONFIG = "proofseam.json";
export const LOUD = "export const stamp = () => Date.now();\n";
export const FIXABLE = 'export const two = eval("1 + 1");\n';
export const TREE = {
  "app/ui.ts": LOUD,
  "lib/calc.ts": "export const one = 1;\n",
  "lib/clock.ts": LOUD,
  "lib/deep/id.ts": "export const id = () => crypto.randomUUID();\n",
} as const;
export const SOURCES = Rec.keys(TREE);
export const LOUD_FILES = ["app/ui.ts", "lib/clock.ts", "lib/deep/id.ts"];

export const readUtf8 = (file: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(file));

const plant = (dir: string, tree: Readonly<Record<string, string>> = TREE) => {
  const cwd = fs.mkdtempSync(path.join(dir, "case-"));
  for (const [file, content] of Rec.toEntries(tree))
    putFile(cwd)(file, content);
  return cwd;
};

const configure = (cwd: string, witness: unknown) => {
  putFile(cwd)(CONFIG, JSON.stringify({ version: 1, mode: "gate", witness }));
};

const flags = (name: string, globs: ReadonlyArray<string> | undefined) =>
  Arr.flatMap(globs ?? [], (glob) => [`--${name}`, glob]);

const decodeReport = Schema.decodeUnknownEffect(
  Schema.fromJsonString(AnalyzeReport)
);

const analyze = (cwd: string, args: ReadonlyArray<string>) =>
  Effect.result(runCli(["analyze", "--cwd", cwd, "--json", ...args]));

export const reportOf = (ran: Effect.Success<ReturnType<typeof analyze>>) =>
  Effect.fromResult(ran).pipe(Effect.flatMap((r) => decodeReport(r.output)));

export const decodeAnalysis = Schema.decodeUnknownEffect(
  Schema.fromJsonString(W.AnalysisReport)
);

const disclosure = (
  scope: {
    readonly include?: ReadonlyArray<string>;
    readonly exclude?: ReadonlyArray<string>;
  },
  count: number
) => {
  const parts = Arr.flatMap(["include", "exclude"] as const, (key) => {
    const globs = scope[key];
    return globs === undefined ? [] : [`${key} ${Arr.join(globs, ", ")}`];
  });
  return parts.length === 0
    ? []
    : [`Scanned ${count} file(s) in scope: ${Arr.join(parts, "; ")}`];
};

export const disclosed = (output: string) =>
  Arr.filter(
    Arr.map(Str.split("\n")(output), Str.trim),
    Str.startsWith("Scanned ")
  );

export const sealedFiles = (cwd: string) =>
  Arr.map(
    Schema.decodeSync(
      Schema.fromJsonString(
        Schema.Struct({
          entries: Schema.Array(Schema.Struct({ file: Schema.String })),
        })
      )
    )(readUtf8(path.join(cwd, BASELINE))).entries,
    (e) => e.file
  );

export const analyzeScopeOps = {
  plant,
  configure,
  flags,
  analyze,
  disclosure,
};
