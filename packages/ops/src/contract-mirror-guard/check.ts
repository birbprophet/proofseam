import { lstatSync, realpathSync } from "node:fs";
import * as path from "node:path";

import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";

import { readUtf8Strict } from "../../../core/src/strict-utf8.ts";

export const CORE_BARREL = "packages/core/src/contract/index.ts";
export const CLI_BARREL = "packages/cli/src/contract.ts";
const CORE_CONTRACT = "@proofseam/core/contract";
const CORE_REALIZE = "@proofseam/core/realize";

export type ExportKind = "type" | "value";
interface BarrelExport {
  readonly kind: ExportKind;
  readonly source: string;
}

export const ALLOWED_EXTRA_EXPORTS: ReadonlyMap<string, BarrelExport> = new Map(
  [
    ["checkWasmAbi", { kind: "value", source: CORE_REALIZE }],
    ["formatWasmAbiFindings", { kind: "value", source: CORE_REALIZE }],
    ["inspectWasmInterface", { kind: "value", source: CORE_REALIZE }],
    ["WasmInterface", { kind: "type", source: CORE_REALIZE }],
  ]
);

const errMsg = (error: unknown): string =>
  error instanceof Error ? error.message : String(error);

const formatLines = (messages: ReadonlyArray<string>): string =>
  Arr.join(
    Arr.map(messages, (line) => `contract mirror guard: ${line}\n`),
    ""
  );

const parseBarrel = (
  file: string,
  source: string,
  rejectAlias: boolean
): Result.Result<ReadonlyMap<string, BarrelExport>, ReadonlyArray<string>> => {
  const parsed = Result.try({
    try: () => parse(source, { sourceType: "module", plugins: ["typescript"] }),
    catch: (error) => `${file}: cannot parse barrel (${errMsg(error)})`,
  });
  if (Result.isFailure(parsed)) return Result.fail([parsed.failure]);
  const { program } = parsed.success;
  const problems: Array<string> = [];
  const exports = new Map<string, BarrelExport>();
  if (program.directives.length > 0)
    problems.push(`${file}: unexpected directive in barrel`);
  for (const node of program.body) {
    if (
      node.type !== "ExportNamedDeclaration" ||
      (node.declaration !== null && node.declaration !== undefined) ||
      node.source === null ||
      node.source === undefined ||
      node.source.value === "" ||
      node.specifiers.length === 0 ||
      (Arr.isArray(node.attributes) && node.attributes.length > 0)
    ) {
      problems.push(
        `${file}: unexpected statement '${node.type}' (only named re-exports with a source are allowed)`
      );
      continue;
    }
    const from = node.source.value;
    for (const specifier of node.specifiers) {
      if (
        specifier.type !== "ExportSpecifier" ||
        specifier.exported.type !== "Identifier" ||
        specifier.local.type !== "Identifier"
      ) {
        problems.push(
          `${file}: unexpected export specifier '${specifier.type}'`
        );
        continue;
      }
      const name = specifier.exported.name;
      const local = specifier.local.name;
      if (rejectAlias && local !== name) {
        problems.push(
          `${file}: aliased re-export '${local} as ${name}' is not allowed`
        );
        continue;
      }
      if (exports.has(name)) {
        problems.push(`${file}: duplicate export '${name}'`);
        continue;
      }
      const kind: ExportKind =
        node.exportKind === "type" || specifier.exportKind === "type"
          ? "type"
          : "value";
      exports.set(name, { kind, source: from });
    }
  }
  if (problems.length === 0 && exports.size === 0)
    problems.push(`${file}: barrel exports nothing`);
  return problems.length > 0
    ? Result.fail(Arr.sort(problems, Order.String))
    : Result.succeed(exports);
};

export const auditContractMirror = (input: {
  readonly coreSource: string;
  readonly cliSource: string;
}): Result.Result<number, ReadonlyArray<string>> => {
  const core = parseBarrel(CORE_BARREL, input.coreSource, false);
  const cli = parseBarrel(CLI_BARREL, input.cliSource, true);
  if (Result.isFailure(core) || Result.isFailure(cli)) {
    return Result.fail(
      Arr.sort(
        [
          ...(Result.isFailure(core) ? core.failure : []),
          ...(Result.isFailure(cli) ? cli.failure : []),
        ],
        Order.String
      )
    );
  }
  const problems: Array<string> = [];
  for (const [name, coreExp] of core.success) {
    if (!cli.success.has(name))
      problems.push(
        `missing ${coreExp.kind} export '${name}' in ${CLI_BARREL} (exported by ${CORE_BARREL})`
      );
  }
  for (const [name, cliExp] of cli.success) {
    const coreExp = core.success.get(name);
    const expected =
      coreExp !== undefined
        ? { kind: coreExp.kind, source: CORE_CONTRACT }
        : ALLOWED_EXTRA_EXPORTS.get(name);
    if (expected === undefined) {
      problems.push(
        `extra ${cliExp.kind} export '${name}' in ${CLI_BARREL} (not exported by ${CORE_BARREL})`
      );
      continue;
    }
    if (cliExp.kind !== expected.kind)
      problems.push(
        `wrong export kind for '${name}' in ${CLI_BARREL}: expected ${expected.kind}, found ${cliExp.kind}`
      );
    if (cliExp.source !== expected.source)
      problems.push(
        `unexpected re-export source for '${name}' in ${CLI_BARREL}: expected '${expected.source}', found '${cliExp.source}'`
      );
  }
  return problems.length > 0
    ? Result.fail(Arr.sort(problems, Order.String))
    : Result.succeed(core.success.size);
};

const readBarrel = (rootReal: string, relPath: string) =>
  Result.try({
    try: () => readUtf8Strict(path.join(rootReal, relPath)),
    catch: (error) => `${relPath}: cannot read barrel (${errMsg(error)})`,
  });

export const checkContractMirror = (
  root: string
): { readonly exitCode: 0 | 1; readonly text: string } => {
  const rootReal = Result.flatMap(
    Result.try({
      try: () => realpathSync.native(root),
      catch: (error) => `cannot inspect repository root: ${errMsg(error)}`,
    }),
    (resolved) =>
      lstatSync(resolved).isDirectory()
        ? Result.succeed(resolved)
        : Result.fail(`repository root is not a directory: ${root}`)
  );
  if (Result.isFailure(rootReal))
    return { exitCode: 1, text: formatLines([rootReal.failure]) };
  const coreRead = readBarrel(rootReal.success, CORE_BARREL);
  const cliRead = readBarrel(rootReal.success, CLI_BARREL);
  if (Result.isFailure(coreRead) || Result.isFailure(cliRead)) {
    const readProblems = [
      ...(Result.isFailure(coreRead) ? [coreRead.failure] : []),
      ...(Result.isFailure(cliRead) ? [cliRead.failure] : []),
    ];
    return {
      exitCode: 1,
      text: formatLines(Arr.sort(readProblems, Order.String)),
    };
  }
  const verdict = auditContractMirror({
    coreSource: coreRead.success,
    cliSource: cliRead.success,
  });
  return Result.isFailure(verdict)
    ? { exitCode: 1, text: formatLines(verdict.failure) }
    : {
        exitCode: 0,
        text: formatLines([
          `${CLI_BARREL} mirrors all ${String(verdict.success)} exports of ${CORE_BARREL}`,
        ]),
      };
};
