import { lstatSync, readFileSync, realpathSync } from "node:fs";
import * as path from "node:path";

import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

export const CORE_BARREL = "packages/core/src/contract/index.ts";
export const CLI_BARREL = "packages/cli/src/contract.ts";

const CORE_CONTRACT_SPECIFIER = "@proofseam/core/contract";
const CORE_REALIZE_SPECIFIER = "@proofseam/core/realize";

export type ExportKind = "type" | "value";

export interface AllowedExtra {
  readonly kind: ExportKind;
  readonly source: string;
}

export const ALLOWED_EXTRA_EXPORTS: ReadonlyMap<string, AllowedExtra> = new Map(
  [
    ["checkWasmAbi", { kind: "value", source: CORE_REALIZE_SPECIFIER }],
    [
      "formatWasmAbiFindings",
      { kind: "value", source: CORE_REALIZE_SPECIFIER },
    ],
    ["inspectWasmInterface", { kind: "value", source: CORE_REALIZE_SPECIFIER }],
    ["WasmInterface", { kind: "type", source: CORE_REALIZE_SPECIFIER }],
  ]
);

interface BarrelExport {
  readonly kind: ExportKind;
  readonly source: string;
}

const formatLines = (messages: ReadonlyArray<string>): string => {
  const prefixed = Arr.map(
    messages,
    (line) => `contract mirror guard: ${line}\n`
  );
  return Arr.join(prefixed, "");
};

const parseBarrelExports = (input: {
  readonly file: string;
  readonly source: string;
  readonly rejectAlias: boolean;
}): Result.Result<ReadonlyMap<string, BarrelExport>, ReadonlyArray<string>> => {
  const parsed = Result.try({
    try: () =>
      parse(input.source, {
        sourceType: "module",
        plugins: ["typescript"],
      }),
    catch: (error) =>
      `${input.file}: cannot parse barrel (${error instanceof Error ? error.message : String(error)})`,
  });
  if (Result.isFailure(parsed)) {
    return Result.fail([parsed.failure]);
  }
  const { program } = parsed.success;
  const problems: Array<string> = [];
  const exports = new Map<string, BarrelExport>();

  if (program.directives.length > 0) {
    problems.push(`${input.file}: unexpected directive in barrel`);
  }

  for (const node of program.body) {
    if (node.type !== "ExportNamedDeclaration") {
      problems.push(
        `${input.file}: unexpected statement '${node.type}' (only named re-exports are allowed)`
      );
      continue;
    }
    if (node.declaration !== null && node.declaration !== undefined) {
      problems.push(
        `${input.file}: local export declaration is not allowed (only named re-exports are allowed)`
      );
      continue;
    }
    if (node.source === null || node.source === undefined) {
      problems.push(
        `${input.file}: named export without 'from' source is not allowed`
      );
      continue;
    }
    const sourceSpecifier = node.source.value;
    if (sourceSpecifier === "") {
      problems.push(`${input.file}: empty 'from' source is not allowed`);
      continue;
    }
    if (Arr.isArray(node.attributes) && node.attributes.length > 0) {
      problems.push(
        `${input.file}: import attributes on export from '${sourceSpecifier}' are not allowed`
      );
      continue;
    }
    if (node.specifiers.length === 0) {
      problems.push(
        `${input.file}: empty export list from '${sourceSpecifier}' is not allowed`
      );
      continue;
    }
    for (const specifier of node.specifiers) {
      if (specifier.type !== "ExportSpecifier") {
        problems.push(
          `${input.file}: unexpected export specifier '${specifier.type}'`
        );
        continue;
      }
      if (specifier.exported.type !== "Identifier") {
        problems.push(
          `${input.file}: string literal export name '${specifier.exported.value}' is not allowed`
        );
        continue;
      }
      const exportedName = specifier.exported.name;
      const localName = specifier.local.name;
      if (input.rejectAlias && localName !== exportedName) {
        problems.push(
          `${input.file}: aliased re-export '${localName} as ${exportedName}' is not allowed`
        );
        continue;
      }
      if (exports.has(exportedName)) {
        problems.push(`${input.file}: duplicate export '${exportedName}'`);
        continue;
      }
      const kind: ExportKind =
        node.exportKind === "type" || specifier.exportKind === "type"
          ? "type"
          : "value";
      exports.set(exportedName, { kind, source: sourceSpecifier });
    }
  }

  if (problems.length === 0 && exports.size === 0) {
    problems.push(`${input.file}: barrel exports nothing`);
  }
  if (problems.length > 0) {
    return Result.fail(Arr.sort(problems, Order.String));
  }
  return Result.succeed(exports);
};

export const auditContractMirror = (input: {
  readonly coreSource: string;
  readonly cliSource: string;
  readonly allowedExtras?: ReadonlyMap<string, AllowedExtra>;
}): Result.Result<number, ReadonlyArray<string>> => {
  const coreParsed = parseBarrelExports({
    file: CORE_BARREL,
    source: input.coreSource,
    rejectAlias: false,
  });
  const cliParsed = parseBarrelExports({
    file: CLI_BARREL,
    source: input.cliSource,
    rejectAlias: true,
  });
  if (Result.isFailure(coreParsed) || Result.isFailure(cliParsed)) {
    const parseProblems: Array<string> = [
      ...(Result.isFailure(coreParsed) ? coreParsed.failure : []),
      ...(Result.isFailure(cliParsed) ? cliParsed.failure : []),
    ];
    return Result.fail(Arr.sort(parseProblems, Order.String));
  }

  const coreExports = coreParsed.success;
  const cliExports = cliParsed.success;
  const allowedExtras = input.allowedExtras ?? ALLOWED_EXTRA_EXPORTS;
  const problems: Array<string> = [];

  for (const [name, coreExp] of coreExports) {
    const cliExp = cliExports.get(name);
    if (cliExp === undefined) {
      problems.push(
        `missing ${coreExp.kind} export '${name}' in ${CLI_BARREL} (exported by ${CORE_BARREL})`
      );
      continue;
    }
    if (cliExp.kind !== coreExp.kind) {
      problems.push(
        `wrong export kind for '${name}' in ${CLI_BARREL}: expected ${coreExp.kind} to match ${CORE_BARREL}, found ${cliExp.kind}`
      );
    }
    if (cliExp.source !== CORE_CONTRACT_SPECIFIER) {
      problems.push(
        `unexpected re-export source for '${name}' in ${CLI_BARREL}: expected '${CORE_CONTRACT_SPECIFIER}', found '${cliExp.source}'`
      );
    }
  }

  for (const [name, cliExp] of cliExports) {
    if (coreExports.has(name)) {
      continue;
    }
    const allowed = allowedExtras.get(name);
    if (allowed === undefined) {
      problems.push(
        `extra ${cliExp.kind} export '${name}' in ${CLI_BARREL} (not exported by ${CORE_BARREL})`
      );
      continue;
    }
    if (cliExp.kind !== allowed.kind) {
      problems.push(
        `wrong export kind for allowed helper '${name}' in ${CLI_BARREL}: expected ${allowed.kind}, found ${cliExp.kind}`
      );
    }
    if (cliExp.source !== allowed.source) {
      problems.push(
        `unexpected re-export source for allowed helper '${name}' in ${CLI_BARREL}: expected '${allowed.source}', found '${cliExp.source}'`
      );
    }
  }

  if (problems.length > 0) {
    return Result.fail(Arr.sort(problems, Order.String));
  }
  return Result.succeed(coreExports.size);
};

const readBarrelFile = (
  rootReal: string,
  relPath: string
): Result.Result<string, string> =>
  Result.flatMap(
    Result.try({
      try: () => {
        const segments = Str.split("/")(relPath);
        let current = rootReal;
        for (let i = 0; i < segments.length; i += 1) {
          const segment = segments[i] ?? "";
          current = path.join(current, segment);
          const stat = lstatSync(current);
          if (stat.isSymbolicLink()) {
            return Result.fail(`${relPath}: symbolic link is not allowed`);
          }
          const isLast = i === segments.length - 1;
          if (isLast) {
            if (!stat.isFile()) {
              return Result.fail(`${relPath}: not a regular file`);
            }
          } else if (!stat.isDirectory()) {
            return Result.fail(`${relPath}: parent path is not a directory`);
          }
        }
        const bytes = readFileSync(current);
        return Result.try({
          try: () =>
            new TextDecoder("utf-8", {
              fatal: true,
              ignoreBOM: true,
            }).decode(bytes),
          catch: () => `${relPath}: invalid UTF-8 bytes`,
        });
      },
      catch: (error) =>
        `${relPath}: unreadable file (${error instanceof Error ? error.message : String(error)})`,
    }),
    (inner) => inner
  );

export const checkContractMirror = (
  root: string
): { readonly exitCode: 0 | 1; readonly text: string } => {
  const rootReal = Result.flatMap(
    Result.try({
      try: () => {
        const resolved = realpathSync.native(root);
        const stat = lstatSync(resolved);
        if (!stat.isDirectory()) {
          return Result.fail(`repository root is not a directory: ${root}`);
        }
        return Result.succeed(resolved);
      },
      catch: (error) =>
        `cannot inspect repository root: ${error instanceof Error ? error.message : String(error)}`,
    }),
    (inner) => inner
  );
  if (Result.isFailure(rootReal)) {
    return {
      exitCode: 1,
      text: formatLines([rootReal.failure]),
    };
  }

  const coreRead = readBarrelFile(rootReal.success, CORE_BARREL);
  const cliRead = readBarrelFile(rootReal.success, CLI_BARREL);
  if (Result.isFailure(coreRead) || Result.isFailure(cliRead)) {
    const readProblems: Array<string> = [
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
  if (Result.isFailure(verdict)) {
    return {
      exitCode: 1,
      text: formatLines(verdict.failure),
    };
  }

  return {
    exitCode: 0,
    text: formatLines([
      `${CLI_BARREL} mirrors all ${String(verdict.success)} exports of ${CORE_BARREL}`,
    ]),
  };
};
