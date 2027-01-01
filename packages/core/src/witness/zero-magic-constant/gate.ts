import * as A from "effect/Array";
import * as R from "effect/Result";
import { Language, type Node as SyntaxNode, Parser } from "web-tree-sitter";

import * as C from "../../contract/index.ts";
import type { JsParseResult } from "../js-parse.ts";
import type { LoaderRole } from "../zero-magic-provenance.ts";
import type { rustDriverOps } from "./rust-driver.ts";
import type { RustDriverCtx, RustDriverHooks } from "./rust-engine.ts";
import {
  type ExprClass,
  isParserRuntimeReady,
  type LoadWasmAsset,
  needsRustAnalyzer,
  type RustAnalyzerStatus,
} from "./shared.ts";
import type { tsDriverOps } from "./ts-driver.ts";
import type { TsDriverCtx, TsDriverHooks } from "./ts-engine.ts";

type ClassifyNumericRawFn = (
  raw: string,
  lang: "ts" | "rust",
  allowedTrivial: TrivialSet
) => ExprClass;
type LoaderMemberRoleFn = (
  owner: LoaderRole | undefined,
  key: string | undefined
) => LoaderRole | undefined;

const loadRustParserRuntime = async (
  load: LoadWasmAsset,
  startRuntime: (init: () => Promise<void>) => Promise<void>,
  onReady: (parser: Parser) => void,
  onRefusal: (msg: string) => void
): Promise<RustAnalyzerStatus> => {
  try {
    const grammar = await load("tree-sitter-rust", "tree-sitter-rust.wasm");
    if (!isParserRuntimeReady()) {
      const wasmBinary = await load("web-tree-sitter", "web-tree-sitter.wasm");
      await startRuntime(async () => {
        if (!isParserRuntimeReady()) await Parser.init({ wasmBinary });
      });
    }
    const parser = new Parser();
    parser.setLanguage(await Language.load(grammar));
    onReady(parser);
    return { ready: true };
  } catch (error) {
    const message = error instanceof Error ? error.message : String(error);
    onRefusal(message);
    return { message, ready: false };
  }
};

const invalidGateInput = (message: string): C.ZeroMagicConstantVerdict =>
  C.makeZeroMagicConstantFailVerdict({
    category: "syntax-or-target",
    code: "invalid-input",
    file: "<input>",
    message,
  });

export const unsupportedTargetFinding = (
  file: string
): ReadonlyArray<C.ZeroMagicConstantFinding> => [
  {
    category: "syntax-or-target",
    code: "unsupported-target",
    file,
    message: `Unsupported target language for declared math path: ${file}`,
  },
];

const collectGateFiles = (
  input: C.ZeroMagicConstantGateInput,
  policy: C.ResolvedZeroMagicConstantPolicy,
  analyze: (arg: {
    readonly file: string;
    readonly language?: C.ZeroMagicConstantLanguage | undefined;
    readonly policy: C.ResolvedZeroMagicConstantPolicy;
    readonly source: string;
  }) => ReadonlyArray<C.ZeroMagicConstantFinding>
) => {
  const checkedFiles: Array<string> = [];
  const skippedFiles: Array<string> = [];
  const violations: Array<C.ZeroMagicConstantFinding> = [];
  for (const entry of input.files) {
    if (!C.isMathPathMatch({ file: entry.path, mathPaths: policy.mathPaths })) {
      skippedFiles.push(entry.path);
      continue;
    }
    checkedFiles.push(entry.path);
    for (const finding of analyze({
      file: entry.path,
      language: entry.language,
      policy,
      source: entry.source,
    }))
      violations.push(finding);
  }
  return { checkedFiles, skippedFiles, violations };
};

const pushIdleMathViolations = (
  violations: Array<C.ZeroMagicConstantFinding>,
  globs: ReadonlyArray<string>
): void => {
  for (const glob of globs) {
    violations.push({
      category: "syntax-or-target",
      code: "empty-math-scope",
      file: "<math-scope>",
      message: `No source file matched declared math path: ${glob}`,
    });
  }
};

export type TrivialSet = ReadonlySet<C.TrivialMathIdentity>;
export type Findings = ReadonlyArray<C.ZeroMagicConstantFinding>;

export interface SourceAnalysisInput {
  readonly file: string;
  readonly source: string;
  readonly language?: C.ZeroMagicConstantLanguage | undefined;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
  readonly parsed?: JsParseResult | undefined;
}

const runSourceWithFallback = (
  target: "rust" | "typescript" | "javascript",
  input: {
    readonly file: string;
    readonly source: string;
    readonly policy: C.ResolvedZeroMagicConstantPolicy;
    readonly parsed?: JsParseResult | undefined;
  },
  runRust: (i: {
    readonly file: string;
    readonly source: string;
    readonly policy: C.ResolvedZeroMagicConstantPolicy;
  }) => ReadonlyArray<C.ZeroMagicConstantFinding>,
  runTs: (i: {
    readonly findings: Array<C.ZeroMagicConstantFinding>;
    readonly file: string;
    readonly source: string;
    readonly language: "typescript" | "javascript";
    readonly policy: C.ResolvedZeroMagicConstantPolicy;
    readonly parsed?: JsParseResult | undefined;
  }) => ReadonlyArray<C.ZeroMagicConstantFinding>,
  onTsError: (
    findings: Array<C.ZeroMagicConstantFinding>
  ) => ReadonlyArray<C.ZeroMagicConstantFinding>
): ReadonlyArray<C.ZeroMagicConstantFinding> => {
  if (target === "rust")
    return runRust({
      file: input.file,
      policy: input.policy,
      source: input.source,
    });
  const findings: Array<C.ZeroMagicConstantFinding> = [];
  try {
    return runTs({
      file: input.file,
      findings,
      language: target,
      policy: input.policy,
      source: input.source,
      ...(input.parsed === undefined ? {} : { parsed: input.parsed }),
    });
  } catch {
    return onTsError(findings);
  }
};

const runSource = (
  target: "rust" | "typescript" | "javascript",
  input: SourceAnalysisInput,
  cfg: {
    readonly parser: Parser | undefined;
    readonly refusal: string;
    readonly runRust: (i: {
      readonly file: string;
      readonly source: string;
      readonly policy: C.ResolvedZeroMagicConstantPolicy;
      readonly parser: Parser | undefined;
      readonly refusal: string;
    }) => ReadonlyArray<C.ZeroMagicConstantFinding>;
    readonly runTs: (i: {
      readonly findings: Array<C.ZeroMagicConstantFinding>;
      readonly file: string;
      readonly source: string;
      readonly language: "typescript" | "javascript";
      readonly policy: C.ResolvedZeroMagicConstantPolicy;
      readonly parsed?: JsParseResult | undefined;
    }) => ReadonlyArray<C.ZeroMagicConstantFinding>;
  },
  onTsError: (
    findings: Array<C.ZeroMagicConstantFinding>
  ) => ReadonlyArray<C.ZeroMagicConstantFinding>
): ReadonlyArray<C.ZeroMagicConstantFinding> =>
  runSourceWithFallback(
    target,
    input,
    (i) => cfg.runRust({ ...i, parser: cfg.parser, refusal: cfg.refusal }),
    cfg.runTs,
    onTsError
  );

const makeSourceRunner =
  (
    tsBase: {
      readonly classifyNumericRaw: ClassifyNumericRawFn;
      readonly loaderMemberRole: LoaderMemberRoleFn;
      readonly loaderModuleRole: (specifier: unknown) => LoaderRole | undefined;
      readonly tsPropertyName: (node: unknown) => string | undefined;
    },
    rustBase: {
      readonly classifyNumericRaw: ClassifyNumericRawFn;
      readonly isRustCallee: (node: SyntaxNode) => boolean;
    },
    makeTsHooks: (ctx: TsDriverCtx) => TsDriverHooks,
    makeRustHooks: (ctx: RustDriverCtx) => RustDriverHooks,
    runTs: typeof tsDriverOps.runTsDriver,
    runRust: typeof rustDriverOps.runRustDriver
  ) =>
  (
    target: "rust" | "typescript" | "javascript",
    input: SourceAnalysisInput,
    parser: Parser | undefined,
    refusal: string,
    onTsError: (
      findings: Array<C.ZeroMagicConstantFinding>
    ) => ReadonlyArray<C.ZeroMagicConstantFinding>
  ): Findings =>
    runSource(
      target,
      input,
      {
        parser,
        refusal,
        runRust: (i) => runRust(i, rustBase, makeRustHooks),
        runTs: (i) => runTs(i, tsBase, makeTsHooks),
      },
      onTsError
    );

const finishGateVerdict = (
  checkedFiles: ReadonlyArray<string>,
  skippedFiles: ReadonlyArray<string>,
  violations: Array<C.ZeroMagicConstantFinding>,
  idle: ReadonlyArray<string>
): C.ZeroMagicConstantVerdict => {
  pushIdleMathViolations(violations, idle);
  return C.buildZeroMagicConstantVerdict({
    checkedFiles,
    skippedFiles,
    violations,
  });
};

const runGate = (
  input: C.ZeroMagicConstantGateInput,
  analyze: (arg: {
    readonly file: string;
    readonly language?: C.ZeroMagicConstantLanguage | undefined;
    readonly policy: C.ResolvedZeroMagicConstantPolicy;
    readonly source: string;
  }) => ReadonlyArray<C.ZeroMagicConstantFinding>,
  getIdle: (
    policy: C.ResolvedZeroMagicConstantPolicy,
    checkedFiles: ReadonlyArray<string>
  ) => ReadonlyArray<string>
): C.ZeroMagicConstantVerdict => {
  const policy = C.resolveZeroMagicConstantPolicy(input.policy);
  const { checkedFiles, skippedFiles, violations } = collectGateFiles(
    input,
    policy,
    analyze
  );
  return finishGateVerdict(
    checkedFiles,
    skippedFiles,
    violations,
    getIdle(policy, checkedFiles)
  );
};

const makeGate =
  (
    analyze: (arg: {
      readonly file: string;
      readonly language?: C.ZeroMagicConstantLanguage | undefined;
      readonly policy: C.ResolvedZeroMagicConstantPolicy;
      readonly source: string;
    }) => ReadonlyArray<C.ZeroMagicConstantFinding>,
    getIdle: (
      policy: C.ResolvedZeroMagicConstantPolicy,
      checkedFiles: ReadonlyArray<string>
    ) => ReadonlyArray<string>
  ) =>
  (input: C.ZeroMagicConstantGateInput): C.ZeroMagicConstantVerdict =>
    runGate(input, analyze, getIdle);

const makeGateJson =
  (evaluate: (i: C.ZeroMagicConstantGateInput) => C.ZeroMagicConstantVerdict) =>
  (raw: string): C.ZeroMagicConstantVerdict => {
    const decoded = C.decodeZeroMagicConstantInputJson(raw);
    return R.isFailure(decoded)
      ? invalidGateInput(decoded.failure)
      : evaluate(decoded.success);
  };

const makeRunGateJson =
  (
    prepare: () => Promise<RustAnalyzerStatus>,
    evaluate: (i: C.ZeroMagicConstantGateInput) => C.ZeroMagicConstantVerdict
  ) =>
  async (raw: string): Promise<C.ZeroMagicConstantVerdict> => {
    const decoded = C.decodeZeroMagicConstantInputJson(raw);
    if (R.isFailure(decoded)) return invalidGateInput(decoded.failure);
    const { files, policy } = decoded.success;
    if (
      needsRustAnalyzer({
        files: A.map(files, (f) => f.path),
        mathPaths: policy.mathPaths,
      })
    )
      await prepare();
    return evaluate(decoded.success);
  };

export const gateOps = {
  loadRustParserRuntime,
  makeGate,
  makeGateJson,
  makeRunGateJson,
  makeSourceRunner,
};
