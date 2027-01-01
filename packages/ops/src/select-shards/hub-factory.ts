import { loadHeadTreeImpl, runCliImpl } from "./cli.ts";
import {
  callSpecifierImpl,
  cargoRootsImpl,
  closeFormalSuitesImpl,
  erasedSpecifierImpl,
  helperFilesImpl,
  leanImportClosureImpl,
  leanImportsImpl,
  rustTargetClosureImpl,
} from "./closures.ts";
import {
  ALL_SHARDS,
  MAX_BUFFER,
  MAX_FORMAL_SHARDS,
  PARSE_MODULES,
} from "./constants.ts";
import { parseStrictJson } from "./json.ts";
import { buildSelectOutputImpl } from "./output.ts";
import type { OutputHooks } from "./output.ts";
import {
  buildReverseImportsImpl,
  formalSuiteSecondsImpl,
  leanReverseClosureImpl,
  packSlotsImpl,
} from "./packing.ts";
import type { PackSlotsHooks } from "./packing.ts";
import { fullRun, routeFilesImpl } from "./routing.ts";
import type { RouteFlags, RouteHooks } from "./routing.ts";
import { deriveRuntimeDependentsImpl } from "./runtime-deps.ts";
import type { RuntimeDepsCtx } from "./runtime-deps.ts";
import {
  closeTriggers,
  diffSpecsJsonImpl,
  parseFormalSuitesImpl,
  parseSpecsTriggersImpl,
  twinInputsOfImpl,
} from "./specs.ts";
import type { SpecsHooks } from "./specs.ts";
import {
  isExternalPackageSpecifier,
  mapModuleOutput,
  parseModulesImpl,
  readAliases,
} from "./ts-imports.ts";
import type { TsImportHooks } from "./ts-imports.ts";
import type {
  BuildSelectOutputInput,
  CandidateTargetsInput,
  CloseFormalSuitesInput,
  DiffSpecsInput,
  FormalShard,
  FormalSuite,
  LeanImportInput,
  LeanReverseInput,
  ModuleImports,
  PackBin,
  PackSlotsInput,
  ReverseImportsInput,
  RuntimeDependents,
  RuntimeDepsInput,
  RustClosureInput,
  ScanRustFileInput,
  ScopeContext,
  SelectOutput,
  SelectPlan,
  SelectPlanInput,
  SelectShardsInput,
  SourcePair,
  SourceTree,
} from "./types.ts";

export interface HubIo {
  readonly ru: (path: string) => string;
  readonly ri: () => string;
  readonly eb: (
    cmd: string,
    args: ReadonlyArray<string>,
    input: string,
    maxBuffer: number
  ) => Buffer;
  readonly eu: (
    cmd: string,
    args: ReadonlyArray<string>,
    input: string | undefined,
    maxBuffer: number
  ) => string;
  readonly wo: (text: string) => void;
  readonly we: (text: string) => void;
  readonly wf: (out: string | undefined, payload: string) => void;
  readonly ep: string;
  readonly sp: string;
  readonly av: ReadonlyArray<string>;
  readonly rp: (p: string) => string;
  readonly rs: (p: string) => string;
  readonly de: () => Readonly<Record<string, string | undefined>>;
}

export interface HubHooks {
  readonly fj: number;
  readonly pi: RegExp;
  readonly ps: RegExp;
  readonly up: (f: unknown) => boolean;
  readonly specs: SpecsHooks;
  readonly sg: (source: string, start: number) => number;
  readonly dq: (quoted: string) => string;
  readonly bc: (literal: string, next: string) => boolean;
  readonly et: (token: string, start: number) => boolean;
  readonly el: (source: string, start: number) => boolean;
  readonly pm: (source: string) => boolean;
  readonly st: (file: string, source: string) => string;
  readonly be: (index: number) => boolean;
  readonly ifn: (code: string) => Set<string>;
  readonly oe: (found: Set<string>, erased: string | undefined) => void;
  readonly ar: (
    word: string,
    code: string,
    start: number
  ) => number | undefined;
  readonly cm: (
    code: string,
    index: number,
    end: number,
    open: number,
    found: Set<string>,
    callSpecifier: (s: string, open: number) => string
  ) => void;
  readonly ct: (input: CandidateTargetsInput) => ReadonlyArray<string>;
  readonly rp: (
    importer: string,
    modules: ReadonlyMap<string, ModuleImports>
  ) => ModuleImports;
  readonly cs: (
    suite: FormalSuite,
    tree: SourceTree,
    importsOf: (importer: string) => ReadonlyArray<string>
  ) => FormalSuite;
  readonly so: (path: string) => string;
  readonly pack: Omit<PackSlotsHooks, "formalSuiteSeconds">;
  readonly pl: (line: string, file: string) => ReadonlyArray<string>;
  readonly cr: (
    tree: SourceTree,
    dir: string,
    file: string,
    root: string,
    dirs: Set<string>
  ) => void;
  readonly sr: (input: ScanRustFileInput) => void;
  readonly mr: (rootFile: string, found: Set<string>) => Set<string>;
  readonly md: (dep: string, file: string) => boolean;
  readonly rr: (ctx: RuntimeDepsCtx) => void;
  readonly nc: ReadonlyArray<string>;
  readonly route: Omit<
    RouteHooks,
    "deriveRuntimeDependents" | "leanReverseClosure"
  >;
  readonly ss: (
    files: ReadonlyArray<unknown>,
    triggers: ReadonlySet<string>,
    routeFiles: (
      files: ReadonlyArray<unknown>,
      triggers: ReadonlySet<string>,
      context?: ScopeContext
    ) => SelectPlan
  ) => Array<string>;
  readonly output: (
    fullFormal: boolean
  ) => Omit<OutputHooks, "fixedNonShardJobs" | "packSlots">;
  readonly rs: (entry: string, symlinks: Set<string>) => void;
  readonly pr: (
    git: (args: ReadonlyArray<string>, input?: string) => Buffer
  ) => Buffer;
  readonly cd: (event: string, mainPush: boolean, base: string) => boolean;
  readonly pa: (
    event: string,
    base: string,
    git: (args: ReadonlyArray<string>, trim?: boolean) => string
  ) => void;
  readonly id: (field: string) => boolean;
  readonly sc: (input: {
    readonly changed: ReadonlyArray<string>;
    readonly closed: ReadonlyArray<FormalSuite>;
    readonly context: ScopeContext;
    readonly selectPlan: (input: SelectPlanInput) => SelectPlan;
    readonly loadSpecsTriggers: () => Set<string>;
  }) => {
    readonly plan: SelectPlan;
    readonly nextSuites: ReadonlyArray<FormalSuite> | undefined;
  };
}

export const createSelectShardsApi = (io: HubIo, h: HubHooks) => {
  const parseSpecsTriggers = (raw: unknown): Set<string> =>
    parseSpecsTriggersImpl(raw, h.specs);
  const twinInputsOf = (raw: unknown): ReadonlySet<string> =>
    twinInputsOfImpl(raw, parseSpecsTriggers);
  const readSpecs = (filePath: string): unknown =>
    parseStrictJson(io.ru(filePath));
  const loadSpecsTriggers = (filePath = "specs.json"): Set<string> =>
    parseSpecsTriggers(readSpecs(filePath));
  const parseFormalSuites = (raw: unknown): ReadonlyArray<FormalSuite> =>
    parseFormalSuitesImpl(raw, parseSpecsTriggers, h.specs);
  const loadFormalSuites = (
    filePath = "specs.json"
  ): ReadonlyArray<FormalSuite> => parseFormalSuites(readSpecs(filePath));

  const callSpecifier = (source: string, open: number): string =>
    callSpecifierImpl(source, open, h.sg, h.dq, h.bc);
  const erasedSpecifier = (source: string, start: number): string | undefined =>
    erasedSpecifierImpl(source, start, h.sg, callSpecifier, h.dq, h.et);
  const tsImportHooks: TsImportHooks = {
    skipGaps: h.sg,
    decodeQuoted: h.dq,
    callSpecifier,
    parsesAsModule: h.pm,
    isExternalPackage: (spec) => isExternalPackageSpecifier(spec, h.pi),
    isErasedExportList: h.el,
    erasedSpecifier,
    stripIfTs: h.st,
    onBadEscape: h.be,
    initialFound: h.ifn,
    onErased: h.oe,
    advanceRequireOpt: h.ar,
    checkMaskedCall: (code, index, end, open, found) => {
      h.cm(code, index, end, open, found, callSpecifier);
    },
  };

  const runReadModules = (
    sources: ReadonlyArray<SourcePair>,
    prod: boolean
  ): ReadonlyMap<string, ModuleImports> =>
    mapModuleOutput(
      io.eu(
        io.ep,
        [
          "--no-warnings",
          "--experimental-vm-modules",
          io.sp,
          PARSE_MODULES,
          ...(prod ? ["--production"] : []),
        ],
        JSON.stringify(sources),
        MAX_BUFFER
      )
    );
  const readModules = (
    sources: ReadonlyArray<SourcePair>
  ): ReadonlyMap<string, ModuleImports> => runReadModules(sources, false);
  const readProductionModules = (
    sources: ReadonlyArray<SourcePair>
  ): ReadonlyMap<string, ModuleImports> => runReadModules(sources, true);
  const helperFiles = (tree: SourceTree): ReadonlyArray<SourcePair> =>
    helperFilesImpl(tree, h.ps);

  const closeFormalSuites = ({
    suites,
    tree,
    modules = readModules(helperFiles(tree)),
  }: CloseFormalSuitesInput): ReadonlyArray<FormalSuite> =>
    closeFormalSuitesImpl(
      suites,
      tree,
      modules,
      h.rp,
      h.ct,
      readAliases,
      (suite, importsOf) => h.cs(suite, tree, importsOf)
    );

  const formalSuiteSeconds = (
    suite: Pick<FormalSuite, "path" | "breaks">
  ): number => formalSuiteSecondsImpl(suite, h.so);
  const packSlots = (input: PackSlotsInput): ReadonlyArray<FormalShard> =>
    packSlotsImpl(input, { formalSuiteSeconds, ...h.pack });
  const packFormalShards = (
    suites: ReadonlyArray<FormalSuite>
  ): ReadonlyArray<FormalShard> =>
    packSlots({ suites, numbered: suites, maxShards: MAX_FORMAL_SHARDS });
  const diffSpecsJson = (
    input: DiffSpecsInput
  ): { readonly affectedSuites: ReadonlyArray<string> } | undefined =>
    diffSpecsJsonImpl(input, parseSpecsTriggers);
  const buildReverseImports = (
    input: ReverseImportsInput
  ): ReadonlyMap<string, ReadonlySet<string>> =>
    buildReverseImportsImpl(input, {
      readAliases,
      requireParsedImports: h.rp,
      candidateTargets: h.ct,
    });

  const leanImports = (tree: SourceTree, file: string): ReadonlyArray<string> =>
    leanImportsImpl(tree, file, h.pl);
  const leanReverseClosure = (
    input: LeanReverseInput
  ): ReadonlyArray<string> | undefined =>
    leanReverseClosureImpl(input, leanImports);
  const cargoRoots = (tree: SourceTree, roots: ReadonlyArray<string>) =>
    cargoRootsImpl(tree, roots, h.cr);
  const rustTargetClosure = (input: RustClosureInput): ReadonlySet<string> =>
    rustTargetClosureImpl(input, { cargoRoots, scanFile: h.sr });
  const leanImportClosure = ({
    tree,
    rootFile,
  }: LeanImportInput): ReadonlySet<string> =>
    leanImportClosureImpl(tree, rootFile, leanImports, h.mr, h.md);

  const deriveRuntimeDependents = (
    input: RuntimeDepsInput
  ): RuntimeDependents =>
    deriveRuntimeDependentsImpl(input, {
      splitOriginal: h.so,
      isUnsafePath: h.up,
      rustTargetClosure,
      leanImportClosure,
      addAnchoredRules: h.rr,
      nativeCliSuites: h.nc,
    });

  const routeFiles = (
    files: ReadonlyArray<unknown>,
    triggers: ReadonlySet<string>,
    context?: ScopeContext
  ): SelectPlan =>
    routeFilesImpl(files, triggers, context, {
      deriveRuntimeDependents,
      leanReverseClosure,
      ...h.route,
    });

  const selectShards = ({ files, triggers }: SelectShardsInput): Array<string> =>
    h.ss(files, triggers, routeFiles);

  const selectPlan = ({
    files,
    triggers,
    context,
  }: SelectPlanInput): SelectPlan => {
    if (!Array.isArray(files) || files.length === 0)
      return { ids: [...ALL_SHARDS], fullFormal: true, reason: "empty diff" };
    try {
      return routeFiles(files, triggers, context);
    } catch (cause) {
      return fullRun(cause);
    }
  };

  const buildSelectOutput = (input: BuildSelectOutputInput): SelectOutput =>
    buildSelectOutputImpl(input, {
      fixedNonShardJobs: h.fj,
      packSlots,
      ...h.output(input.fullFormal),
    });

  const loadHeadTree = (fetchBlobs = true): SourceTree =>
    loadHeadTreeImpl(fetchBlobs, {
      git: (args, input = "") => io.eb("git", args, input, MAX_BUFFER),
      recordSymlink: h.rs,
      readPromisor: h.pr,
    });

  const runCli = (
    env: Readonly<Record<string, string | undefined>> = io.de()
  ): void =>
    runCliImpl(env, {
      git: (args, trim = true) => {
        const out = io.eu("git", args, undefined, MAX_BUFFER);
        return trim ? out.trim() : out;
      },
      writeStderr: io.we,
      writeOutput: io.wf,
      loadHeadTree,
      loadFormalSuites,
      closeFormalSuites,
      readProductionModules,
      buildReverseImports,
      diffSpecsJson,
      deriveRuntimeDependents,
      readSpecs,
      twinInputsOf,
      buildSelectOutput,
      canDiff: h.cd,
      pushAnc: h.pa,
      isDel: h.id,
      selectClosed: ({ changed, closed, context }) =>
        h.sc({ changed, closed, context, selectPlan, loadSpecsTriggers }),
    });

  const maybeRunMain = (): void => {
    const argv1 = io.av[1];
    if (argv1 === undefined || argv1 === "") return;
    let isMain = false;
    try {
      isMain = io.rp(io.rs(argv1)) === io.rp(io.sp);
    } catch {
      isMain = false;
    }
    if (!isMain) return;
    if (io.av[2] === PARSE_MODULES)
      io.wo(
        parseModulesImpl(
          io.ri(),
          io.av[3] === "--production",
          h.ps,
          tsImportHooks
        )
      );
    else runCli();
  };

  return {
    parseSpecsTriggers,
    twinInputsOf,
    loadSpecsTriggers,
    parseFormalSuites,
    loadFormalSuites,
    readModules,
    readProductionModules,
    helperFiles,
    closeFormalSuites,
    formalSuiteSeconds,
    packFormalShards,
    diffSpecsJson,
    buildReverseImports,
    leanReverseClosure,
    rustTargetClosure,
    leanImportClosure,
    deriveRuntimeDependents,
    selectShards,
    selectPlan,
    buildSelectOutput,
    runCli,
    maybeRunMain,
    closeTriggers,
  };
};

export type HubPackBin = PackBin;
export type HubRouteFlags = RouteFlags;
