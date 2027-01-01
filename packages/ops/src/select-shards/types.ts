export type JsonValue =
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonValue>
  | { readonly [key: string]: JsonValue };

export type JsonVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonVal>
  | { readonly [key: string]: JsonVal };

export type JsonRec = Readonly<Record<string, JsonVal>>;

export interface FormalSuite {
  readonly path: string;
  readonly breaks: number;
  readonly inputs: ReadonlySet<string>;
  readonly closure?: ReadonlySet<string>;
}

export interface ModuleImports {
  readonly error: string;
  readonly specifiers: ReadonlyArray<string>;
}

export interface SourceTree {
  readonly files: ReadonlySet<string>;
  readonly symlinks: ReadonlySet<string>;
  readonly read: (path: string) => string;
}

export interface FormalShard {
  readonly slots: ReadonlyArray<number>;
  readonly total: number;
  readonly seconds: number;
}

export interface CoreShard {
  readonly files: ReadonlyArray<string>;
  readonly seconds: number;
}

export interface DogfoodShard {
  readonly modules: ReadonlyArray<string>;
  readonly extras: boolean;
  readonly seconds: number;
}

export interface RuntimeRule {
  readonly label: string;
  readonly match: (file: string) => boolean;
  readonly suites: ReadonlySet<string>;
}

export interface RuntimeDependents {
  readonly direct: ReadonlyMap<string, ReadonlySet<string>>;
  readonly rules: ReadonlyArray<RuntimeRule>;
}

export interface ScopeContext {
  readonly dependents?: ReadonlyMap<string, ReadonlySet<string>>;
  readonly coreCandidates?: ReadonlyArray<string>;
  readonly leanModules?: ReadonlyArray<string>;
  readonly twinInputs?: ReadonlySet<string>;
  readonly specsAffected?: ReadonlyArray<string>;
  readonly tree?: SourceTree;
  readonly suites?: ReadonlyArray<FormalSuite>;
  readonly runtimeDependents?: RuntimeDependents;
}

export interface SelectPlan {
  readonly reason?: string;
  readonly ids: ReadonlyArray<string>;
  readonly fullFormal: boolean;
  readonly coreFiles?: ReadonlyArray<string>;
  readonly dogfoodModules?: ReadonlyArray<string>;
  readonly formalTargets?: ReadonlyArray<string>;
}

export interface SelectMatrixEntry {
  readonly id:
    | `formal-${number}`
    | "lean"
    | `core-${number}`
    | `dogfood-${number}`;
  readonly formal: boolean;
  readonly formal_scoped?: boolean;
  readonly formal_slots?: string;
  readonly formal_total?: number;
  readonly formal_targets?: string;
  readonly lean: boolean;
  readonly core_mbt: boolean;
  readonly core_shard?: string;
  readonly core_files?: string;
  readonly dogfood: boolean;
  readonly dogfood_modules?: string;
  readonly dogfood_extras?: boolean;
}

export interface SelectOutput {
  readonly matrix: ReadonlyArray<SelectMatrixEntry>;
  readonly has_shards: boolean;
  readonly packages: boolean;
  readonly rust: boolean;
  readonly payload: string;
  readonly summary: string;
}

export interface PackBin {
  readonly slots: Array<number>;
  readonly workers: Array<number>;
  seconds: number;
}

export type SourcePair = readonly [file: string, source: string];
export type AliasList = ReadonlyArray<readonly [string, string]>;

export interface CandidateTargetsInput {
  readonly importer: string;
  readonly specifier: string;
  readonly aliases: AliasList;
  readonly tree: SourceTree;
}

export interface CloseFormalSuitesInput {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly tree: SourceTree;
  readonly modules?: ReadonlyMap<string, ModuleImports>;
}

export interface PackSlotsInput {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly numbered: ReadonlyArray<FormalSuite>;
  readonly targetSeconds?: number | undefined;
  readonly maxShards?: number | undefined;
}

export interface DiffSpecsInput {
  readonly baseRaw: string;
  readonly headRaw: string;
}

export interface ReverseImportsInput {
  readonly tree: SourceTree;
  readonly modules: ReadonlyMap<string, ModuleImports>;
}

export interface LeanReverseInput {
  readonly tree: SourceTree;
  readonly changedLean: ReadonlyArray<string>;
}

export interface RustClosureInput {
  readonly tree: SourceTree;
  readonly targetFile: string;
  readonly crateSrcRoots?: ReadonlyArray<string>;
}

export interface ScanRustFileInput {
  readonly tree: SourceTree;
  readonly file: string;
  readonly dir: string;
  readonly found: Set<string>;
  readonly bases: ReadonlyMap<string, string | undefined>;
  readonly enqueue: (file: string, base?: string) => void;
  readonly resolveInput: (name: string) => string;
}

export interface LeanImportInput {
  readonly tree: SourceTree;
  readonly rootFile: string;
}

export interface RuntimeDepsInput {
  readonly tree: SourceTree;
  readonly suites: ReadonlyArray<FormalSuite>;
}

export interface SelectShardsInput {
  readonly files: ReadonlyArray<unknown>;
  readonly triggers: ReadonlySet<string>;
}

export interface SelectPlanInput {
  readonly files: ReadonlyArray<unknown>;
  readonly triggers: ReadonlySet<string>;
  readonly context?: ScopeContext;
}

export type BuildSelectOutputInput = SelectPlan & {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly changed: ReadonlyArray<string>;
  readonly coreCandidates?: ReadonlyArray<string>;
  readonly leanModules?: ReadonlyArray<string>;
};
