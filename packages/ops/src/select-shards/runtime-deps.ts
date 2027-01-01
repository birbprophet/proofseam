import {
  BUG_REPLAY_MANIFEST_PATH,
  CODE_FILE,
  CONTRACT_LOCK_PATH,
  kcheckTargets,
  TCB_MANIFEST_PATH,
} from "./constants.ts";
import { readJsonObjectPaths } from "./json.ts";
import type {
  FormalSuite,
  RuntimeDependents,
  RuntimeRule,
  SourceTree,
} from "./types.ts";

export interface RuntimeDepsCtx {
  readonly mutants: ReadonlyArray<string>;
  readonly sdf: string;
  readonly arithmetic: string;
  readonly present: (candidates: ReadonlyArray<string>) => Set<string>;
  readonly addDirect: (file: string, consumers: ReadonlySet<string>) => void;
  readonly addRule: (
    label: string,
    match: (file: string) => boolean,
    candidates: ReadonlyArray<string>
  ) => void;
  readonly native: (
    targetFile: string,
    crateSrcRoots: ReadonlyArray<string>,
    consumers: Set<string>
  ) => void;
  readonly readPaths: (
    file: string,
    field: string,
    key?: string
  ) => ReadonlyArray<string>;
  readonly ts: ReadonlySet<string>;
  readonly ls: ReadonlySet<string>;
  readonly bs: ReadonlySet<string>;
  readonly pc: (file: string) => boolean;
  readonly tb: (file: string) => boolean;
  readonly we: (file: string) => boolean;
  readonly ni: (file: string) => boolean;
  readonly ss: ReadonlyArray<string>;
  readonly tl: ReadonlyArray<string>;
  readonly el: ReadonlyArray<string>;
  readonly wl: ReadonlyArray<string>;
  readonly il: ReadonlyArray<string>;
  readonly nc: (consumers: Set<string>) => void;
  readonly an: ReadonlyArray<string>;
  readonly cn: ReadonlyArray<string>;
}

export interface RuntimeDepsHooks {
  readonly splitOriginal: (path: string) => string;
  readonly isUnsafePath: (f: unknown) => boolean;
  readonly rustTargetClosure: (input: {
    readonly tree: SourceTree;
    readonly targetFile: string;
    readonly crateSrcRoots?: ReadonlyArray<string>;
  }) => ReadonlySet<string>;
  readonly leanImportClosure: (input: {
    readonly tree: SourceTree;
    readonly rootFile: string;
  }) => ReadonlySet<string>;
  readonly addAnchoredRules: (ctx: RuntimeDepsCtx) => void;
  readonly nativeCliSuites: ReadonlyArray<string>;
}

export const deriveRuntimeDependentsImpl = (
  {
    tree,
    suites,
  }: {
    readonly tree: SourceTree;
    readonly suites: ReadonlyArray<FormalSuite>;
  },
  hooks: RuntimeDepsHooks
): RuntimeDependents => {
  const suitePaths = new Set(suites.map((suite) => suite.path));
  const present = (candidates: ReadonlyArray<string>): Set<string> =>
    new Set(candidates.filter((candidate) => suitePaths.has(candidate)));
  const direct = new Map<string, Set<string>>();
  const addDirect = (file: string, consumers: ReadonlySet<string>): void => {
    if (consumers.size === 0) return;
    const set = direct.get(file) ?? new Set<string>();
    for (const suite of consumers) set.add(suite);
    direct.set(file, set);
  };
  const rules: Array<RuntimeRule> = [];
  const addRule = (
    label: string,
    match: (file: string) => boolean,
    candidates: ReadonlyArray<string>
  ): void => {
    const consumers = present(candidates);
    if (consumers.size > 0) rules.push({ label, match, suites: consumers });
  };
  const native = (
    targetFile: string,
    crateSrcRoots: ReadonlyArray<string>,
    consumers: Set<string>
  ): void => {
    if (consumers.size === 0) return;
    for (const file of hooks.rustTargetClosure({
      tree,
      targetFile,
      crateSrcRoots,
    }))
      addDirect(file, consumers);
  };
  const readPaths = (
    file: string,
    field: string,
    key = "path"
  ): ReadonlyArray<string> =>
    readJsonObjectPaths(tree, file, field, hooks.isUnsafePath, key);

  const mutants = [...suitePaths].filter((path) =>
    /^packages\/core\/src\/verifier\/kcheck-.*-mutants\.mbt\.test\.ts$/u.test(
      path
    )
  );
  const sdf = "packages/core/src/realize/sdf-equiv.mbt.test.ts";
  const arithmetic =
    "packages/core/src/realize/rust-realize-arithmetic.mbt.test.ts";

  for (const [target, families] of Object.entries(kcheckTargets)) {
    const consumers = new Set(
      mutants.filter((path) =>
        [...families, "harness"].some((name) =>
          hooks
            .splitOriginal(path)
            .endsWith(`/kcheck-${name}-mutants.mbt.test.ts`)
        )
      )
    );
    native(
      `rust/proofseam-kcheck/tests/${target}.rs`,
      ["rust/proofseam-kcheck-core/src", "rust/proofseam-kcheck/src"],
      consumers
    );
  }
  native(
    "rust/proofseam-core/examples/sdf_eval.rs",
    ["rust/proofseam-core/src"],
    present([sdf])
  );

  const sdfSuites = present([sdf]);
  if (sdfSuites.size > 0)
    for (const file of hooks.leanImportClosure({
      tree,
      rootFile: "lean/proofseam/sdf.lean",
    }))
      addDirect(file, sdfSuites);

  const tcbSuiteList = ["packages/ops/src/tcb-manifest-guard.mbt.test.ts"];
  const tcbSuites = present(tcbSuiteList);
  if (tcbSuites.size > 0) {
    addDirect("packages/core/src/verifier/lean-driver.ts", tcbSuites);
    for (const file of readPaths(TCB_MANIFEST_PATH, "files"))
      addDirect(file, tcbSuites);
  }

  addRule(
    "contract-mirror-guard",
    (file) =>
      file === "packages/core/src/contract/index.ts" ||
      file === "packages/cli/src/contract.ts",
    ["packages/ops/src/contract-mirror-guard.mbt.test.ts"]
  );

  const lockSelfSuites = present([
    "packages/ops/src/contract-lock-self.mbt.test.ts",
    "packages/ops/src/contract-lock-self-2.mbt.test.ts",
    "packages/ops/src/protocols.mbt.test.ts",
  ]);
  if (lockSelfSuites.size > 0) addDirect(CONTRACT_LOCK_PATH, lockSelfSuites);

  const bugReplaySuites = present(["packages/ops/src/bug-replay.mbt.test.ts"]);
  if (bugReplaySuites.size > 0)
    addDirect(BUG_REPLAY_MANIFEST_PATH, bugReplaySuites);

  const walkSuiteList = ["packages/ops/src/select-shards.mbt.test.ts"];
  const selectShardsSuites = present(walkSuiteList);
  if (selectShardsSuites.size > 0)
    for (const suitePath of suitePaths)
      addDirect(suitePath, selectShardsSuites);

  const isProdCode = (file: string): boolean =>
    !file.endsWith(".test.ts") && !file.endsWith(".fake.ts");
  const isTcbBase = (file: string): boolean =>
    (file.startsWith("lean/") &&
      file.endsWith(".lean") &&
      !file.startsWith("lean/.lake/") &&
      !file.startsWith("lean/pbt/")) ||
    (file.startsWith("rust/proofseam-kcheck-core/src/") &&
      file.endsWith(".rs"));
  const isWalkExtra = (file: string): boolean =>
    (file.startsWith("lean/proofseam/") && file.endsWith(".lean")) ||
    file.startsWith(".github/workflows/");
  const isNotIgnoredDir = (file: string): boolean =>
    !file.includes("/node_modules/") && !file.includes("/dist/");

  hooks.addAnchoredRules({
    mutants,
    sdf,
    arithmetic,
    present,
    addDirect,
    addRule,
    native,
    readPaths,
    ts: tcbSuites,
    ls: lockSelfSuites,
    bs: bugReplaySuites,
    pc: isProdCode,
    tb: isTcbBase,
    we: isWalkExtra,
    ni: isNotIgnoredDir,
    ss: [
      "packages/core/src/contract/coverage-drop.mbt.test.ts",
      "packages/core/src/contract/fault-strength-diff.mbt.test.ts",
      "packages/ops/src/select-shards.mbt.test.ts",
      "packages/ops/src/select-shards-imports.mbt.test.ts",
    ],
    tl: tcbSuiteList,
    el: ["packages/ops/src/eager-import-guard.mbt.test.ts"],
    wl: walkSuiteList,
    il: ["packages/ops/src/select-shards-imports.mbt.test.ts"],
    nc: (consumers) => {
      native(
        "rust/proofseam-core/src/lib.rs",
        ["rust/proofseam-core/src"],
        consumers
      );
    },
    an: [...mutants, arithmetic, sdf],
    cn: [sdf, arithmetic],
  });

  addRule(
    "native-cli-build",
    (file) =>
      /^packages\/(?:cli|core)\/src\//u.test(file) &&
      CODE_FILE.test(file) &&
      isProdCode(file),
    hooks.nativeCliSuites
  );

  return { direct, rules };
};

export const runtimeSuitesForFile = ({
  file,
  runtime,
}: {
  readonly file: string;
  readonly runtime: RuntimeDependents;
}): ReadonlySet<string> => {
  const matched = new Set<string>();
  const directHit = runtime.direct.get(file);
  if (directHit !== undefined)
    for (const suite of directHit) matched.add(suite);
  for (const rule of runtime.rules)
    if (rule.match(file)) for (const suite of rule.suites) matched.add(suite);
  return matched;
};
