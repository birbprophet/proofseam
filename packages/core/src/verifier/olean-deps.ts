import {
  closeSync,
  constants,
  fstatSync,
  lstatSync,
  openSync,
  readFileSync,
  realpathSync,
} from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import type { PlatformError } from "effect/PlatformError";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { resolveForbiddenDecls } from "./forbidden-decls.ts";
import { DRV_SRC, OLEAN_INSPECTOR } from "./lean-driver.ts";
import {
  AENEAS_ROOTS,
  type Args,
  auditedToolchainImport,
  DRV_STD,
  fail,
  hexHash,
  isLibraryToolchain,
  KERNEL_VERSION,
  type LeanPolicyConfig,
  MOD_RE,
  type OleanArtifact,
  RES_ROOTS,
  safe,
  sortStr,
  spf,
  toErr,
  type VerifierError,
} from "./types.ts";

export interface DepPolicy {
  readonly budgetLoc: number;
  readonly searchDirs: Args;
  readonly roots: ReadonlyMap<string, C.Sha256Digest | undefined>;
  readonly metaRoots: ReadonlySet<string>;
  readonly drvSrc: string;
  readonly forbidden: Args;
}

const ROOT_RE = /^[A-Za-z_][A-Za-z0-9_']*$/;
const OLEAN_OPEN_FLAGS =
  constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK;

const denyImport: (msg: string) => never = (msg) =>
  fail({ msg, code: "unaudited-import" });
const rootOf = (m: string) => Str.split(".")(m)[0];
const oleanRel = (m: string) => `${Str.replaceAll(".", P.sep)(m)}.olean`;
const underMeta = (roots: ReadonlySet<string> | undefined, m: string) =>
  roots?.has(rootOf(m)) === true;
export const COMPANIONS = [
  ".olean.server",
  ".olean.private",
  ".ir.sig",
  ".ir",
] as const;
const companionRel = (m: string, suffix: string) =>
  `${Str.replaceAll(".", P.sep)(m)}${suffix}`;
const present = (p: string) =>
  lstatSync(p, { throwIfNoEntry: false }) !== undefined;

export const replaceOnce = ({
  source,
  find,
  replace,
}: {
  readonly source: string;
  readonly find: string;
  readonly replace: string;
}) => {
  const parts = Str.split(find)(source);
  if (parts.length !== 2)
    fail({ msg: "Lean driver anchor drifted", code: "process-failed" });
  return Arr.join(parts, replace);
};

const nameList = (names: Args) =>
  Arr.join(
    Arr.map(names, (r) => `\`${r}`),
    ", "
  );
export const withMetaRoots = ({
  source,
  metaRoots,
}: {
  readonly source: string;
  readonly metaRoots: ReadonlySet<string>;
}) =>
  metaRoots.size === 0
    ? source
    : replaceOnce({
        source,
        find: "def metaRoots : List Name := []",
        replace: `def metaRoots : List Name := [${nameList(sortStr([...metaRoots]))}]`,
      });
const driverSource = (i: {
  readonly budgetLoc: number;
  readonly extraRoots: Args;
  readonly metaRoots: ReadonlySet<string>;
}) => {
  const { budgetLoc, extraRoots, metaRoots } = i;
  const budgeted =
    budgetLoc === C.DEFAULT_DE_BRUIJN_BUDGET_LOC
      ? DRV_SRC
      : replaceOnce({
          source: DRV_SRC,
          find: `st.1.size > ${String(C.DEFAULT_DE_BRUIJN_BUDGET_LOC)} then die`,
          replace: `st.1.size > ${String(budgetLoc)} then die`,
        });
  const rooted =
    extraRoots.length === 0
      ? budgeted
      : replaceOnce({
          source: budgeted,
          find: `(${DRV_STD} : List Name)`,
          replace: `((${DRV_STD} ++ [${nameList(extraRoots)}]) : List Name)`,
        });
  return withMetaRoots({ source: rooted, metaRoots });
};

export const resolveDepPolicy = (c: LeanPolicyConfig): DepPolicy => {
  const budgetLoc = c.maxTcbLoc ?? C.DEFAULT_DE_BRUIJN_BUDGET_LOC;
  if (!Number.isSafeInteger(budgetLoc) || budgetLoc <= 0)
    fail({ msg: "Invalid maxTcbLoc" });
  if ((c.reuseOleans === true) !== (c.oleanDir !== undefined))
    fail({ msg: "reuseOleans and oleanDir must be set together" });
  const searchDirs = [
    ...(c.leanPaths ?? []),
    ...(c.oleanDir === undefined ? [] : [c.oleanDir]),
  ];
  const deps = c.leanDeps ?? [];
  if (deps.length > 0 && searchDirs.length === 0)
    fail({ msg: "leanDeps requires leanPaths or oleanDir" });
  const declared = new Map<string, C.Sha256Digest | undefined>();
  const metaRoots = new Set<string>();
  for (const { root, sha256, meta } of deps) {
    if (!ROOT_RE.test(root) || RES_ROOTS.has(root))
      fail({ msg: `Invalid external root: ${root}` });
    if (declared.has(root)) fail({ msg: `Duplicate external root: ${root}` });
    if (sha256 !== undefined && !Schema.is(C.Sha256Digest)(sha256))
      fail({ msg: `Invalid external root digest: ${root}` });
    declared.set(root, sha256);
    if (meta === true) metaRoots.add(root);
  }
  const extra = Arr.filter(
    [...declared.keys()],
    (r) => !AENEAS_ROOTS.includes(r)
  );
  return {
    budgetLoc,
    searchDirs,
    roots: declared,
    metaRoots,
    drvSrc: driverSource({
      budgetLoc,
      extraRoots: extra,
      metaRoots,
    }),
    forbidden: resolveForbiddenDecls(c.forbiddenDecls ?? []),
  };
};

export const policyDigests = ({
  budgetLoc,
  roots,
  metaRoots,
}: Pick<DepPolicy, "budgetLoc" | "roots" | "metaRoots">): Args =>
  budgetLoc === C.DEFAULT_DE_BRUIJN_BUDGET_LOC && roots.size === 0
    ? []
    : [
        hexHash(
          Arr.join(
            [
              `policy:${String(budgetLoc)}`,
              ...sortStr(
                Arr.map([...roots], ([root, pin]) => `${root}=${pin ?? ""}`)
              ),
              ...sortStr(Arr.map([...metaRoots], (root) => `meta:${root}`)),
            ],
            "\0"
          )
        ),
      ];

export const refuseProjectShadow = ({
  projectDir,
  root,
}: {
  readonly projectDir: string;
  readonly root: string;
}) => {
  if (
    present(P.join(projectDir, `${root}.lean`)) ||
    present(P.join(projectDir, root))
  )
    denyImport(`Project source shadows external root: ${root}`);
};

export const resolveSearchDirs = (raw: Args): Args => {
  const out: Array<string> = [];
  for (const dir of raw) {
    const path = safe({ v: dir, req: true });
    if (!P.isAbsolute(path)) denyImport(`Lean path must be absolute: ${path}`);
    const st = lstatSync(path, { throwIfNoEntry: false });
    if (st === undefined) denyImport(`Lean path does not exist: ${path}`);
    if (st.isSymbolicLink()) denyImport(`Lean path is a symlink: ${path}`);
    if (!st.isDirectory()) denyImport(`Lean path is not a directory: ${path}`);
    const real = realpathSync(path);
    if (out.includes(real)) denyImport(`Duplicate Lean path: ${path}`);
    for (const root of RES_ROOTS)
      if (present(P.join(real, root)) || present(P.join(real, `${root}.olean`)))
        denyImport(`Lean path shadows toolchain root ${root}: ${path}`);
    out.push(real);
  }
  return out;
};

export const locateRoot = ({
  dirs,
  root,
}: {
  readonly dirs: Args;
  readonly root: string;
}): string => {
  const hits = Arr.filter(
    dirs,
    (d) => present(P.join(d, root)) || present(P.join(d, `${root}.olean`))
  );
  if (hits.length > 1) denyImport(`Ambiguous external root: ${root}`);
  return hits[0] ?? denyImport(`Unresolved external root: ${root}`);
};

const readOlean = (file: string): Uint8Array => {
  const fd = openSync(file, OLEAN_OPEN_FLAGS);
  const read = Result.try({
    try: () =>
      fstatSync(fd).isFile()
        ? readFileSync(fd)
        : denyImport(`External olean is not a regular file: ${file}`),
    catch: toErr(""),
  });
  closeSync(fd);
  return Result.getOrThrowWith(read, (e) => e);
};

export const readExternalOlean = ({
  dir,
  moduleName,
}: {
  readonly dir: string;
  readonly moduleName: string;
}): Uint8Array => {
  const file = P.join(dir, oleanRel(moduleName));
  if (!present(file)) denyImport(`Missing external olean: ${moduleName}`);
  if (realpathSync(file) !== file)
    denyImport(`External olean escapes its Lean path: ${moduleName}`);
  return readOlean(file);
};

const refuseCompanions = ({
  dir,
  moduleName,
}: {
  readonly dir: string;
  readonly moduleName: string;
}) => {
  for (const suffix of COMPANIONS)
    if (present(P.join(dir, companionRel(moduleName, suffix))))
      denyImport(
        `Unexpected ${suffix} companion file of plain external olean: ${moduleName}`
      );
  return [];
};

const readCompanions = ({
  dir,
  moduleName,
}: {
  readonly dir: string;
  readonly moduleName: string;
}): ReadonlyArray<readonly [string, Uint8Array]> => {
  const files = Arr.map(
    COMPANIONS,
    (suffix) => [suffix, P.join(dir, companionRel(moduleName, suffix))] as const
  );
  const found = Arr.filter(files, ([, file]) => present(file));
  if (found.length !== 0 && found.length !== files.length)
    denyImport(`Missing companion file of external olean: ${moduleName}`);
  return Arr.map(found, ([suffix, file]) => {
    if (file !== realpathSync(file))
      denyImport(`External companion escapes its Lean path: ${moduleName}`);
    return [suffix, readOlean(file)] as const;
  });
};

export const recheckStagedOleans = ({
  stageDir,
  oleans,
}: {
  readonly stageDir: string;
  readonly oleans: ReadonlyArray<OleanArtifact>;
}) => {
  for (const { moduleName, sha256 } of oleans)
    if (
      C.sha256Digest(readOlean(P.join(stageDir, oleanRel(moduleName)))) !==
      sha256
    )
      spf(`External olean changed during verification: ${moduleName}`);
  for (const { moduleName, companions = [] } of oleans)
    for (const { suffix, sha256 } of companions)
      if (
        C.sha256Digest(
          readOlean(P.join(stageDir, companionRel(moduleName, suffix)))
        ) !== sha256
      )
        spf(`External companion changed during verification: ${moduleName}`);
};

const oleanLines = (oleans: ReadonlyArray<OleanArtifact>) =>
  sortStr(
    Arr.flatMap(oleans, ({ moduleName, sha256, companions = [] }) => [
      `olean:${moduleName}\0${sha256}`,
      ...Arr.map(
        companions,
        (c) => `companion:${moduleName}\0${c.suffix}\0${c.sha256}`
      ),
    ])
  );
export const reusedOleanDigest = (oleans: ReadonlyArray<OleanArtifact>) =>
  C.sha256Digest(Arr.join(oleanLines(oleans), "\n"));

export const bindSpecHash = ({
  digests,
  oleans,
}: {
  readonly digests: Args;
  readonly oleans: ReadonlyArray<OleanArtifact>;
}) =>
  C.sha256Digest(
    Arr.join(
      sortStr([...digests, ...Arr.map(oleanLines(oleans), hexHash)]),
      "\n"
    )
  );

const groupOleansByRoot = (
  oleans: ReadonlyArray<OleanArtifact>
): ReadonlyMap<string, Array<OleanArtifact>> => {
  const byRoot = new Map<string, Array<OleanArtifact>>();
  for (const o of oleans) {
    const root = rootOf(o.moduleName);
    const list = byRoot.get(root);
    if (list === undefined) byRoot.set(root, [o]);
    else list.push(o);
  }
  return byRoot;
};

export const checkRootPins = ({
  roots,
  oleans,
}: {
  readonly roots: DepPolicy["roots"];
  readonly oleans: ReadonlyArray<OleanArtifact>;
}) => {
  for (const [root, group] of groupOleansByRoot(oleans)) {
    const pin = roots.get(root);
    const actual = reusedOleanDigest(group);
    if (pin === undefined)
      denyImport(`Unpinned external root ${root}: loaded ${actual}`);
    if (pin !== actual)
      denyImport(`External root ${root} digest ${actual} != pinned ${pin}`);
  }
};

export interface MetaDeps {
  readonly record: string;
  readonly modules: Args;
  readonly roots: ReadonlyArray<C.MetaRoot>;
}
export const NO_META_DEPS: MetaDeps = {
  record: "",
  modules: [],
  roots: [],
};
export const metaDepRecord = ({
  metaRoots,
  oleans,
}: {
  readonly metaRoots: ReadonlySet<string>;
  readonly oleans: ReadonlyArray<OleanArtifact>;
}): MetaDeps => {
  if (metaRoots.size === 0 || oleans.length === 0) return NO_META_DEPS;
  const byRoot = groupOleansByRoot(oleans);
  const found = Arr.flatMap(sortStr([...metaRoots]), (root) => {
    const own = byRoot.get(root) ?? [];
    return own.length === 0 ? [] : [{ root, sha256: reusedOleanDigest(own) }];
  });
  return found.length === 0
    ? NO_META_DEPS
    : {
        roots: found,
        record: `; ${C.metaDepsEvidence(found)}`,
        modules: Arr.filter(
          Arr.map(oleans, (o) => o.moduleName),
          (m) => underMeta(metaRoots, m)
        ),
      };
};

const META_PREFIX = "meta:";
const IMPORT_INSPECTOR_MAIN = `def main (args : List String) : IO Unit := do
  let n :: dir :: mods := args | throw <| IO.userError "bad args"
  for arg in mods do
    let isMeta := arg.startsWith "${META_PREFIX}"
    let ms := if isMeta then (arg.drop ${String(META_PREFIX.length)}).toString else arg
    let file : System.FilePath := ⟨s!"{dir}/{ms.replace "." "/"}.olean"⟩
    let (base, _) ← readModuleData file
    if isMeta then
      let split ← System.FilePath.pathExists ⟨s!"{dir}/{ms.replace "." "/"}.ir"⟩
      unless split == base.isModule do
        throw <| IO.userError s!"olean-extension {ms}: companion files do not match the module header"
      IO.println s!"{n}:OLEAN:{ms}:{String.intercalate "," (base.imports.toList.map fun i => toString i.module)}"
      continue
    if base.isModule then
      throw <| IO.userError s!"olean-extension {ms}: module-system companion files are not inspected"
    let data ← checkOleanFile ms file
    IO.println s!"{n}:OLEAN:{ms}:{String.intercalate "," (data.imports.toList.map fun i => toString i.module)}"
  IO.println s!"{n}:END:{Lean.versionString}"
def inspectSingle : IO Unit := do
`;
export const oleanImportInspector = () =>
  replaceOnce({
    source: OLEAN_INSPECTOR,
    find: "def main : IO Unit := do\n",
    replace: IMPORT_INSPECTOR_MAIN,
  });

export const parseOleanImports = ({
  out,
  nonce,
  modules,
}: {
  readonly out: string;
  readonly nonce: string;
  readonly modules: Args;
}): ReadonlyArray<Args> => {
  const lines = Str.split("\n")(out);
  if (
    lines.length !== modules.length + 2 ||
    lines[modules.length] !== `${nonce}:END:${KERNEL_VERSION}` ||
    lines[modules.length + 1] !== ""
  )
    spf("Olean inspector spoofing or bad version");
  return Arr.map(modules, (m, i) => {
    const line = lines[i] ?? "";
    const prefix = `${nonce}:OLEAN:${m}:`;
    if (!Str.startsWith(prefix)(line))
      spf("Olean inspector spoofing or bad version");
    const raw = Str.slice(prefix.length)(line);
    const imports = raw === "" ? [] : Str.split(",")(raw);
    for (const imp of imports)
      if (!MOD_RE.test(imp)) denyImport(`Invalid import in ${m}: ${imp}`);
    return imports;
  });
};

const INSPECT_CHUNK_MODULES = 128;
export const inspectorArg = ({
  metaRoots,
  moduleName,
}: {
  readonly metaRoots: ReadonlySet<string>;
  readonly moduleName: string;
}) => (underMeta(metaRoots, moduleName) ? META_PREFIX : "") + moduleName;

export const collectOleans = ({
  put,
  dirs,
  projectDir,
  roots,
  seeds,
  metaRoots,
  inspect,
}: {
  readonly put: (
    rel: string,
    bytes: Uint8Array
  ) => Effect.Effect<void, PlatformError>;
  readonly dirs: Args;
  readonly projectDir: string;
  readonly roots: DepPolicy["roots"];
  readonly seeds: Args;
  readonly metaRoots?: ReadonlySet<string> | undefined;
  readonly inspect: (
    modules: Args
  ) => Effect.Effect<ReadonlyArray<Args>, VerifierError>;
}): Effect.Effect<ReadonlyArray<OleanArtifact>, VerifierError> => {
  const seen = new Set<string>(seeds);
  const stage = (moduleName: string) =>
    Effect.gen(function* () {
      const { bytes, extra } = yield* Effect.try({
        try: () => {
          const root = rootOf(moduleName);
          refuseProjectShadow({ projectDir, root });
          const dir = locateRoot({ dirs, root });
          return {
            bytes: readExternalOlean({ dir, moduleName }),
            extra: underMeta(metaRoots, moduleName)
              ? readCompanions({ dir, moduleName })
              : refuseCompanions({ dir, moduleName }),
          };
        },
        catch: toErr(""),
      });
      yield* put(oleanRel(moduleName), bytes);
      const companions = yield* Effect.forEach(
        extra,
        ([suffix, data]) =>
          Effect.as(put(companionRel(moduleName, suffix), data), {
            suffix,
            sha256: C.sha256Digest(data),
          }),
        { concurrency: 1 }
      );
      return {
        moduleName,
        sha256: C.sha256Digest(bytes),
        ...(companions.length === 0 ? {} : { companions }),
      };
    }).pipe(Effect.mapError(toErr("")));
  const discover = (wave: Args, imports: ReadonlyArray<Args>): Args => {
    const next: Array<string> = [];
    for (const [importer, imported] of Arr.zip(wave, imports))
      for (const imp of imported) {
        const root = rootOf(imp);
        if (underMeta(metaRoots, imp) && !underMeta(metaRoots, importer))
          denyImport(`Plain external module ${importer} imports ${imp}`);
        if (!roots.has(root)) {
          if (underMeta(metaRoots, importer) && isLibraryToolchain(imp))
            continue;
          if (!auditedToolchainImport(imp))
            denyImport(`Unaudited external import: ${imp}`);
        } else if (!seen.has(imp)) {
          seen.add(imp);
          next.push(imp);
        }
      }
    return next;
  };
  const walk = (
    wave: Args
  ): Effect.Effect<ReadonlyArray<OleanArtifact>, VerifierError> =>
    Effect.gen(function* () {
      if (wave.length === 0) return [];
      const staged = yield* Effect.forEach(wave, stage, { concurrency: 1 });
      const inspected = yield* Effect.forEach(
        Arr.chunksOf(wave, INSPECT_CHUNK_MODULES),
        inspect,
        { concurrency: 1 }
      );
      const imports = Arr.flatten(inspected);
      const next = yield* Effect.try({
        try: () => discover(wave, imports),
        catch: toErr(""),
      });
      return [...staged, ...(yield* walk(next))];
    });
  return walk([...seen]);
};
