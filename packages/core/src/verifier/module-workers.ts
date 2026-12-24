import { lstatSync, readdirSync } from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { COMPANIONS } from "./olean-deps.ts";
import {
  type Args,
  type Pair,
  spf,
  toErr,
  type VerifierError,
} from "./types.ts";

export interface WorkerBuild {
  readonly tcbLoc: number;
  readonly meta: ReadonlyMap<string, readonly [number, Args]>;
  readonly auxSet: ReadonlySet<string>;
}

const relOf = (m: string) => Str.replaceAll(".", P.sep)(m);
const stampOf = (file: string) => {
  const st = lstatSync(file, { bigint: true, throwIfNoEntry: false });
  return st === undefined
    ? undefined
    : Arr.join(Arr.map([st.ino, st.size, st.ctimeNs], String), ":");
};
const sealed = (file: string) => {
  if (lstatSync(file, { throwIfNoEntry: false })?.isFile() !== true)
    spf(`Build output is not a regular file: ${file}`);
  return stampOf(file);
};

const stagedFiles = (dir: string, prefix = ""): Args =>
  Arr.flatMap(readdirSync(dir, { withFileTypes: true }), (entry) => {
    const rel = P.join(prefix, entry.name);
    return entry.isDirectory()
      ? stagedFiles(P.join(dir, entry.name), rel)
      : [rel];
  });

const sealOutputs = ({
  stageDir,
  moduleName,
}: {
  readonly stageDir: string;
  readonly moduleName: string;
}) => {
  const companions = Arr.filter(
    Arr.map(COMPANIONS, (suffix) => `${relOf(moduleName)}${suffix}`),
    (rel) =>
      lstatSync(P.join(stageDir, rel), { throwIfNoEntry: false }) !== undefined
  );
  return Arr.map(
    [`${relOf(moduleName)}.olean`, ...companions],
    (rel) => [rel, sealed(P.join(stageDir, rel))] as const
  );
};

const checkStamps = ({
  stageDir,
  stamps,
}: {
  readonly stageDir: string;
  readonly stamps: ReadonlyMap<string, string | undefined>;
}) => {
  const found = stagedFiles(stageDir);
  for (const rel of found)
    if (stamps.get(rel) !== stampOf(P.join(stageDir, rel)))
      spf(`Unexpected or changed build output: ${rel}`);
  if (found.length !== stamps.size) spf("Build output disappeared");
};

export const buildModules = Effect.fn("buildModules")(function* (i: {
  readonly closure: Args;
  readonly files: ReadonlyArray<Pair>;
  readonly stageDir: string;
  readonly stdRoot: boolean;
  readonly nonce: () => string;
  readonly run: (
    nonce: string,
    args: Args
  ) => Effect.Effect<string, VerifierError>;
  readonly parse: (out: string, nonce: string) => WorkerBuild;
}): Effect.fn.Return<WorkerBuild, VerifierError> {
  const { closure, files, stageDir } = i;
  const sync = <A>(f: () => A) => Effect.try({ try: f, catch: toErr("") });
  const meta = new Map<string, readonly [number, Args]>();
  const auxSet = new Set<string>();
  const sourceStamps = yield* sync(() =>
    Arr.map(files, ([m]) => {
      const rel = `${relOf(m)}.lean`;
      return [rel, stampOf(P.join(stageDir, rel))] as const;
    })
  );
  const stamps = new Map<string, string | undefined>(sourceStamps);
  let tcbLoc = 0;
  const buildOne = (moduleName: string, at: number) => {
    const nonce = i.nonce();
    const resumed = [
      "--after",
      String(tcbLoc),
      i.stdRoot ? "std" : "partial",
      String(at),
      ...Arr.take(closure, at),
    ];
    const args = [...(at === 0 ? [] : resumed), moduleName];
    const record = (out: string) =>
      sync(() => {
        const built = i.parse(out, nonce);
        const row =
          built.meta.get(moduleName) ??
          spf(`Build worker skipped ${moduleName}`);
        if (built.tcbLoc !== tcbLoc + row[0])
          spf("Build worker miscounted TCB LOC");
        tcbLoc = built.tcbLoc;
        meta.set(moduleName, row);
        for (const aux of built.auxSet) auxSet.add(aux);
        for (const [rel, stamp] of sealOutputs({ stageDir, moduleName }))
          stamps.set(rel, stamp);
        checkStamps({ stageDir, stamps });
      });
    return Effect.flatMap(i.run(nonce, args), record);
  };
  yield* Effect.forEach(closure, buildOne, { concurrency: 1, discard: true });
  return { tcbLoc, meta, auxSet };
});

export const exactReplay = (i: {
  readonly closure: Args;
  readonly nonce: () => string;
  readonly checker: (
    moduleName: string
  ) => Effect.Effect<unknown, VerifierError>;
  readonly driver: (
    nonce: string,
    moduleName: string
  ) => Effect.Effect<string, VerifierError>;
}) => {
  const parents = new Set(
    Arr.flatMap(i.closure, (m) => {
      const parts = Str.split(".")(m);
      return Arr.map(parts, (_, n) => Arr.join(Arr.take(parts, n), "."));
    })
  );
  return (moduleName: string): Effect.Effect<unknown, VerifierError> => {
    if (!parents.has(moduleName)) return i.checker(moduleName);
    const nonce = i.nonce();
    return Effect.flatMap(i.driver(nonce, moduleName), (out) =>
      Effect.try({
        try: () => {
          if (out !== `${nonce}:REPLAYED:${moduleName}\n`)
            spf(`Kernel replay did not finish: ${moduleName}`);
        },
        catch: toErr(""),
      })
    );
  };
};

export const afterModules =
  (args: Args) =>
  (error: unknown): unknown => {
    const at = args.indexOf("--after");
    if (at < 0 || typeof error !== "string") return error;
    const prior = Arr.take(Arr.drop(args, at + 4), Number(args[at + 3]));
    const rows = Arr.map(
      prior,
      (m) => `${Str.repeat(16)("0")}:MODLOC:${m}:0::\n`
    );
    return Arr.join([...rows, error], "");
  };
