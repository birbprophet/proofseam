import { realpathSync } from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import type * as Scope from "effect/Scope";

import type { MemGuard } from "../mem.ts";
import {
  collectOleans,
  type DepPolicy,
  inspectorArg,
  oleanImportInspector,
  parseOleanImports,
} from "./olean-deps.ts";
import { compileCachedLeanBin, getProcessBinCache } from "./sandbox.ts";
import {
  type Args,
  type EnvMap,
  type Fs,
  leanJ,
  type LeanAuditStage,
  type OleanArtifact,
  type Spawner,
  toErr,
  type VerifierError,
} from "./types.ts";

export const makeOleanStage = Effect.fn("makeOleanStage")(function* ({
  fs,
  prefix,
}: {
  readonly fs: Fs;
  readonly prefix: string;
}) {
  const raw = yield* fs.makeTempDirectoryScoped({ prefix });
  const depDir = realpathSync(raw);
  const put = (rel: string, bytes: Uint8Array) => {
    const dest = P.join(depDir, rel);
    const mk = fs.makeDirectory(P.dirname(dest), { recursive: true });
    const opts = { flag: "wx", mode: 0o444 } as const;
    return Effect.andThen(mk, fs.writeFile(dest, bytes, opts));
  };
  return { depDir, put };
});

export const stageExternalOleans = Effect.fn("stageExternalOleans")(
  function* (i: {
    readonly spawner: Spawner;
    readonly fs: Fs;
    readonly lean: string;
    readonly env: EnvMap;
    readonly sandboxBin: string;
    readonly guard: MemGuard;
    readonly timeoutMs: number;
    readonly nonce: () => string;
    readonly run: LeanAuditStage["run"];
    readonly stage: Effect.Success<ReturnType<typeof makeOleanStage>>;
    readonly projectDir: string;
    readonly dirs: Args;
    readonly roots: DepPolicy["roots"];
    readonly metaRoots: DepPolicy["metaRoots"];
    readonly seeds: Args;
  }): Effect.fn.Return<
    ReadonlyArray<OleanArtifact>,
    VerifierError,
    Scope.Scope
  > {
    const { fs, lean } = i;
    const { depDir, put } = i.stage;
    const sync = <A>(f: () => A) => Effect.try({ try: f, catch: toErr("") });
    const [iDir, iBin] = yield* compileCachedLeanBin({
      cache: getProcessBinCache(),
      sandboxBin: i.sandboxBin,
      s: i.spawner,
      fs,
      lean,
      env: i.env,
      name: "imports",
      src: yield* sync(oleanImportInspector),
      timeoutMs: i.timeoutMs,
      opts: { guard: i.guard },
    }).pipe(Effect.mapError(toErr("")));
    const pre = iBin ? [] : [...leanJ, "--run", P.join(iDir, "imports.lean")];
    return yield* collectOleans({
      put,
      dirs: i.dirs,
      projectDir: i.projectDir,
      roots: i.roots,
      metaRoots: i.metaRoots,
      seeds: i.seeds,
      inspect: (modules) => {
        const nonce = i.nonce();
        const args = [
          ...pre,
          nonce,
          depDir,
          ...Arr.map(modules, (m) =>
            inspectorArg({ metaRoots: i.metaRoots, moduleName: m })
          ),
        ];
        return Effect.flatMap(
          i.run("audit", iBin || lean, args, { drv: iDir }),
          ({ out }) => sync(() => parseOleanImports({ out, nonce, modules }))
        );
      },
    });
  }
);
