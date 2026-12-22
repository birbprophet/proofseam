import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Fiber from "effect/Fiber";
import * as Layer from "effect/Layer";
import * as Rec from "effect/Record";
import * as Schedule from "effect/Schedule";
import * as Scope from "effect/Scope";
import * as Str from "effect/String";

const LEAN = `#!/bin/sh
root="\${0%/*}"
root="\${root%/*}"
while [ "$1" != "-R" ] && [ "$1" != "--run" ]; do shift; done
if [ "$1" = "--run" ]; then
  if [ -f "$2" ]; then echo "use $2" >> "$root/log"; else echo "missing $2" >> "$root/log"; fi
  exit 1
fi
echo "build $2" >> "$root/log"
read -r mode < "$root/compile" || true
case "$mode" in
  fail) exit 1 ;;
  hang) exec sleep 60 ;;
esac
: > "$4"
`;
const LEANC = `#!/bin/sh
root="\${0%/*}"
root="\${root%/*}"
printf '#!/bin/sh\\necho "use $0" >> "%s/log"\\nexit 1\\n' "$root" > "$4"
chmod +x "$4"
`;
const SANDBOX = `#!/bin/sh
while [ "$1" != "--" ]; do shift; done
shift
exec "$@"
`;
const MODES = {
  strictA: { sandboxMode: "strict", command: "a", shared: true },
  strictB: { sandboxMode: "strict", command: "b", shared: true },
  auto: { sandboxMode: "auto", command: "a", shared: true },
  degraded: { sandboxMode: "auto", command: "broken", shared: false },
  off: { sandboxMode: "off", command: "a", shared: false },
} as const;
const MODE_KEYS = [
  "strictA",
  "strictA",
  "strictB",
  "auto",
  "degraded",
  "off",
] as const;
const LONG_MODES = ["strictA", "auto", "degraded", "off"] as const;
const LONG_COMPILES = ["ok", "fail", "hang"] as const;
const COMPILES = ["ok", "ok", "fail", "hang"] as const;
interface Step {
  readonly mode: (typeof MODE_KEYS)[number];
  readonly compile: (typeof COMPILES)[number];
}
type CompileMode = (typeof COMPILES)[number];
interface LongRun {
  readonly mode: (typeof LONG_MODES)[number];
  readonly withCache: boolean;
  readonly steps: ReadonlyArray<CompileMode>;
}

const write = (file: string, text: string) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text, { mode: 0o755 });
};

const install = (root: string) => {
  write(path.join(root, "bin/lean"), LEAN);
  write(path.join(root, "bin/leanc"), LEANC);
  write(path.join(root, "bin/leanchecker"), "#!/bin/sh\nexit 1\n");
  write(path.join(root, "a"), SANDBOX);
  write(path.join(root, "b"), SANDBOX);
  write(path.join(root, "broken"), "#!/bin/sh\nexit 1\n");
  write(
    path.join(root, "project/Sample.lean"),
    "theorem t : True := trivial\n"
  );
  write(path.join(root, "log"), "");
  fs.mkdirSync(path.join(root, "lib/lean"), { recursive: true });
};

const CASES = Arr.flatMap(Rec.toEntries(MODES), ([mode, { shared }]) => [
  ...Arr.map(["ok", "fail", "hang"], (compile) => `${mode} ${compile}`),
  ...(shared ? [`${mode} reused`] : []),
]);

const LONG_CASES = Arr.flatMap(LONG_MODES, (mode) =>
  Arr.flatMap([false, true] as const, (withCache) =>
    Arr.map(
      ["ok", "fail", "hang", "reused"],
      (outcome) => `${mode} ${withCache ? "cached" : "uncached"} ${outcome}`
    )
  )
);

const makeLog = (root: string) => {
  const logged = (tag: string) =>
    Arr.map(
      Arr.filter(
        Str.split("\n")(fs.readFileSync(path.join(root, "log"), "utf8")),
        Str.startsWith(tag)
      ),
      Str.slice(tag.length)
    );
  return {
    builds: () => logged("build "),
    uses: () => logged("use "),
    missing: () => logged("missing "),
  };
};

const runCall = Effect.fnUntraced(function* (
  verify: Effect.Effect<unknown>,
  log: ReturnType<typeof makeLog>,
  built: ReadonlyArray<string>,
  used: ReadonlyArray<string>,
  interrupt: boolean
) {
  if (interrupt) {
    const fiber = yield* Effect.forkChild(verify);
    yield* Effect.sync(
      () =>
        log.builds().length > built.length || log.uses().length > used.length
    ).pipe(
      Effect.repeat({
        until: (started) => started,
        schedule: Schedule.spaced(1),
      })
    );
    yield* Fiber.interrupt(fiber);
  } else yield* verify;
});

const replay = Effect.fnUntraced(function* (
  root: string,
  driverCache: V.LeanDriverCache,
  steps: ReadonlyArray<Step>,
  seen: Set<string>
) {
  install(root);
  const log = makeLog(root);
  const held = new Map<string, string>();
  for (const { mode, compile } of steps) {
    const { sandboxMode, command, shared } = MODES[mode];
    fs.writeFileSync(path.join(root, "compile"), compile);
    const [built, used] = [log.builds(), log.uses()];
    const verify = Effect.flatMap(V.VerifierBackend, (backend) =>
      backend.verifyModule({
        moduleName: "Sample",
        specHash: "unpinned",
        sourcePath: "Sample.lean",
      })
    ).pipe(
      Effect.provide(
        V.makeLean4VerifierLayer({
          projectDir: path.join(root, "project"),
          workspaceDir: path.join(root, "project"),
          lakeCommand: path.join(root, "bin/lake"),
          sandboxMode,
          sandboxCommand: path.join(root, command),
          driverCache,
        }).pipe(Layer.provide(NodeServices.layer))
      ),
      Effect.result
    );
    const reused = shared ? held.get(command) : undefined;
    seen.add(`${mode} ${reused === undefined ? compile : "reused"}`);
    yield* runCall(
      verify,
      log,
      built,
      used,
      reused === undefined && compile === "hang"
    );
    assert.deepStrictEqual(log.missing(), [], `${mode} ${compile}`);
    const fresh = Arr.drop(log.builds(), built.length);
    const drivers = Arr.drop(log.uses(), used.length);
    if (reused !== undefined) {
      assert.deepStrictEqual([fresh, drivers], [[], [reused]], mode);
    } else {
      assert.strictEqual(fresh.length, 1, mode);
      const [dir] = fresh;
      assert.notInclude(built, dir);
      assert.deepStrictEqual(
        Arr.map(drivers, path.dirname),
        compile === "hang" ? [] : fresh
      );
      const [driver] = drivers;
      if (compile === "ok" && shared && driver !== undefined)
        held.set(command, driver);
    }
    assert.sameMembers(
      Arr.filter(log.builds(), (dir) => fs.existsSync(dir)),
      Arr.map([...held.values()], path.dirname),
      `${mode} ${compile}`
    );
  }
});

const replayLongLived = Effect.fnUntraced(function* (
  root: string,
  mode: (typeof LONG_MODES)[number],
  withCache: boolean,
  steps: ReadonlyArray<CompileMode>,
  seen: Set<string>
) {
  install(root);
  const log = makeLog(root);
  const { sandboxMode, command, shared } = MODES[mode];
  const usesShared = withCache && shared;
  const label = `${mode} ${withCache ? "cached" : "uncached"}`;
  const driverCache = withCache ? V.makeLeanDriverCache() : undefined;
  const layerScope = yield* Scope.make();
  yield* Effect.addFinalizer(() =>
    Effect.andThen(
      Scope.close(layerScope, Exit.void),
      Effect.sync(() => driverCache?.dispose())
    )
  );
  const services = yield* Layer.build(
    V.makeLean4VerifierLayer({
      projectDir: path.join(root, "project"),
      workspaceDir: path.join(root, "project"),
      lakeCommand: path.join(root, "bin/lake"),
      sandboxMode,
      sandboxCommand: path.join(root, command),
      ...(driverCache !== undefined ? { driverCache } : {}),
    }).pipe(Layer.provide(NodeServices.layer))
  ).pipe(Scope.provide(layerScope));
  const backend = Context.get(services, V.VerifierBackend);
  let held: string | undefined = undefined;
  for (const compile of steps) {
    fs.writeFileSync(path.join(root, "compile"), compile);
    const [built, used] = [log.builds(), log.uses()];
    const verify = backend
      .verifyModule({
        moduleName: "Sample",
        specHash: "unpinned",
        sourcePath: "Sample.lean",
      })
      .pipe(Effect.result);
    seen.add(`${label} ${held === undefined ? compile : "reused"}`);
    yield* runCall(
      verify,
      log,
      built,
      used,
      held === undefined && compile === "hang"
    );
    assert.deepStrictEqual(log.missing(), [], `${label} ${compile}`);
    const fresh = Arr.drop(log.builds(), built.length);
    const drivers = Arr.drop(log.uses(), used.length);
    if (held !== undefined) {
      assert.deepStrictEqual([fresh, drivers], [[], [held]], label);
    } else {
      assert.strictEqual(fresh.length, 1, label);
      const [dir] = fresh;
      assert.notInclude(built, dir);
      if (compile === "fail") {
        assert.deepStrictEqual(
          drivers,
          dir !== undefined ? [path.join(dir, "d.lean")] : [],
          `${label} fail`
        );
        assert.isFalse(
          dir !== undefined && fs.existsSync(dir),
          `${label} fail`
        );
      } else if (compile === "hang") {
        assert.deepStrictEqual(drivers, [], `${label} hang`);
        assert.isFalse(
          dir !== undefined && fs.existsSync(dir),
          `${label} hang`
        );
      } else {
        assert.deepStrictEqual(Arr.map(drivers, path.dirname), fresh, label);
        const [driver] = drivers;
        if (driver !== undefined) held = driver;
      }
    }
    assert.sameMembers(
      Arr.filter(log.builds(), (dir) => fs.existsSync(dir)),
      held !== undefined ? [path.dirname(held)] : [],
      `${label} ${compile}`
    );
  }
  yield* Scope.close(layerScope, Exit.void);
  assert.sameMembers(
    Arr.filter(log.builds(), (dir) => fs.existsSync(dir)),
    usesShared && held !== undefined ? [path.dirname(held)] : [],
    `${label} after layer close`
  );
  if (driverCache !== undefined) {
    driverCache.dispose();
    assert.deepStrictEqual(
      Arr.filter(log.builds(), (dir) => fs.existsSync(dir)),
      [],
      `${label} after cache dispose`
    );
  }
});

const withRoot = <A, E, R>(f: (root: string) => Effect.Effect<A, E, R>) =>
  Effect.scoped(
    Effect.gen(function* () {
      const root = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "driver-cache-"))
          )
        ),
        (dir) =>
          Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
      );
      return yield* f(root);
    })
  );

it.live(
  "shares a driver only inside one effective sandbox and leaves no failed build behind",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const runs: Array<ReadonlyArray<Step>> = [];
      const verdict = yield* checkTape({
        seed: 0xd21_7e2,
        runs: 9,
        gen: (t): ReadonlyArray<Step> =>
          Arr.makeBy(5, () => ({
            mode: t.pick(MODE_KEYS) ?? "strictA",
            compile: t.pick(COMPILES) ?? "ok",
          })),
        prop: (steps) =>
          Effect.sync(() => {
            runs.push(steps);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      yield* Effect.forEach(
        runs,
        (steps) =>
          withRoot((root) =>
            Effect.gen(function* () {
              const cache = yield* Effect.acquireRelease(
                Effect.sync(() => V.makeLeanDriverCache()),
                (c) => Effect.sync(() => c.dispose())
              );
              yield* replay(root, cache, steps, seen);
            })
          ),
        { concurrency: 4, discard: true }
      );
      assert.sameMembers([...seen], CASES);
    }),
  60_000
);

it.live(
  "cleans up failed and interrupted builds immediately on a long-lived verifier backend",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const runs: Array<LongRun> = [];
      const verdict = yield* checkTape({
        seed: 0x51c_3a2,
        runs: 16,
        gen: (t): LongRun => ({
          mode: t.pick(LONG_MODES) ?? "strictA",
          withCache: t.int(0, 1) === 1,
          steps: Arr.makeBy(4, () => t.pick(LONG_COMPILES) ?? "ok"),
        }),
        prop: (run) =>
          Effect.sync(() => {
            runs.push(run);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      yield* Effect.forEach(
        runs,
        ({ mode, withCache, steps }) =>
          withRoot((root) =>
            replayLongLived(root, mode, withCache, steps, seen)
          ),
        { concurrency: 4, discard: true }
      );
      assert.sameMembers([...seen], LONG_CASES);
    }),
  60_000
);
