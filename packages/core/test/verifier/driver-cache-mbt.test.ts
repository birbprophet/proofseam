import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Layer from "effect/Layer";
import * as Rec from "effect/Record";
import * as Schedule from "effect/Schedule";
import * as Str from "effect/String";

const LEAN = `#!/bin/sh
root="$(dirname "$(dirname "$0")")"
while [ "$1" != "-R" ] && [ "$1" != "--run" ]; do shift; done
if [ "$1" = "--run" ]; then echo "use $2" >> "$root/log"; exit 1; fi
echo "build $2" >> "$root/log"
case "$(cat "$root/compile")" in
  fail) exit 1 ;;
  hang) exec sleep 60 ;;
esac
touch "$4"
`;
const LEANC = `#!/bin/sh
printf '#!/bin/sh\\necho "use $0" >> "%s/log"\\nexit 1\\n' "$(dirname "$(dirname "$0")")" > "$4"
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
const COMPILES = ["ok", "ok", "fail", "hang"] as const;
interface Step {
  readonly mode: (typeof MODE_KEYS)[number];
  readonly compile: (typeof COMPILES)[number];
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

const replay = Effect.fnUntraced(function* (
  root: string,
  driverCache: V.LeanDriverCache,
  steps: ReadonlyArray<Step>,
  seen: Set<string>
) {
  install(root);
  const logged = (tag: string) =>
    Arr.map(
      Arr.filter(
        Str.split("\n")(fs.readFileSync(path.join(root, "log"), "utf8")),
        Str.startsWith(tag)
      ),
      Str.slice(tag.length)
    );
  const builds = () => logged("build ");
  const uses = () => logged("use ");
  const held = new Map<string, string>();
  for (const { mode, compile } of steps) {
    const { sandboxMode, command, shared } = MODES[mode];
    fs.writeFileSync(path.join(root, "compile"), compile);
    const [built, used] = [builds(), uses()];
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
    if (reused === undefined && compile === "hang") {
      const fiber = yield* Effect.forkChild(verify);
      yield* Effect.sync(
        () => builds().length > built.length || uses().length > used.length
      ).pipe(
        Effect.repeat({
          until: (started) => started,
          schedule: Schedule.spaced(5),
        })
      );
      yield* Fiber.interrupt(fiber);
    } else yield* verify;
    const fresh = Arr.drop(builds(), built.length);
    const drivers = Arr.drop(uses(), used.length);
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
      Arr.filter(builds(), (dir) => fs.existsSync(dir)),
      Arr.map([...held.values()], path.dirname),
      `${mode} ${compile}`
    );
  }
});

it.live(
  "shares a driver only inside one effective sandbox and leaves no failed build behind",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0xd21_7e2,
        runs: 9,
        gen: (t): ReadonlyArray<Step> =>
          Arr.makeBy(5, () => ({
            mode: t.pick(MODE_KEYS) ?? "strictA",
            compile: t.pick(COMPILES) ?? "ok",
          })),
        prop: (steps) =>
          Effect.scoped(
            Effect.gen(function* () {
              const root = yield* Effect.acquireRelease(
                Effect.sync(() =>
                  fs.realpathSync(
                    fs.mkdtempSync(path.join(os.tmpdir(), "driver-cache-"))
                  )
                ),
                (dir) =>
                  Effect.sync(() =>
                    fs.rmSync(dir, { recursive: true, force: true })
                  )
              );
              const cache = yield* Effect.acquireRelease(
                Effect.sync(() => V.makeLeanDriverCache()),
                (c) => Effect.sync(() => c.dispose())
              );
              yield* replay(root, cache, steps, seen);
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], CASES);
    }),
  30_000
);
