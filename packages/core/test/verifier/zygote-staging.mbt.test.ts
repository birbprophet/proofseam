import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Predicate from "effect/Predicate";
import * as CPS from "effect/process/ChildProcessSpawner";

import { makeZygotePool } from "../../src/verifier/zygote-pool.ts";
import {
  FAULT_KEYS,
  FAULTS,
  hostOps,
  ORIGINAL,
  SWAP_KEYS,
  SWAPS,
  TAMPERED,
  withRoot,
} from "../staged-harness.ts";

const { assertDetached, write } = hostOps;

const BWRAP = "/usr/bin/bwrap";
const fakeLean = (tag: string) => `#!/usr/bin/sh
if [ "$1" = again ]; then
  read -r data < /lean/lib/data
  read -r near < /lean/bin/near
  if echo x 2>/dev/null > /lean/bin/new; then lock=open; else lock=sealed; fi
  echo "${tag} $data $near $lock"
  exit 0
fi
echo '["ready","ok","${V.KERNEL_PIN.version}"]'
while read -r line; do
  nonce="\${line#*:\\"}"
  nonce="\${nonce%%\\"*}"
  case "$line" in *poison*) exit 1 ;; esac
  echo "[\\"$nonce\\",\\"ok\\",\\"$("$0" again)\\"]"
done
`;
const REPLY = `${ORIGINAL} lib near sealed`;

const install = (home: string) => {
  const lean = path.join(home, V.KERNEL_PIN.elanBinDir, "lean");
  write(lean, fakeLean(ORIGINAL));
  write(path.join(path.dirname(lean), "near"), "near\n", 0o644);
  write(path.join(lean, "../../lib/data"), "lib\n", 0o644);
  return lean;
};

const withElanHome = <A, E, R>(home: string, use: Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const previous = process.env["ELAN_HOME"];
      process.env["ELAN_HOME"] = home;
      return previous;
    }),
    () => use,
    (previous) =>
      Effect.sync(() => {
        if (previous === undefined) delete process.env["ELAN_HOME"];
        else process.env["ELAN_HOME"] = previous;
      })
  );

const spying = <A, E, R>(
  onBoot: (args: ReadonlyArray<string>) => void,
  use: Effect.Effect<A, E, R>
) =>
  Effect.gen(function* () {
    const real = yield* CPS.ChildProcessSpawner;
    const spy = CPS.make((command) =>
      Effect.suspend(() => {
        if (command._tag === "StandardCommand") {
          const words = [command.command, ...command.args];
          if (Arr.contains(words, BWRAP) && Arr.contains(words, "--info-fd"))
            onBoot(Arr.filter(command.args, Predicate.isString));
        }
        return real.spawn(command);
      })
    );
    return yield* use.pipe(Effect.provideService(CPS.ChildProcessSpawner, spy));
  });

it.live(
  "respawns a worker only from the identity captured when the pool was created",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { fault: FAULT_KEYS },
        prop: ({ fault }) =>
          withRoot((home) =>
            withElanHome(
              home,
              Effect.scoped(
                Effect.gen(function* () {
                  const lean = install(home);
                  let boots = 0;
                  yield* spying(
                    (args) => {
                      boots += 1;
                      assertDetached(args, { target: "/lean/bin/lean", fd: 5 });
                    },
                    Effect.gen(function* () {
                      const pool = yield* makeZygotePool();
                      const first = yield* pool.run({ code: "first" });
                      assert.deepStrictEqual(first, {
                        status: "ok",
                        output: REPLY,
                        generation: 1,
                      });
                      const dead = yield* pool.run({ code: "poison" });
                      assert.strictEqual(dead.status, "crashed");
                      const { apply, code } = FAULTS[fault];
                      apply(lean);
                      const next = yield* pool.run({ code: "next" });
                      const admitted = code === undefined;
                      assert.strictEqual(boots, admitted ? 2 : 1, fault);
                      assert.strictEqual(
                        next.status,
                        admitted ? "ok" : "crashed",
                        fault
                      );
                      assert.strictEqual(next.output, admitted ? REPLY : "");
                    })
                  );
                })
              )
            )
          ),
      });
      assert.strictEqual(verdict.runs, FAULT_KEYS.length);
    }).pipe(Effect.provide(NodeServices.layer)),
  120_000
);

it.live(
  "keeps verified bytes mounted when the host toolchain is swapped around a boot",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { swap: SWAP_KEYS, when: ["spawn", "serving"] as const },
        prop: ({ swap, when }) =>
          withRoot((home) =>
            withElanHome(
              home,
              Effect.scoped(
                Effect.gen(function* () {
                  const lean = install(home);
                  const tamper = () => {
                    SWAPS[swap](lean, fakeLean(TAMPERED));
                    if (swap === "parent")
                      write(path.join(path.dirname(lean), "near"), "far\n");
                  };
                  yield* spying(
                    () => {
                      if (when === "spawn" && swap !== "parent") tamper();
                    },
                    Effect.gen(function* () {
                      const pool = yield* makeZygotePool();
                      if (when === "serving" || swap === "parent") tamper();
                      const job = yield* pool.run({ code: "job" });
                      assert.strictEqual(job.status, "ok");
                      assert.strictEqual(job.output, REPLY, `${swap} ${when}`);
                    })
                  );
                  assert.include(fs.readFileSync(lean, "utf8"), TAMPERED);
                })
              )
            )
          ),
      });
      assert.strictEqual(verdict.runs, SWAP_KEYS.length * 2);
    }).pipe(Effect.provide(NodeServices.layer)),
  120_000
);

const LAYOUTS = {
  "linked-home": true,
  "linked-inside": true,
  "linked-outside": false,
  missing: false,
  "non-executable": false,
} as const;
const LAYOUT_KEYS = [
  "linked-home",
  "linked-inside",
  "linked-outside",
  "missing",
  "non-executable",
] as const;

it.live(
  "refuses to create a pool whose lean does not resolve inside its toolchain",
  () =>
    Effect.gen(function* () {
      const all = yield* exhaustive({
        axes: { layout: LAYOUT_KEYS },
        prop: ({ layout }) => poolFor(layout),
      });
      assert.strictEqual(all.runs, LAYOUT_KEYS.length);
    }).pipe(Effect.provide(NodeServices.layer)),
  120_000
);

const poolFor = (layout: (typeof LAYOUT_KEYS)[number]) =>
  withRoot((root) => {
    const home = path.join(root, "elan");
    const lean = install(home);
    const moved = path.join(
      layout === "linked-inside" ? path.dirname(path.dirname(lean)) : root,
      "moved",
      "lean"
    );
    if (layout === "linked-home") {
      fs.renameSync(home, `${home}.real`);
      fs.symlinkSync(`${home}.real`, home);
    } else if (layout === "linked-inside" || layout === "linked-outside") {
      fs.mkdirSync(path.dirname(moved));
      fs.renameSync(lean, moved);
      fs.symlinkSync(moved, lean);
    } else if (layout === "missing") fs.rmSync(lean);
    else fs.chmodSync(lean, 0o644);
    let boots = 0;
    return withElanHome(
      home,
      spying(
        () => {
          boots += 1;
        },
        Effect.scoped(
          Effect.gen(function* () {
            const pool = yield* makeZygotePool();
            return yield* pool.run({ code: "job" });
          })
        )
      )
    ).pipe(
      Effect.match({
        onFailure: (fault) => {
          assert.strictEqual(fault, "crashed", layout);
          assert.isFalse(LAYOUTS[layout], layout);
          assert.strictEqual(boots, 0, layout);
        },
        onSuccess: (job) => {
          assert.isTrue(LAYOUTS[layout], layout);
          assert.strictEqual(job.output, REPLY, layout);
          assert.strictEqual(boots, 1, layout);
        },
      })
    );
  });
