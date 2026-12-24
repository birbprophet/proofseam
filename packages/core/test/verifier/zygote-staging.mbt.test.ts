import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Predicate from "effect/Predicate";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Stream from "effect/Stream";

import { makeZygotePool } from "../../src/verifier/zygote-pool.ts";
import {
  FAULT_KEYS,
  FAULTS,
  hostOps,
  type Leg,
  LEGS,
  ORIGINAL,
  SWAP_KEYS,
  SWAPS,
  TAMPERED,
  withRoot,
} from "../staged-harness.ts";

const { write, assertDetached, withLeg } = hostOps;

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

interface Boot {
  readonly args: ReadonlyArray<string>;
  readonly sent: Effect.Effect<string, unknown>;
}
const absent = ChildProcess.make("/absent/bwrap", []);
const spying = <A, E, R>(
  i: {
    readonly leg: Leg;
    readonly lean: string;
    readonly onBoot: (boot: Boot) => void;
  },
  use: Effect.Effect<A, E, R>
) =>
  Effect.gen(function* () {
    const real = yield* CPS.ChildProcessSpawner;
    const spy = CPS.make((command) =>
      Effect.suspend(() => {
        if (command._tag !== "StandardCommand") return real.spawn(command);
        const args = Arr.filter(command.args, Predicate.isString);
        assert.notInclude([command.command, ...args], i.lean);
        if (command.command !== BWRAP && !Arr.contains(args, BWRAP))
          return real.spawn(command);
        const input = command.options.additionalFds?.["fd5"];
        const sent =
          typeof input === "object" && input.type === "input"
            ? input.stream
            : undefined;
        assert.isDefined(sent);
        i.onBoot({ args, sent: Stream.mkString(Stream.decodeText(sent)) });
        return real.spawn(i.leg === "staged" ? command : absent);
      })
    );
    return yield* use.pipe(Effect.provideService(CPS.ChildProcessSpawner, spy));
  });

const refusesUnsandboxed = <A, R>(pool: Effect.Effect<A, unknown, R>) =>
  Effect.map(Effect.result(pool), (made) =>
    assert.deepStrictEqual(made, Result.fail("crashed"))
  );

it.live(
  "respawns a worker only from the identity captured when the pool was created",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { fault: FAULT_KEYS, leg: LEGS },
        prop: ({ fault, leg }) =>
          withRoot((home) =>
            withElanHome(
              home,
              withLeg(
                leg,
                Effect.scoped(
                  Effect.gen(function* () {
                    const lean = install(home);
                    let boots = 0;
                    const { apply, code } = FAULTS[fault];
                    const admitted = code === undefined;
                    yield* spying(
                      {
                        leg,
                        lean,
                        onBoot: ({ args }) => {
                          boots += 1;
                          assertDetached(args, {
                            target: "/lean/bin/lean",
                            fd: 5,
                          });
                          if (leg !== "staged" && boots === 1) apply(lean);
                        },
                      },
                      Effect.gen(function* () {
                        if (leg !== "staged") {
                          yield* refusesUnsandboxed(
                            makeZygotePool({ maxWorkers: 2 })
                          );
                          assert.strictEqual(boots, admitted ? 2 : 1, fault);
                          return;
                        }
                        const pool = yield* makeZygotePool();
                        const first = yield* pool.run({ code: "first" });
                        assert.deepStrictEqual(first, {
                          status: "ok",
                          output: REPLY,
                          generation: 1,
                        });
                        const dead = yield* pool.run({ code: "poison" });
                        assert.strictEqual(dead.status, "crashed");
                        apply(lean);
                        const next = yield* pool.run({ code: "next" });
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
            )
          ),
      });
      assert.strictEqual(verdict.runs, FAULT_KEYS.length * LEGS.length);
    }).pipe(Effect.provide(NodeServices.layer)),
  120_000
);

it.live(
  "keeps verified bytes mounted when the host toolchain is swapped around a boot",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          swap: SWAP_KEYS,
          when: ["spawn", "serving"] as const,
          leg: LEGS,
        },
        prop: ({ swap, when, leg }) =>
          withRoot((home) =>
            withElanHome(
              home,
              withLeg(
                leg,
                Effect.scoped(
                  Effect.gen(function* () {
                    const lean = install(home);
                    const tamper = () => {
                      SWAPS[swap](lean, fakeLean(TAMPERED));
                      if (swap === "parent")
                        write(path.join(path.dirname(lean), "near"), "far\n");
                    };
                    const boots: Array<Boot> = [];
                    yield* spying(
                      {
                        leg,
                        lean,
                        onBoot: (boot) => {
                          boots.push(boot);
                          if (when === "spawn" && swap !== "parent") tamper();
                        },
                      },
                      Effect.gen(function* () {
                        if (leg !== "staged") {
                          yield* refusesUnsandboxed(makeZygotePool());
                          if (when === "serving" || swap === "parent") tamper();
                          assert.lengthOf(boots, 1);
                          for (const { sent } of boots)
                            assert.strictEqual(yield* sent, fakeLean(ORIGINAL));
                          return;
                        }
                        const pool = yield* makeZygotePool();
                        if (when === "serving" || swap === "parent") tamper();
                        const job = yield* pool.run({ code: "job" });
                        assert.strictEqual(job.status, "ok");
                        assert.strictEqual(
                          job.output,
                          REPLY,
                          `${swap} ${when}`
                        );
                      })
                    );
                    assert.include(fs.readFileSync(lean, "utf8"), TAMPERED);
                  })
                )
              )
            )
          ),
      });
      assert.strictEqual(verdict.runs, SWAP_KEYS.length * 2 * LEGS.length);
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
        axes: { layout: LAYOUT_KEYS, leg: LEGS },
        prop: ({ layout, leg }) => withLeg(leg, poolFor(layout, leg)),
      });
      assert.strictEqual(all.runs, LAYOUT_KEYS.length * LEGS.length);
    }).pipe(Effect.provide(NodeServices.layer)),
  120_000
);

const poolFor = (layout: (typeof LAYOUT_KEYS)[number], leg: Leg) =>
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
        {
          leg,
          lean,
          onBoot: () => {
            boots += 1;
          },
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
          const attempted = leg !== "staged" && LAYOUTS[layout];
          assert.strictEqual(boots, attempted ? 1 : 0, layout);
          assert.isTrue(attempted || !LAYOUTS[layout], layout);
        },
        onSuccess: (job) => {
          assert.isTrue(leg === "staged" && LAYOUTS[layout], layout);
          assert.strictEqual(job.output, REPLY, layout);
          assert.strictEqual(boots, 1, layout);
        },
      })
    );
  });
