import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Effect from "effect/Effect";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { execRaw, resolveSb } from "../sandbox.ts";

const EMULATOR = `#!/bin/sh
staged=""
target=""
while [ "$1" != "--" ]; do
  if [ "$1" = "--ro-bind-data" ]; then
    staged="$0.staged.$$"
    target="$3"
    cat <&"$2" > "$staged" || exit 97
    chmod 555 "$staged"
  fi
  shift
done
shift
if [ -n "$staged" ] && [ "$1" = "$target" ]; then
  shift
  exec "$staged" "$@"
fi
exec "$@"
`;
export const UNSUPPORTED = `#!/bin/sh
for arg in "$@"; do
  if [ "$arg" = "--ro-bind-data" ]; then exit 1; fi
done
exit 0
`;
export const FAKE_LEAN = `#!/bin/sh
while [ "$1" != "-c" ]; do shift; done
: > "$2"
`;
export const FAKE_LEANC = `#!/bin/sh
printf '#!/bin/sh\\necho DRIVER\\n' > "$4"
chmod 755 "$4"
`;
export const BWRAP = "/usr/bin/bwrap";

export const body = (tag: string) => `#!/bin/sh\necho ${tag}\n`;
export const ORIGINAL = body("ORIGINAL");
export const TAMPERED = body("TAMPERED");

const write = (file: string, text: string, mode = 0o755) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
  fs.chmodSync(file, mode);
};
const renameOver = (file: string, text: string) => {
  write(`${file}.next`, text);
  fs.renameSync(`${file}.next`, file);
};
const linkOver = (file: string, text: string) => {
  write(`${file}.target`, text);
  fs.rmSync(file);
  fs.symlinkSync(`${file}.target`, file);
};

export const withRoot = <A, E, R>(
  f: (root: string) => Effect.Effect<A, E, R>
) =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "exec-toctou-"))
          )
        ),
        (dir) =>
          Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
      ),
      f
    )
  );

export const layout = (root: string) => {
  const emulator = path.join(root, "sandbox", "emulator");
  const tool = path.join(root, "tools", "tool");
  const stageDir = path.join(root, "stage");
  write(emulator, EMULATOR);
  write(tool, ORIGINAL);
  fs.mkdirSync(stageDir);
  return { emulator, tool, stageDir };
};

export const invoke = (i: {
  readonly root: string;
  readonly sandboxBin: string;
  readonly command: string;
  readonly platform?: "linux" | "darwin";
}) =>
  V.buildSandboxInvocation({
    platform: i.platform ?? "linux",
    sandboxBin: i.sandboxBin,
    stageDir: path.join(i.root, "stage"),
    tmpDir: path.join(i.root, "stage"),
    elanHome: path.join(i.root, "absent-elan"),
    command: i.command,
    args: [],
  });

const launch = (
  inv: ReturnType<typeof V.buildSandboxInvocation>,
  beforeSpawn: () => void = () => {}
) =>
  Effect.gen(function* () {
    const real = yield* CPS.ChildProcessSpawner;
    let spawns = 0;
    const s = CPS.make((command) =>
      Effect.suspend(() => {
        spawns += 1;
        beforeSpawn();
        return real.spawn(command);
      })
    );
    const result = yield* Effect.result(
      execRaw({ s, c0: inv.command, a0: inv.args, o: { env: inv.env } })
    );
    return { result, spawns };
  });
type Launched = Effect.Success<ReturnType<typeof launch>>;

const assertRan = (
  { result, spawns }: Launched,
  tag: string,
  label: string
) => {
  assert.isTrue(Result.isSuccess(result), `${label} ${JSON.stringify(result)}`);
  if (Result.isFailure(result)) return;
  assert.strictEqual(Str.trim(result.success.out), tag, label);
  assert.deepStrictEqual(
    result.success.status,
    { _tag: "Exited", code: CPS.ExitCode(0) },
    label
  );
  assert.strictEqual(spawns, 1, label);
};
const assertRefused = (
  { result, spawns }: Launched,
  message: RegExp,
  label: string
) => {
  assert.isTrue(Result.isFailure(result), label);
  if (Result.isSuccess(result)) return;
  assert.isTrue(Schema.is(V.VerifierError)(result.failure), label);
  assert.match(result.failure.message, message, label);
  assert.strictEqual(spawns, 0, label);
};

export const executableToctouOps = {
  assertRan,
  assertRefused,
  launch,
  renameOver,
  write,
};

export const probeBwrap = Effect.gen(function* () {
  if (process.platform !== "linux")
    return {
      usable: false,
      reason: `platform is ${process.platform}, live bwrap requires linux`,
    };
  const res = yield* Effect.result(
    resolveSb({
      s: yield* CPS.ChildProcessSpawner,
      c: { projectDir: "/", workspaceDir: "/", sandboxCommand: BWRAP },
    })
  );
  if (Result.isSuccess(res) && res.success[0])
    return { usable: true, reason: "" };
  return {
    usable: false,
    reason: Result.isFailure(res)
      ? res.failure.message
      : "sandbox preflight returned disabled",
  };
});
export const engines = Effect.map(probeBwrap, (probe) =>
  probe.usable ? (["emulator", "bwrap"] as const) : (["emulator"] as const)
);

export const FAULTS = {
  intact: { apply: () => {}, refusal: undefined },
  "identical-replacement": {
    apply: (f: string) => renameOver(f, ORIGINAL),
    refusal: undefined,
  },
  "rename-swap": {
    apply: (f: string) => renameOver(f, TAMPERED),
    refusal: /changed after verification/,
  },
  "in-place-same-size": {
    apply: (f: string) => fs.writeFileSync(f, TAMPERED),
    refusal: /changed after verification/,
  },
  truncated: {
    apply: (f: string) => fs.truncateSync(f, 10),
    refusal: /changed after verification/,
  },
  appended: {
    apply: (f: string) => fs.appendFileSync(f, "echo EXTRA\n"),
    refusal: /changed after verification/,
  },
  "symlink-to-identical": {
    apply: (f: string) => linkOver(f, ORIGINAL),
    refusal: /ELOOP|symbolic link/i,
  },
  directory: {
    apply: (f: string) => {
      fs.rmSync(f);
      fs.mkdirSync(f);
    },
    refusal: /not an executable file/,
  },
  "non-executable": {
    apply: (f: string) => fs.chmodSync(f, 0o644),
    refusal: /not an executable file/,
  },
  unreadable: {
    apply: (f: string) => fs.chmodSync(f, 0o000),
    refusal: /EACCES|permission denied|not an executable file/i,
  },
  missing: { apply: (f: string) => fs.rmSync(f), refusal: /ENOENT|no such/i },
  "inside-shared-stage": {
    apply: () => {},
    refusal: /no verified private identity/,
  },
  unverified: { apply: () => {}, refusal: /no verified private identity/ },
} as const;
type Fault = keyof typeof FAULTS;
export const FAULT_KEYS: ReadonlyArray<Fault> = [
  "intact",
  "identical-replacement",
  "rename-swap",
  "in-place-same-size",
  "truncated",
  "appended",
  "symlink-to-identical",
  "directory",
  "non-executable",
  "unreadable",
  "missing",
  "inside-shared-stage",
  "unverified",
];

export const LATE_SWAPS = {
  rename: renameOver,
  "in-place": (file: string, text: string) => fs.writeFileSync(file, text),
  symlink: linkOver,
} as const;

export const REENTRANT = `#!/bin/sh
if [ "$1" = again ]; then echo ORIGINAL; exit 0; fi
: > "$1/started"
while [ ! -e "$1/swapped" ]; do sleep 0.02; done
exec "$0" again
`;

export const VERSIONS = ["A", "B", "C"] as const;
export type Version = (typeof VERSIONS)[number];
export type Op =
  | { readonly _tag: "write"; readonly version: Version }
  | { readonly _tag: "resolve" }
  | { readonly _tag: "build" }
  | { readonly _tag: "run"; readonly late: Version };
