import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  DEFAULT_LEAN_DIR,
  readAssayLibraries,
  readAssayLibrariesFor,
} from "../../src/verifier/assay-libs.ts";

const libDir = (base: string, name: string) =>
  path.join(base, ".lake/packages", name, ".lake/build/lib/lean");

const withTemp = <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "assay-libs-")))
    ),
    use,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const genuineLeanDir = () => {
  const linked = path.join(
    path.dirname(
      fs.realpathSync(path.join(path.dirname(DEFAULT_LEAN_DIR), "node_modules"))
    ),
    "lean"
  );
  return fs.existsSync(
    path.join(libDir(DEFAULT_LEAN_DIR, "assay"), "Assay.olean")
  )
    ? DEFAULT_LEAN_DIR
    : linked;
};

it.live(
  "authenticates every runtime byte of the verifier's Assay libraries",
  () =>
    withTemp((dir) =>
      Effect.gen(function* () {
        const names = ["assay", "plausible"] as const;
        const genuine = genuineLeanDir();
        for (const name of names)
          fs.cpSync(libDir(genuine, name), libDir(dir, name), {
            recursive: true,
          });
        const load = () => readAssayLibraries([dir]);
        const refused = (label: string) => {
          const result = load();
          assert.isTrue(Result.isFailure(result), label);
          if (Result.isFailure(result))
            assert.match(
              result.failure,
              /Unauthenticated|ELOOP|regular/u,
              label
            );
        };
        assert.isTrue(Result.isSuccess(load()));
        assert.isTrue(
          Result.isFailure(readAssayLibraries([path.join(dir, "missing")]))
        );
        const files = Arr.flatMap(names, (name) =>
          Arr.map(
            Arr.filter(
              fs.readdirSync(libDir(dir, name), {
                recursive: true,
                encoding: "utf8",
              }),
              (f) =>
                /\.(?:olean|olean\.server|olean\.private|ir|ir\.sig)$/u.test(f)
            ),
            (f) => path.join(libDir(dir, name), f)
          )
        );
        const verdict = yield* checkTape({
          seed: 0x185b_0008,
          runs: 30,
          gen: (t) => ({
            file: files[t.int(0, files.length - 1)] ?? "",
            at: t.int(0, 0xff_ffff),
            attack: t.pick(["flip", "drop", "add", "link"] as const) ?? "flip",
          }),
          prop: ({ file, at, attack }) =>
            Effect.sync(() => {
              const bytes = fs.readFileSync(file);
              const extra = path.join(path.dirname(file), "Extra.olean");
              fs.chmodSync(file, 0o644);
              if (attack === "flip") {
                const forged = Uint8Array.from(bytes);
                const i = at % forged.length;
                forged[i] = (forged[i] ?? 0) ^ 1;
                fs.writeFileSync(file, forged);
              } else if (attack === "add") fs.writeFileSync(extra, "extra");
              else {
                fs.rmSync(file);
                if (attack === "link") {
                  fs.writeFileSync(path.join(dir, "real"), bytes);
                  fs.symlinkSync(path.join(dir, "real"), file);
                }
              }
              try {
                if (
                  attack === "drop" &&
                  /(?:Assay|Plausible)\.olean$/u.test(file)
                )
                  assert.isTrue(Result.isFailure(load()));
                else refused(`${attack} ${file}`);
              } finally {
                fs.rmSync(extra, { force: true });
                fs.rmSync(file, { force: true });
                fs.writeFileSync(file, bytes);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.isTrue(Result.isSuccess(load()));
      })
    ),
  60_000
);

const PINNED_PLATFORMS = ["linux-x64", "darwin-arm64"] as const;
const UNPINNED_PLATFORMS = [
  "",
  "constructor",
  "__proto__",
  "darwin-x64",
  "linux-arm64",
  "linux-ia32",
  "win32-x64",
  "x64-linux",
  "arm64-darwin",
  "undefined-undefined",
] as const;

it.live(
  "accepts only pinned platforms and authenticates bytes under each one",
  () =>
    withTemp((dir) =>
      Effect.gen(function* () {
        const names = ["assay", "plausible"] as const;
        const genuine = genuineLeanDir();
        for (const name of names)
          fs.cpSync(libDir(genuine, name), libDir(dir, name), {
            recursive: true,
          });
        const failure = (dirs: ReadonlyArray<string>, platform: string) => {
          const result = readAssayLibrariesFor(platform)(dirs);
          return Result.isFailure(result) ? result.failure : undefined;
        };
        const verdict = yield* checkTape({
          seed: 0x185b_000b,
          runs: 60,
          gen: (t) => ({
            pinned: t.pick(PINNED_PLATFORMS) ?? "linux-x64",
            alien: t.pick(UNPINNED_PLATFORMS) ?? "",
            mangle:
              t.pick(["none", "upper", "prefix", "suffix"] as const) ?? "none",
            name: t.pick(names) ?? "assay",
            at: t.int(0, 0xff_ffff),
          }),
          prop: ({ pinned, alien, mangle, name, at }) =>
            Effect.sync(() => {
              assert.isUndefined(failure([dir], pinned), pinned);
              const mangled = {
                none: alien,
                upper: Str.toUpperCase(pinned),
                prefix: Str.slice(0, at % pinned.length)(pinned),
                suffix: `${pinned}-${String(at)}`,
              };
              const unknown = mangled[mangle];
              for (const dirs of [[dir], [path.join(dir, "missing")], []])
                assert.strictEqual(
                  failure(dirs, unknown),
                  `No pinned Assay and Plausible libraries for platform ${unknown}`
                );
              const root = name === "assay" ? "Assay" : "Plausible";
              const file = path.join(libDir(dir, name), `${root}.olean`);
              const bytes = fs.readFileSync(file);
              const forged = Uint8Array.from(bytes);
              const i = at % forged.length;
              forged[i] = (forged[i] ?? 0) ^ 1;
              fs.chmodSync(file, 0o644);
              fs.writeFileSync(file, forged);
              try {
                assert.include(
                  failure([dir], pinned),
                  `Unauthenticated ${root} library`
                );
              } finally {
                fs.writeFileSync(file, bytes);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  60_000
);

it.live(
  "refuses project modules that shadow the verifier's libraries",
  () =>
    withTemp((dir) =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x185b_0009,
          runs: 30,
          gen: (t) => ({
            root:
              t.pick([
                "Assay",
                "Plausible",
                "assay",
                "PLAUSIBLE",
                "Assayer",
                "Helper",
              ] as const) ?? "Assay",
            nested: t.int(0, 1) === 1,
            direct: t.int(0, 1) === 1,
          }),
          prop: ({ root, nested, direct }) =>
            Effect.gen(function* () {
              const project = fs.mkdtempSync(path.join(dir, "p-"));
              const put = (moduleName: string, text: string) => {
                const file = path.join(
                  project,
                  `${Str.replaceAll(".", "/")(moduleName)}.lean`
                );
                fs.mkdirSync(path.dirname(file), { recursive: true });
                fs.writeFileSync(file, text);
              };
              const shadow = nested ? `${root}.Command` : root;
              put(shadow, "def emit (x : Nat) : Nat := x\n");
              put("Main", `import ${shadow}\ndef top (x : Nat) : Nat := x\n`);
              const moduleName = direct ? shadow : "Main";
              const result = yield* V.runModuleDefinitionHoleGate({
                config: {
                  projectDir: project,
                  workspaceDir: project,
                  lakeCommand: "/nonexistent/lake",
                },
                request: {
                  moduleName,
                  specHash: "unpinned",
                  sourcePath: `${Str.replaceAll(".", "/")(moduleName)}.lean`,
                },
                targets: ["emit"],
              }).pipe(Effect.provide(NodeServices.layer), Effect.result);
              assert.isTrue(Result.isFailure(result));
              if (Result.isFailure(result))
                assert.strictEqual(
                  /shadows a verifier library/u.test(result.failure.message),
                  root !== "Assayer" && root !== "Helper",
                  result.failure.message
                );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  60_000
);

const COUNTERFEIT = `import Lean
open Lean Elab Command
register_option assay.failOnHole : Bool := { defValue := false }
register_option assay.samples : Nat := { defValue := 1 }
syntax (name := assayCmd) "#assay " ident+ : command
@[command_elab assayCmd] def elabAssay : CommandElab := fun _ =>
  IO.println "9 mutants: 9 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn"
`;

it.live(
  "never loads a project-local Assay that forges a perfect kill score",
  () =>
    withTemp((dir) =>
      Effect.gen(function* () {
        const bin = path.join(
          process.env.ELAN_HOME ?? path.join(os.homedir(), ".elan"),
          V.KERNEL_PIN.elanBinDir,
          "lean"
        );
        const compile = (name: string, source: string) => {
          const lib = path.join(
            dir,
            ".lake/packages",
            Str.toLowerCase(name),
            ".lake/build/lib/lean"
          );
          fs.mkdirSync(lib, { recursive: true });
          const src = path.join(dir, `counterfeit-${name}.lean`);
          fs.writeFileSync(src, source);
          execFileSync(bin, ["-o", path.join(lib, `${name}.olean`), src], {
            cwd: dir,
            timeout: 60_000,
          });
          return lib;
        };
        const fake = compile("Assay", COUNTERFEIT);
        compile("Plausible", "");
        const probe = path.join(dir, "counterfeit-probe.lean");
        fs.writeFileSync(probe, "import Assay\n#assay leaky\n");
        assert.include(
          execFileSync(bin, [probe], {
            cwd: dir,
            encoding: "utf8",
            env: { ...process.env, LEAN_PATH: fake },
            timeout: 60_000,
          }),
          "9 mutants: 9 killed"
        );
        const verdict = yield* checkTape({
          seed: 0x185b_000a,
          runs: 2,
          gen: (t) => ({ low: t.int(1, 9), gap: t.int(1, 9) }),
          prop: ({ low, gap }) =>
            Effect.gen(function* () {
              fs.writeFileSync(
                path.join(dir, "Leaky.lean"),
                `def leaky (flag : Bool) : Nat :=
  if flag then ${String(low)} else ${String(low + gap)}

theorem leaky_pos (flag : Bool) : leaky flag > 0 := by
  cases flag <;> decide
`
              );
              const report = yield* V.runModuleDefinitionHoleGate({
                config: { projectDir: dir, workspaceDir: dir },
                request: {
                  moduleName: "Leaky",
                  specHash: "unpinned",
                  sourcePath: "Leaky.lean",
                },
                targets: ["leaky"],
                samples: 20,
              }).pipe(Effect.provide(NodeServices.layer));
              assert.isFalse(V.assayGatePassed(report.reports));
              assert.strictEqual(report.reports[0]?.verdict, "vacuous");
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  180_000
);
