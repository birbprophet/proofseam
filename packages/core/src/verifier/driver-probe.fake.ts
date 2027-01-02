import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { promisify } from "node:util";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { withTempProject, writeLeanFile } from "./assay-harness.fake.ts";
import { LEAN, driverSection } from "./driver-batch.fake.ts";
import { buildFixture, reusingCompile } from "./lean-services.fake.ts";
import { isExec } from "./types.ts";

const exec = promisify(execFile);

type Check = "premises" | "universality" | "vacuity";

const definitions = (check: Check) => {
  switch (check) {
    case "universality":
      return [
        driverSection(["def parentIsInstance", "def survivingPremises"]),
        driverSection(["def usesAnyFVar", "def constKind"]),
      ];
    case "premises":
      return [
        driverSection([
          "def allowedVacuityAxioms",
          "partial def isStructOrEmpty",
        ]),
        driverSection(["def literalFalse", "def soleConstructor?"]),
        driverSection(["partial def conclusionTypes", "def isVacuous"]),
        driverSection(["partial def normExpr", "def usesAnyFVar"]),
      ];
    case "vacuity":
      return [
        driverSection(["def allowedVacuityAxioms", "partial def countAndsM"]),
      ];
  }
};

const inspect = {
  universality: `let u ← hasGenuineUniversal univEnv ownSet derivedSet opaqueVal opaqueAll ci.type
            IO.println s!"n:UNIV:{c}:{if u then "universal" else "groundRfl"}"`,
  premises: `let rows ← survivingPremises vacEnv ownSet ci.type
            IO.println s!"n:PREM:{c}:{rows.compress}"`,
  vacuity: `let (count, status, part) ← checkVacuity vacEnv ownSet c ci
            IO.println s!"n:VAC:{c}:{count}:{status}"
            if status == "vacuous" then IO.println s!"n:PART:{c}:{part}"`,
};

const probeSource = (check: Check) =>
  Arr.join(
    [
      driverSection(["import Lean.Elab.Frontend", "open Lean"]),
      "open Lean Elab",
      driverSection(["def die ", "def stdOk"]),
      driverSection(["def isIndAux", "def isVacuityExempt"]),
      driverSection(["def unresolved", "def allowedVacuityAxioms"]),
      ...definitions(check),
      driverSection(["def moduleConsts", "def dependencyUsers"]),
      `def main : IO Unit := do
    initSearchPath (← findSysroot)
    unsafe enableInitializersExecution
    let vacEnv ← importModules #[{ module := \`Sample, importAll := true }] {} (loadExts := true)
    let modConsts ← moduleConsts vacEnv ["Sample"]
    let ownSet : Std.HashSet Name := modConsts.foldl (fun s (_, cs) => cs.foldl (·.insert ·) s) {}`,
      check === "universality"
        ? driverSection([
            "    let derivedSet : Std.HashSet Name",
            "    let refs (e : Expr)",
          ])
        : "    let univEnv := vacEnv",
      `    runMeta univEnv do
      for (_, cs) in modConsts do
        for c in cs do
          unless isPublicDecl vacEnv c do continue
          let some ci@(.thmInfo _) := vacEnv.find? c | continue
          Meta.withNewMCtxDepth <| withCurrHeartbeats do
            ${inspect[check]}`,
    ],
    "\n"
  );

const compileProbeBin = ({
  probeDir,
  probeSrc,
  probeC,
  probeBin,
}: {
  readonly probeDir: string;
  readonly probeSrc: string;
  readonly probeC: string;
  readonly probeBin: string;
}) => {
  const sysroot = path.dirname(path.dirname(LEAN));
  const leanc = path.join(path.dirname(LEAN), "leanc");
  const compileEnv = {
    PATH: `${path.dirname(LEAN)}:/usr/bin:/bin`,
    LEAN_PATH: probeDir,
    LEAN_SYSROOT: sysroot,
  };
  const step = (command: string, stepArgs: ReadonlyArray<string>) =>
    reusingCompile({
      command,
      args: stepArgs,
      cwd: probeDir,
      env: compileEnv,
      extendEnv: false,
      run: Effect.tryPromise(() =>
        exec(command, [...stepArgs], {
          cwd: probeDir,
          env: compileEnv,
          maxBuffer: 1 << 26,
        })
      ),
    });
  return Effect.andThen(
    step(LEAN, ["-j1", "-Dlinter.all=false", "-c", probeC, probeSrc]),
    step(leanc, [
      "-O0",
      probeC,
      "-o",
      probeBin,
      "-lleanshared",
      `-Wl,-rpath,${path.join(sysroot, "lib/lean")}`,
    ])
  );
};

export const runDriverProbe = ({
  source,
  sample,
  main,
  args = [],
}: {
  readonly source: string;
  readonly sample?: string;
  readonly main?: string;
  readonly args?: ReadonlyArray<string>;
}) =>
  withTempProject("driver-probe-")((root) =>
    Effect.gen(function* () {
      const sampleDir = path.join(root, "sample");
      const probeDir = path.join(root, "probe");
      fs.mkdirSync(sampleDir);
      fs.mkdirSync(probeDir);
      const steps: ReadonlyArray<ReadonlyArray<string>> =
        main === undefined
          ? [["-o", "Sample.olean", "Sample.lean"]]
          : [
              ["-o", "Sample.olean", "Sample.lean"],
              ["-o", "Main.olean", "Main.lean"],
            ];
      const buildSample =
        sample === undefined
          ? Effect.void
          : Effect.suspend(() => {
              writeLeanFile(sampleDir)("Sample.lean", sample);
              if (main !== undefined)
                writeLeanFile(sampleDir)("Main.lean", main);
              return buildFixture({ lean: LEAN, cwd: sampleDir, steps });
            });
      const probeSrc = path.join(probeDir, "Probe.lean");
      const probeC = path.join(probeDir, "probe.c");
      const probeBin = path.join(probeDir, "probe");
      const sysroot = path.dirname(path.dirname(LEAN));
      const leanc = path.join(path.dirname(LEAN), "leanc");
      const canCompile =
        process.platform !== "win32" &&
        fs.existsSync(path.join(sysroot, "lib/lean")) &&
        isExec(leanc);
      writeLeanFile(probeDir)("Probe.lean", source);
      const buildProbe = canCompile
        ? compileProbeBin({ probeDir, probeSrc, probeC, probeBin })
        : Effect.void;
      yield* Effect.all([buildSample, buildProbe], { concurrency: 2 });
      const { stdout } = yield* Effect.tryPromise(() =>
        canCompile
          ? exec(probeBin, [...args], {
              cwd: sampleDir,
              env: {
                PATH: `${path.dirname(LEAN)}:/usr/bin:/bin`,
                LEAN_PATH: sampleDir,
                LEAN_SYSROOT: sysroot,
              },
              maxBuffer: 1 << 26,
            })
          : exec(
              LEAN,
              ["-j1", "-Dlinter.all=false", "--run", probeSrc, ...args],
              {
                cwd: sampleDir,
                env: { PATH: path.dirname(LEAN), LEAN_PATH: "." },
                maxBuffer: 1 << 26,
              }
            )
      );
      return stdout;
    })
  );

export const probeTheorems = (check: Check) => (sample: string) =>
  runDriverProbe({ source: probeSource(check), sample });
