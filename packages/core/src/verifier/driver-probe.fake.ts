import { execFile } from "node:child_process";
import * as path from "node:path";
import { promisify } from "node:util";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { withTempProject, writeLeanFile } from "./assay-harness.fake.ts";
import { LEAN, driverSection } from "./driver-batch.fake.ts";
import { buildFixture } from "./lean-services.fake.ts";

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
  withTempProject("driver-probe-")((cwd) =>
    Effect.gen(function* () {
      if (sample !== undefined) {
        writeLeanFile(cwd)("Sample.lean", sample);
        if (main !== undefined) writeLeanFile(cwd)("Main.lean", main);
        yield* buildFixture({
          lean: LEAN,
          cwd,
          steps: [
            ["-o", "Sample.olean", "Sample.lean"],
            ...(main === undefined ? [] : [["-o", "Main.olean", "Main.lean"]]),
          ],
        });
      }
      writeLeanFile(cwd)("Probe.lean", source);
      const { stdout } = yield* Effect.tryPromise({
        try: () =>
          exec(
            LEAN,
            ["-j1", "-Dlinter.all=false", "--run", "Probe.lean", ...args],
            {
              cwd,
              env: { PATH: path.dirname(LEAN), LEAN_PATH: "." },
            }
          ),
        catch: (e) => {
          const stderr =
            typeof e === "object" && e !== null && "stderr" in e
              ? Str.trim(String(e.stderr))
              : "";
          return stderr.length > 0 ? stderr : String(e);
        },
      });
      return stdout;
    })
  );

export const probeTheorems = (check: Check) => (sample: string) =>
  runDriverProbe({ source: probeSource(check), sample });
