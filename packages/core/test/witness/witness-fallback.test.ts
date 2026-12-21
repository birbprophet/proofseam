import { spawnSync } from "node:child_process";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import * as E from "effect/Effect";
import * as Str from "effect/String";

import { H, sum, toolchainBin } from "./helpers.ts";

const CLASH = "def Std.Sat.Literal : Nat := 0\n";
const spec = (body: string, claim: string) =>
  `${CLASH}def g (x : Nat) : Nat := ${body}\ntheorem g_pos (x : Nat) : ${claim} := by unfold g; omega\n`;

describe("witness driver BVDecide fallback live execution", () => {
  it.live("verifies BVDecide clash and runs compiled driver fallback", () =>
    H.withTempDir("proofseam-bvdecide-clash-", (dir) =>
      E.gen(function* () {
        const lean = toolchainBin("lean");
        H.writeTree(dir, [
          ["_PSMod.lean", CLASH],
          ["Probe.lean", "import _PSMod\nimport Std.Tactic.BVDecide\n"],
        ]);
        const prefix = Str.trim(
          spawnSync(lean, ["--print-prefix"], { encoding: "utf8" }).stdout
        );
        const env = {
          ...process.env,
          LEAN_PATH: `${dir}:${join(prefix, "lib", "lean")}`,
        };
        const run = (args: ReadonlyArray<string>) =>
          spawnSync(lean, [...args], {
            cwd: dir,
            encoding: "utf8",
            env,
            timeout: 60_000,
          });
        expect(
          run(["-R", dir, "-o", "_PSMod.olean", "_PSMod.lean"]).status
        ).toBe(0);
        const probe = run(["Probe.lean"]);
        expect(probe.status).toBe(1);
        expect(`${probe.stdout}${probe.stderr}`).toContain(
          "environment already contains 'Std.Sat.Literal' from _PSMod"
        );
        const base = spec("x + 1", "g x > x");
        const [ref, wk] = yield* E.all(
          [
            H.diff(base, spec("1 + x", "g x > x")),
            H.diff(base, spec("1 + x", "g x ≥ x")),
          ],
          { concurrency: 1 }
        );
        expect([sum(ref), sum(wk)]).toStrictEqual([
          "REFACTOR_ONLY/false",
          "SILENT_WEAKENING/true",
        ]);
        const w = H.finding(wk, "g_pos");
        expect([w?.kind, w?.direction]).toStrictEqual([
          "SILENT_WEAKENING",
          "weaker",
        ]);
      })
    )
  );
});
