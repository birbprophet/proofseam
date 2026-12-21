import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Str from "effect/String";

import * as T from "./helpers.ts";

const CLASH = "def Std.Sat.Literal : Nat := 0\n";
const spec = (body: string, claim: string) =>
  `${CLASH}def g (x : Nat) : Nat := ${body}\ntheorem g_pos (x : Nat) : ${claim} := by unfold g; omega\n`;
const leanBin = T.toolchainBin("lean");

describe("witness driver BVDecide fallback live execution", () => {
  it("fixture base cannot be imported alongside Std.Tactic.BVDecide", () => {
    const dir = mkdtempSync(join(tmpdir(), "proofseam-bvdecide-clash-"));
    try {
      writeFileSync(join(dir, "_PSMod.lean"), CLASH);
      writeFileSync(
        join(dir, "Probe.lean"),
        "import _PSMod\nimport Std.Tactic.BVDecide\n"
      );
      const prefix = Str.trim(
        spawnSync(leanBin, ["--print-prefix"], { encoding: "utf8" }).stdout
      );
      const leanPath = `${dir}:${join(prefix, "lib", "lean")}`;
      const run = (args: ReadonlyArray<string>) =>
        spawnSync(leanBin, [...args], {
          cwd: dir,
          encoding: "utf8",
          env: { ...process.env, LEAN_PATH: leanPath },
          timeout: 60_000,
        });
      const mod = run(["-R", dir, "-o", "_PSMod.olean", "_PSMod.lean"]);
      expect(mod.status).toBe(0);
      const probe = run(["Probe.lean"]);
      expect(probe.status).toBe(1);
      expect(`${probe.stdout}${probe.stderr}`).toContain(
        "environment already contains 'Std.Sat.Literal' from _PSMod"
      );
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  it.live(
    "runs the compiled driver through the BVDecide catch path without initializer errors",
    () =>
      E.gen(function* () {
        const base = spec("x + 1", "g x > x");
        const [refactor, weakened] = yield* E.all(
          [
            W.diffLeanSpecs({
              baseSource: base,
              headSource: spec("1 + x", "g x > x"),
            }),
            W.diffLeanSpecs({
              baseSource: base,
              headSource: spec("1 + x", "g x ≥ x"),
            }),
          ] as const,
          { concurrency: 1 }
        );
        expect([refactor.verdict, refactor.blocking]).toStrictEqual([
          "REFACTOR_ONLY",
          false,
        ]);
        expect([weakened.verdict, weakened.blocking]).toStrictEqual([
          "SILENT_WEAKENING",
          true,
        ]);
        const weak = A.filter(weakened.findings, (f) => f.name === "g_pos")[0];
        expect([weak?.kind, weak?.direction]).toStrictEqual([
          "SILENT_WEAKENING",
          "weaker",
        ]);
      })
  );
});
