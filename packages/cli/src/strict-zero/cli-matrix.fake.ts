import fs from "node:fs";
import * as path from "node:path";

import { expect, it } from "@effect/vitest";
import * as A from "effect/Array";

import { DEFAULT_BASELINE_FILE } from "../strict-zero.ts";
import {
  captureMain,
  cleanConfig,
  commands,
  makeTempDir,
  parseOkJson,
  strictZeroOps,
} from "./fixtures.fake.ts";

const { writeText } = strictZeroOps;

const checkInvalidBaseline = (
  ...results: ReadonlyArray<Awaited<ReturnType<typeof captureMain>>>
) => {
  for (const res of results) {
    expect(res.code).toBe(1);
    expect(res.stderr).toContain("path escapes repo root");
    expect(res.stdout).toBe("");
  }
};

export const registerCliMatrixTests = (): void => {
  it("refuses --strict-zero on every unsupported command and accepts only analyze, check, and witness analyze", async () => {
    const unsupported: ReadonlyArray<ReadonlyArray<string>> = [
      ["help"],
      ["mcp"],
      ["env"],
      ["profile"],
      ["watch"],
      ["verify", "Foo"],
      ["gate", "boundary"],
      ["lock"],
      ["cache", "key"],
      ["coverage"],
      ["formal"],
      ["realize", "audit"],
      ["trace-audit", "--manifest", "m.json"],
      ["trace-diff", "--ref-trace", "a.json", "--port-trace", "b.json"],
      ["witness", "explain", "PROOFSEAM_NONDETERMINISM"],
      ["witness", "--base", "a.lean", "--head", "b.lean"],
    ];
    for (const cmd of unsupported) {
      const res = await captureMain([...cmd, "--strict-zero"]);
      expect(res.code, `expected refusal for ${A.join(cmd, " ")}`).toBe(1);
      expect(res.stderr).toContain("--strict-zero");
    }
    const dir = makeTempDir("ps-sz-accept-");
    try {
      writeText(dir, "proofseam.json", cleanConfig);
      writeText(
        dir,
        "src/pure.ts",
        "export const add = (a: number, b: number) => a + b;\n"
      );
      for (const cmd of [
        ["analyze", "--cwd", dir],
        ["check", "--cwd", dir],
        ["witness", "analyze", "--cwd", dir],
      ]) {
        const text = await captureMain([...cmd, "--strict-zero"]);
        const json = await captureMain([...cmd, "--strict-zero", "--json"]);
        expect(text.code, `expected pass for ${A.join(cmd, " ")}`).toBe(0);
        expect(json.code, `expected pass for ${A.join(cmd, " ")} --json`).toBe(
          0
        );
        expect(parseOkJson(json.stdout).ok).toBe(true);
      }
      for (const args of [
        ["--strict-zero", "analyze"],
        ["--help", "--strict-zero"],
        ["witness", "--strict-zero"],
        [
          "check",
          "--config",
          "proofseam.json",
          "--config",
          "proofseam.json",
          "--strict-zero",
          "--cwd",
          dir,
        ],
        ...A.map(commands, (c) => [
          ...c,
          "--strict-zero",
          "--cwd",
          dir,
          "--cwd",
          dir,
        ]),
        ...A.map(commands, (c) => [...c, "--strict-zero=false", "--cwd", dir]),
      ]) {
        expect((await captureMain(args)).code, A.join(args, " ")).toBe(1);
      }
      expect(
        (
          await captureMain([
            "witness",
            "--strict-zero",
            "analyze",
            "--cwd",
            dir,
          ])
        ).code
      ).toBe(0);
      for (const cmd of commands)
        expect(
          (await captureMain([...cmd, "--help", "--strict-zero"])).code
        ).toBe(0);
      writeText(
        dir,
        "proofseam.json",
        JSON.stringify({ version: 1, mode: "gate" })
      );
      writeText(
        dir,
        "src/pure.ts",
        "// proofseam-disable\nexport const time = Date.now();"
      );
      for (const cmd of commands)
        expect(
          (await captureMain([...cmd, "--cwd", dir, "--strict-zero"])).code
        ).toBe(2);
      expect(
        (
          await captureMain([
            "witness",
            "analyze",
            "--strict-zero",
            "--cwd",
            "-h",
          ])
        ).code
      ).toBe(1);
      const eq = await captureMain([
        "analyze",
        "--cwd",
        dir,
        "--strict-zero=true",
      ]);
      expect(eq.code).toBe(1);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("rejects the full matrix of CLI exception flags across analyze, check, and witness analyze under --strict-zero", async () => {
    const dir = makeTempDir("ps-sz-matrix-");
    try {
      writeText(dir, "proofseam.json", cleanConfig);
      writeText(dir, "src/pure.ts", "export const x = 1;\n");
      const matrix: ReadonlyArray<{
        readonly label: string;
        readonly base: ReadonlyArray<string>;
        readonly badFlags: ReadonlyArray<ReadonlyArray<string>>;
      }> = [
        {
          label: "analyze",
          base: ["analyze", "--cwd", dir, "--strict-zero"],
          badFlags: [
            ["--preview"],
            ["--fix"],
            ["--dry-run"],
            ["--math-path", "src/**"],
            ["--lang", "ts"],
            ["--lang", "rust"],
            ["--baseline", "init"],
            ["--baseline", "update"],
            ["--baseline", "custom"],
            ["--include", "src/**"],
            ["--exclude", "src/**"],
            ["--known-violations", "kv.json"],
          ],
        },
        {
          label: "check",
          base: ["check", "--cwd", dir, "--strict-zero"],
          badFlags: [
            ["--tui"],
            ["--preview"],
            ["--baseline", "init"],
            ["--exclude", "src/**"],
            ["--known-violations", "kv.json"],
          ],
        },
        {
          label: "witness analyze",
          base: ["witness", "analyze", "--cwd", dir, "--strict-zero"],
          badFlags: [
            ["--preview"],
            ["--baseline", "init"],
            ["--baseline", "update"],
            ["--lang", "ts"],
            ["--lang", "rust"],
            ["--baseline-init"],
            ["--baseline-update"],
            ["--include", "src/**"],
            ["--exclude", "src/**"],
            ["--known-violations", "kv.json"],
          ],
        },
      ];
      for (const row of matrix) {
        for (const flags of row.badFlags) {
          const res = await captureMain([...row.base, ...flags]);
          expect(
            res.code,
            `${row.label} ${A.join(flags, " ")} must exit 1`
          ).toBe(1);
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("refuses default and configured baseline files even when empty, malformed, symlinked, or outside cwd", async () => {
    const outer = makeTempDir("ps-sz-outer-");
    const outsideBase = writeText(outer, "ext-baseline.json", "{}");
    const cases: ReadonlyArray<{
      readonly name: string;
      readonly setup: (dir: string) => void;
    }> = [
      {
        name: "empty default baseline",
        setup: (dir) => {
          writeText(dir, DEFAULT_BASELINE_FILE, "");
        },
      },
      {
        name: "malformed default baseline",
        setup: (dir) => {
          writeText(dir, DEFAULT_BASELINE_FILE, "{not json");
        },
      },
      {
        name: "dangling symlink default baseline",
        setup: (dir) => {
          fs.symlinkSync(
            path.join(outer, "missing-target.json"),
            path.join(dir, DEFAULT_BASELINE_FILE)
          );
        },
      },
      {
        name: "symlink to outside file default baseline",
        setup: (dir) => {
          fs.symlinkSync(outsideBase, path.join(dir, DEFAULT_BASELINE_FILE));
        },
      },
      {
        name: "directory default baseline",
        setup: (dir) => {
          fs.mkdirSync(path.join(dir, DEFAULT_BASELINE_FILE));
        },
      },
      {
        name: "configured baseline inside cwd",
        setup: (dir) => {
          writeText(
            dir,
            "proofseam.json",
            JSON.stringify({
              version: 1,
              mode: "gate",
              witness: { baseline: "custom-base.json" },
            })
          );
          writeText(dir, "custom-base.json", "");
        },
      },
      {
        name: "configured baseline outside cwd",
        setup: (dir) => {
          const rel = path.relative(dir, outsideBase);
          writeText(
            dir,
            "proofseam.json",
            JSON.stringify({
              version: 1,
              mode: "gate",
              witness: { baseline: rel },
            })
          );
        },
      },
    ];
    try {
      for (const tc of cases) {
        const dir = makeTempDir("ps-sz-base-");
        try {
          writeText(dir, "proofseam.json", cleanConfig);
          writeText(dir, "src/pure.ts", "export const ok = 42;\n");
          tc.setup(dir);
          for (const cmd of [
            ["analyze", "--cwd", dir, "--strict-zero"],
            ["check", "--cwd", dir, "--strict-zero"],
            ["witness", "analyze", "--cwd", dir, "--strict-zero"],
          ]) {
            const text = await captureMain(cmd);
            const json = await captureMain([...cmd, "--json"]);
            if (tc.name === "configured baseline outside cwd") {
              checkInvalidBaseline(text, json);
              continue;
            }
            expect(text.code, `${tc.name} / ${A.join(cmd, " ")} text`).toBe(2);
            expect(json.code, `${tc.name} / ${A.join(cmd, " ")} json`).toBe(2);
            const parsed = parseOkJson(json.stdout);
            expect(parsed.ok, `${tc.name} / ${A.join(cmd, " ")} json ok`).toBe(
              false
            );
          }
        } finally {
          fs.rmSync(dir, { recursive: true, force: true });
        }
      }
    } finally {
      fs.rmSync(outer, { recursive: true, force: true });
    }
  });
};
