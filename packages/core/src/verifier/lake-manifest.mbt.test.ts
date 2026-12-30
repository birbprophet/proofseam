import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import {
  classifyImportedAxioms,
  isForbiddenKernelAxiom,
  parseLakeManifest,
  readLakeManifestLock,
} from "@proofseam/core/verifier";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../exhaustive.fake.ts";

const SHA_A = "a1b2c3d4e5f6a1b2c3d4e5f6a1b2c3d4e5f6a1b2";
const SHA_B = "054b228ce0ac61d767c6e71ba73a24728f191b72";

const validManifest = (overrides?: Record<string, unknown>) =>
  JSON.stringify({
    version: "1.3.0",
    name: "sample_aeneas_proofs",
    packagesDir: ".lake/packages",
    fixedToolchain: true,
    packages: [
      {
        name: "batteries",
        type: "git",
        url: "https://github.com/leanprover-community/batteries",
        rev: SHA_B,
        inputRev: "v4.36.0",
        subDir: null,
        inherited: true,
      },
      {
        name: "aeneas",
        type: "git",
        url: "https://github.com/AeneasVerif/aeneas",
        rev: SHA_A,
        inputRev: "nightly",
        subDir: "backends/lean",
        inherited: false,
      },
    ],
    ...overrides,
  });

const FAULTS = [
  "valid",
  "empty",
  "malformedJson",
  "nulByte",
  "protoKey",
  "badVersion",
  "escapePackagesDir",
  "duplicatePkg",
  "shortRev",
  "missingRev",
  "escapeSubDir",
  "escapePathDir",
  "badType",
] as const;

it.effect(
  "records Aeneas and transitive dependencies from lake-manifest.json and refuses every malformed or unpinned lockfile",
  () =>
    Effect.gen(function* () {
      const seen = new Set<(typeof FAULTS)[number]>();
      const verdict = yield* checkTape({
        seed: 0x6640_0001,
        runs: 180,
        gen: (t) => t.pick(FAULTS) ?? "valid",
        prop: (fault) =>
          Effect.sync(() => {
            seen.add(fault);
            let raw = validManifest();
            if (fault === "empty") raw = "   ";
            else if (fault === "malformedJson") raw = "{not json";
            else if (fault === "nulByte") raw = `${raw}\0`;
            else if (fault === "protoKey")
              raw =
                '{"version":"1.0.0","name":"x","packagesDir":".lake/packages","packages":[],"__proto__":{"a":1}}';
            else if (fault === "badVersion")
              raw = validManifest({ version: "" });
            else if (fault === "escapePackagesDir")
              raw = validManifest({ packagesDir: "../outside" });
            else if (fault === "duplicatePkg")
              raw = validManifest({
                packages: [
                  {
                    name: "aeneas",
                    type: "git",
                    url: "https://github.com/AeneasVerif/aeneas",
                    rev: SHA_A,
                    inherited: false,
                  },
                  {
                    name: "aeneas",
                    type: "git",
                    url: "https://github.com/AeneasVerif/aeneas",
                    rev: SHA_B,
                    inherited: false,
                  },
                ],
              });
            else if (fault === "shortRev")
              raw = validManifest({
                packages: [
                  {
                    name: "aeneas",
                    type: "git",
                    url: "https://github.com/AeneasVerif/aeneas",
                    rev: "a1b2c3d",
                    inherited: false,
                  },
                ],
              });
            else if (fault === "missingRev")
              raw = validManifest({
                packages: [
                  {
                    name: "aeneas",
                    type: "git",
                    url: "https://github.com/AeneasVerif/aeneas",
                    inherited: false,
                  },
                ],
              });
            else if (fault === "escapeSubDir")
              raw = validManifest({
                packages: [
                  {
                    name: "aeneas",
                    type: "git",
                    url: "https://github.com/AeneasVerif/aeneas",
                    rev: SHA_A,
                    subDir: "../../etc",
                    inherited: false,
                  },
                ],
              });
            else if (fault === "escapePathDir")
              raw = validManifest({
                packages: [
                  {
                    name: "local_aeneas",
                    type: "path",
                    dir: "../sibling",
                    inherited: false,
                  },
                ],
              });
            else if (fault === "badType")
              raw = validManifest({
                packages: [
                  {
                    name: "aeneas",
                    type: "http",
                    url: "https://example.invalid/aeneas.tgz",
                    inherited: false,
                  },
                ],
              });
            const parsed = parseLakeManifest({ raw });
            assert.strictEqual(
              Result.isSuccess(parsed),
              fault === "valid",
              `${fault}: ${JSON.stringify(parsed)}`
            );
            if (fault === "valid" && Result.isSuccess(parsed)) {
              const lock = parsed.success;
              assert.strictEqual(lock.packages.length, 2);
              assert.strictEqual(lock.packages[0]?.name, "aeneas");
              assert.strictEqual(lock.packages[1]?.name, "batteries");
              assert.strictEqual(lock.aeneasPackages.length, 1);
              assert.strictEqual(lock.aeneasPackages[0]?.rev, SHA_A);
              assert.strictEqual(
                lock.aeneasPackages[0]?.subDir,
                "backends/lean"
              );
              assert.match(lock.manifestDigest, /^sha256:[0-9a-f]{64}$/u);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...FAULTS]);
    })
);

it.effect(
  "reads generated Aeneas-structured project lockfiles and refuses symlinked manifests",
  () =>
    Effect.sync(() => {
      const root = fs.mkdtempSync(
        path.join(os.tmpdir(), "proofseam-aeneas-root-")
      );
      try {
        fs.mkdirSync(path.join(root, "Aeneas"), { recursive: true });
        fs.writeFileSync(path.join(root, "Aeneas.lean"), "import Aeneas.Std\n");
        fs.writeFileSync(
          path.join(root, "Aeneas", "Std.lean"),
          "def sample : Nat := 1\n"
        );
        fs.writeFileSync(path.join(root, "Proof.lean"), "import Aeneas\n");
        const manifestFile = path.join(root, "lake-manifest.json");
        fs.writeFileSync(manifestFile, validManifest());
        const ok = readLakeManifestLock(root);
        assert.isTrue(Result.isSuccess(ok), JSON.stringify(ok));
        const outside = path.join(
          os.tmpdir(),
          `ps-ext-${String(process.pid)}.json`
        );
        fs.writeFileSync(outside, validManifest());
        try {
          fs.unlinkSync(manifestFile);
          fs.symlinkSync(outside, manifestFile);
          const sym = readLakeManifestLock(root);
          assert.isTrue(Result.isFailure(sym));
        } finally {
          fs.rmSync(outside, { force: true });
        }
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
      }
    })
);

it.effect(
  "classifies imported Aeneas axioms and refuses every custom, sorryAx-suffix, and compiler-trusting axiom by default",
  () =>
    Effect.gen(function* () {
      const cases = [
        { name: "propext", moduleName: "Init", expectKind: "standard" },
        {
          name: "Classical.choice",
          moduleName: "Init",
          expectKind: "standard",
        },
        { name: "Quot.sound", moduleName: "Init", expectKind: "standard" },
        {
          name: "Aeneas.Std.custom_ax",
          moduleName: "Aeneas.Std",
          expectKind: "custom",
        },
        {
          name: "Aeneas.sorryAx",
          moduleName: "Aeneas.Std",
          expectKind: "forbidden",
        },
        {
          name: "sorryAx",
          moduleName: "Proof",
          expectKind: "forbidden",
        },
        {
          name: "Lean.ofReduceBool",
          moduleName: "Proof",
          expectKind: "forbidden",
        },
        {
          name: "Lean.trustCompiler",
          moduleName: "Proof",
          expectKind: "forbidden",
        },
        {
          name: "Proof._native.decide",
          moduleName: "Proof",
          expectKind: "forbidden",
        },
      ] as const;
      const verdict = yield* exhaustive({
        axes: { item: cases },
        prop: ({ item }) =>
          Effect.sync(() => {
            assert.strictEqual(
              isForbiddenKernelAxiom(item.name),
              item.expectKind === "forbidden",
              item.name
            );
            const report = classifyImportedAxioms([
              { name: item.name, moduleName: item.moduleName },
            ]);
            assert.strictEqual(
              report.refused,
              item.expectKind !== "standard",
              item.name
            );
            if (item.expectKind === "custom") {
              assert.strictEqual(report.custom.length, 1);
              assert.include(report.summary, item.name);
              assert.include(report.summary, item.moduleName);
            } else if (item.expectKind === "forbidden") {
              assert.strictEqual(report.forbidden.length, 1);
              assert.include(report.summary, item.name);
            } else {
              assert.strictEqual(report.standard.length, 1);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
