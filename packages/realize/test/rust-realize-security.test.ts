import {
  chmodSync,
  copyFileSync,
  mkdirSync,
  mkdtempSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import {
  buildRustAssumptionsEntries,
  realizeNoStdRust,
  type RealizeRustRequest,
  sanitizedEnv,
  verifyRustSourceAgainstSpec,
} from "@proofseam/realize";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Schema from "effect/Schema";

const root = fileURLToPath(new URL("../../..", import.meta.url));
const caseId = Schema.decodeSync(C.CaseId);
const outDir = ".cache/proofseam-rust-security-test";
const cfg = { workspaceRoot: root, lakeDirectory: "lean" };
const proofRel = "packages/realize/test/fixtures/arith-equiv.lean";

const addVec = {
  caseId: caseId("add-0"),
  inputJson: '{"op":"checkedAddU64","a":"1","b":"2"}',
  expectedJson: '"3"',
} as const;
const satVec = {
  caseId: caseId("sat-sub-0"),
  inputJson: '{"op":"saturatingSubU64","a":"2","b":"5"}',
  expectedJson: '"0"',
} as const;
const validAddRust =
  "#![no_std]\n#![forbid(unsafe_code)]\n\n#[must_use]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> {\n    a.checked_add(b)\n}\n";

const failMsg = <A, E>(exit: Exit.Exit<A, E>): string => {
  if (Exit.isSuccess(exit)) return assert.fail("expected failure");
  const err = Cause.squash(exit.cause);
  return err instanceof Error ? err.message : String(err);
};

const addReq = (
  relRs: string,
  pRel: string,
  thmName = "checked_add_u64_equiv"
): RealizeRustRequest => ({
  moduleName: "Proofseam.Arith",
  relativePath: relRs,
  vectors: [addVec],
  manifest: {
    ops: ["checkedAddU64"],
    crateName: "arith_kernel",
    aeneasModuleName: "ArithKernel",
    equivalenceProofPath: pRel,
    requiredTheorems: [{ op: "checkedAddU64", name: thmName }],
    checkWasm32: true,
  },
});

const B1_CASES: ReadonlyArray<readonly [string, string, string, string]> = [
  [
    "rfl",
    "import ArithKernel\nimport proofseam.arith\nopen Aeneas.Std\ntheorem checked_add_u64_equiv (a b : U64) : arith_kernel.checked_add_u64 a b = arith_kernel.checked_add_u64 a b := rfl\n",
    "checked_add_u64_equiv",
    "statement mismatch",
  ],
  [
    "const",
    "import ArithKernel\nimport proofseam.arith\nopen Aeneas.Std\ntheorem checked_add_u64_equiv (a b : U64) : Function.const _ (arith_kernel.checked_add_u64 a b) (Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 a.val b.val) = arith_kernel.checked_add_u64 a b := rfl\n",
    "checked_add_u64_equiv",
    "statement mismatch",
  ],
  [
    "plift",
    "import ArithKernel\nimport proofseam.arith\nopen Aeneas.Std\ntheorem checked_add_u64_equiv (a b : U64) (h : PLift False) : arith_kernel.checked_add_u64 a b = Result.ok ((Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 a.val b.val).map (fun n => ⟨BitVec.ofNat 64 n⟩)) := h.down.elim\n",
    "checked_add_u64_equiv",
    "statement mismatch",
  ],
  [
    "empty",
    "import ArithKernel\nimport proofseam.arith\nopen Aeneas.Std\ntheorem checked_add_u64_equiv (a b : U64) (h : Empty) : arith_kernel.checked_add_u64 a b = Result.ok ((Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 a.val b.val).map (fun n => ⟨BitVec.ofNat 64 n⟩)) := h.elim\n",
    "checked_add_u64_equiv",
    "statement mismatch",
  ],
  [
    "imported",
    "import ArithKernel\nimport proofseam.arith\n",
    "Proofseam.Arith.checkedAdd_spec",
    "theorem not defined in EquivProof",
  ],
];

describe("no_std Rust realization adversarial security regressions (B1-B6, F3, N1-N4)", () => {
  for (const [label, src, thm, expected] of B1_CASES) {
    it.effect(`B1: rejects vacuous/imported proof bypass (${label})`, () =>
      Effect.gen(function* () {
        const dirRel = `${outDir}/b1_${label}`;
        const dirAbs = join(root, dirRel);
        rmSync(dirAbs, { recursive: true, force: true });
        mkdirSync(dirAbs, { recursive: true });
        const rsRel = `${dirRel}/lib.rs`;
        const pRel = `${dirRel}/${label}.lean`;
        writeFileSync(join(root, rsRel), validAddRust, "utf8");
        writeFileSync(join(root, pRel), src, "utf8");
        const audit = yield* verifyRustSourceAgainstSpec({
          config: cfg,
          request: addReq(rsRel, pRel, thm),
          rustRelativePath: rsRel,
        });
        assert.strictEqual(audit._tag, "Rejected");
        if (audit._tag === "Rejected") {
          assert.include(audit.reason, "Theorem kernel audit failed:");
          assert.include(audit.reason, expected);
        }
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, `b1_${label}`), {
              recursive: true,
              force: true,
            })
          )
        )
      )
    );
  }

  it.effect(
    "B2, B3, N1, N4: enforces 1-to-1 op coverage, blocks cfg/no_std/attribute escapes, and rejects reserved names",
    () =>
      Effect.gen(function* () {
        const base = join(root, outDir, "b23");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const bReq = addReq(`${outDir}/b23/lib.rs`, proofRel);

        assert.include(
          failMsg(
            yield* Effect.exit(
              realizeNoStdRust({
                config: cfg,
                request: {
                  ...bReq,
                  manifest: {
                    ...bReq.manifest,
                    ops: ["checkedAddU64", "checkedMulU64"],
                  },
                },
              })
            )
          ),
          "Missing required theorem for op checkedMulU64"
        );
        assert.include(
          failMsg(
            yield* Effect.exit(
              realizeNoStdRust({
                config: cfg,
                request: {
                  ...bReq,
                  manifest: { ...bReq.manifest, checkWasm32: false },
                },
              })
            )
          ),
          "wasm32 check cannot be disabled for verified realization"
        );

        const mutants: ReadonlyArray<readonly [string, string, string]> = [
          [
            "cfg_split",
            '#! [no_std]\n#![forbid(unsafe_code)]\n#[cfg(not(target_arch = "wasm32"))]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n#[cfg(target_arch = "wasm32")]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { Some(a.wrapping_add(b)) }\n',
            "Rust source must declare #![no_std]",
          ],
          [
            "cfg_split_valid_hdr",
            '#![no_std]\n#![forbid(unsafe_code)]\n#[cfg(not(target_arch = "wasm32"))]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n#[cfg(target_arch = "wasm32")]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { Some(a.wrapping_add(b)) }\n',
            "Forbidden Rust attribute, cfg, or lint escape",
          ],
          [
            "cfg_macro",
            '#![no_std]\n#![forbid(unsafe_code)]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { if cfg!(target_arch = "wasm32") { Some(a.wrapping_add(b)) } else { a.checked_add(b) } }\n',
            "Forbidden Rust unsafe, cfg, macro, or module escape",
          ],
          [
            "n1_str",
            '#![no_std]\n#![forbid(unsafe_code)]\n#[doc = "]", allow(clippy::arithmetic_side_effects)]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { Some(a + b) }\n',
            "Forbidden Rust attribute, cfg, or lint escape",
          ],
          [
            "n1_raw",
            '#![no_std]\n#![forbid(unsafe_code)]\n#[doc = r#"]"#, cfg_attr(all(), allow(clippy::all))]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n',
            "Forbidden Rust attribute, cfg, or lint escape",
          ],
          [
            "no_nostd",
            "#![forbid(unsafe_code)]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n",
            "Rust source must declare #![no_std]",
          ],
        ];
        for (const [name, src, expected] of mutants) {
          const rsRel = `${outDir}/b23/${name}/lib.rs`;
          mkdirSync(join(root, outDir, "b23", name), { recursive: true });
          writeFileSync(join(root, rsRel), src, "utf8");
          assert.include(
            failMsg(
              yield* Effect.exit(
                verifyRustSourceAgainstSpec({
                  config: cfg,
                  request: addReq(rsRel, proofRel),
                  rustRelativePath: rsRel,
                })
              )
            ),
            expected
          );
        }
        assert.include(
          failMsg(
            yield* Effect.exit(
              realizeNoStdRust({
                config: cfg,
                request: {
                  ...bReq,
                  manifest: { ...bReq.manifest, crateName: "equiv_proof" },
                },
              })
            )
          ),
          "Reserved crateName rejected"
        );
        for (const badMod of ["EquivProof", "AuditRun"]) {
          assert.include(
            failMsg(
              yield* Effect.exit(
                realizeNoStdRust({
                  config: cfg,
                  request: {
                    ...bReq,
                    manifest: { ...bReq.manifest, aeneasModuleName: badMod },
                  },
                })
              )
            ),
            "Reserved aeneasModuleName rejected"
          );
        }
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "b23"), { recursive: true, force: true })
          )
        )
      )
  );

  it.effect(
    "B5, B6, N3: blocks ambient Lean authority, sanitizes env, rejects fake binaries on emit+verify, and blocks symlinks/.GIT",
    () =>
      Effect.gen(function* () {
        const base = join(root, outDir, "b56");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const rsRel = `${outDir}/b56/lib.rs`;
        writeFileSync(join(root, rsRel), validAddRust, "utf8");

        const badSnippets = [
          "#eval 1",
          "#check Nat",
          "#print Nat",
          "#reduce 1",
          "#guard_msgs in #eval 1",
          "elab foo : command => pure ()",
          'macro "x" : term => `(1)',
          "macro_rules | `(1) => `(1)",
          'syntax "foo" : term',
          "declare_syntax_cat foo",
          "initialize x : Nat ← pure 0",
          "builtin_initialize x : Nat ← pure 0",
          "set_option maxHeartbeats 0",
          "opaque f : Nat := 0",
          "unsafe def f : Nat := 0",
          '@[extern "c"] def f : Nat := 0',
          "@[implemented_by f] def g : Nat := 0",
          "run_cmd pure ()",
          "def f : IO Unit := pure ()",
          'def f : System.FilePath := "/tmp"',
        ];
        for (const [idx, s] of badSnippets.entries()) {
          const pRel = `${outDir}/b56/bad_${String(idx)}.lean`;
          writeFileSync(join(root, pRel), `${s}\n`, "utf8");
          assert.include(
            failMsg(
              yield* Effect.exit(
                verifyRustSourceAgainstSpec({
                  config: cfg,
                  request: addReq(rsRel, pRel),
                  rustRelativePath: rsRel,
                })
              )
            ),
            "Forbidden Lean syntax in proof"
          );
        }

        const prev = [
          process.env["RUSTFLAGS"],
          process.env["GITHUB_TOKEN"],
          process.env["CARGO_TARGET_DIR"],
        ] as const;
        try {
          process.env["RUSTFLAGS"] = "--evil-flag";
          process.env["GITHUB_TOKEN"] = "secret-token";
          process.env["CARGO_TARGET_DIR"] = "/tmp/evil-target";
          const clean = sanitizedEnv();
          assert.isUndefined(clean["RUSTFLAGS"]);
          assert.isUndefined(clean["GITHUB_TOKEN"]);
          assert.isUndefined(clean["CARGO_TARGET_DIR"]);
        } finally {
          if (prev[0] === undefined) delete process.env["RUSTFLAGS"];
          else process.env["RUSTFLAGS"] = prev[0];
          if (prev[1] === undefined) delete process.env["GITHUB_TOKEN"];
          else process.env["GITHUB_TOKEN"] = prev[1];
          if (prev[2] === undefined) delete process.env["CARGO_TARGET_DIR"];
          else process.env["CARGO_TARGET_DIR"] = prev[2];
        }

        const fakeBin = join(base, "fake_tool");
        writeFileSync(fakeBin, "#!/bin/sh\nexit 0\n", "utf8");
        chmodSync(fakeBin, 0o755);
        assert.include(
          failMsg(
            yield* Effect.exit(
              realizeNoStdRust({
                config: { ...cfg, leanBinary: fakeBin },
                request: addReq(rsRel, proofRel),
              })
            )
          ),
          "Lean 4.36.0 provenance check failed"
        );
        const vFakeLean = yield* verifyRustSourceAgainstSpec({
          config: { ...cfg, leanBinary: fakeBin },
          request: addReq(rsRel, proofRel),
          rustRelativePath: rsRel,
        });
        assert.strictEqual(vFakeLean._tag, "Rejected");
        if (vFakeLean._tag === "Rejected")
          assert.include(
            vFakeLean.reason,
            "Lean 4.36.0 provenance check failed"
          );
        const vFakeChk = yield* verifyRustSourceAgainstSpec({
          config: { ...cfg, leancheckerBinary: fakeBin },
          request: addReq(rsRel, proofRel),
          rustRelativePath: rsRel,
        });
        assert.strictEqual(vFakeChk._tag, "Rejected");
        if (vFakeChk._tag === "Rejected")
          assert.include(
            vFakeChk.reason,
            "leanchecker provenance check failed"
          );

        const outsideDir = mkdtempSync(join(tmpdir(), "ps-escape-"));
        try {
          writeFileSync(join(outsideDir, "lib.rs"), validAddRust, "utf8");
          symlinkSync(outsideDir, join(base, "escape_link"));
          assert.include(
            failMsg(
              yield* Effect.exit(
                realizeNoStdRust({
                  config: cfg,
                  request: addReq(`${outDir}/b56/escape_link/lib.rs`, proofRel),
                })
              )
            ),
            "Rust output path must be a crate root lib.rs"
          );
          assert.include(
            failMsg(
              yield* Effect.exit(
                verifyRustSourceAgainstSpec({
                  config: cfg,
                  request: addReq(rsRel, proofRel),
                  rustRelativePath: `${outDir}/b56/escape_link/lib.rs`,
                })
              )
            ),
            "Target Rust file missing or outside workspace"
          );
          assert.include(
            failMsg(
              yield* Effect.exit(
                realizeNoStdRust({
                  config: cfg,
                  request: addReq(".GIT/lib.rs", proofRel),
                })
              )
            ),
            "Rust output path must be a crate root lib.rs"
          );
        } finally {
          rmSync(outsideDir, { recursive: true, force: true });
        }
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "b56"), { recursive: true, force: true })
          )
        )
      )
  );

  it.effect("F3: never fabricates propext on empty axioms", () =>
    Effect.gen(function* () {
      yield* Effect.void;
      const emptyEntries = buildRustAssumptionsEntries({
        moduleName: "Proofseam.Arith",
        axioms: [],
        receiptDigest: C.sha256Digest("r"),
      });
      assert.deepStrictEqual(
        Arr.map(emptyEntries, (e) => [e.id, e.kind]),
        [["lean-axioms:none", "precondition"]]
      );
    })
  );

  it.effect(
    "N2: ignores poisoned repo .cargo/config.toml via isolated staging",
    () =>
      Effect.gen(function* () {
        const ws = mkdtempSync(join(tmpdir(), "ps-n2-ws-"));
        try {
          mkdirSync(join(ws, ".cargo"), { recursive: true });
          writeFileSync(
            join(ws, ".cargo", "config.toml"),
            '[build]\nrustflags = ["--poisoned-repo-config"]\n',
            "utf8"
          );
          mkdirSync(join(ws, "lean", "proofseam"), { recursive: true });
          copyFileSync(
            join(root, "lean", "proofseam", "arith.lean"),
            join(ws, "lean", "proofseam", "arith.lean")
          );
          copyFileSync(
            join(root, "lean", "proofseam", "rustemit.lean"),
            join(ws, "lean", "proofseam", "rustemit.lean")
          );
          writeFileSync(
            join(ws, "sat-equiv.lean"),
            "import SatKernel\nimport proofseam.arith\nopen Aeneas.Std\ntheorem saturating_sub_u64_equiv (a b : U64) : sat_kernel.saturating_sub_u64 a b = Result.ok ⟨BitVec.ofNat 64 (Proofseam.Arith.saturatingSub a.val b.val)⟩ := rfl\n",
            "utf8"
          );
          const res = yield* realizeNoStdRust({
            config: { workspaceRoot: ws, lakeDirectory: "lean" },
            request: {
              moduleName: "Proofseam.Arith",
              relativePath: "out/lib.rs",
              vectors: [satVec],
              manifest: {
                ops: ["saturatingSubU64"],
                crateName: "sat_kernel",
                aeneasModuleName: "SatKernel",
                equivalenceProofPath: "sat-equiv.lean",
                requiredTheorems: [
                  { op: "saturatingSubU64", name: "saturating_sub_u64_equiv" },
                ],
                allowedAxioms: ["Quot.sound", "propext"],
                checkWasm32: true,
              },
            },
          });
          assert.strictEqual(res.manifest.status, "verified");
          assert.deepStrictEqual(res.bindings[0]?.axioms, [
            "Quot.sound",
            "propext",
          ]);
        } finally {
          rmSync(ws, { recursive: true, force: true });
        }
      })
  );
});
