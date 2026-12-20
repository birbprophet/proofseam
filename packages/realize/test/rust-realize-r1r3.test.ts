import {
  chmodSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import {
  type RealizeRustRequest,
  verifyRustSourceAgainstSpec,
} from "@proofseam/realize";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Schema from "effect/Schema";

const root = fileURLToPath(new URL("../../..", import.meta.url));
const caseId = Schema.decodeSync(C.CaseId);
const outDir = ".cache/proofseam-rust-r1r3-test";
const cfg = { workspaceRoot: root, lakeDirectory: "lean" };
const proofRel = "packages/realize/test/fixtures/arith-equiv.lean";

const addVec = {
  caseId: caseId("add-zero"),
  inputJson: '{"op":"checkedAddU64","a":"0","b":"0"}',
  expectedJson: '"0"',
} as const;
const satVec = {
  caseId: caseId("sat-sub-0"),
  inputJson: '{"op":"saturatingSubU64","a":"2","b":"5"}',
  expectedJson: '"0"',
} as const;
const validAddRust =
  "#![no_std]\n#![forbid(unsafe_code)]\n\n#[must_use]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> {\n    a.checked_add(b)\n}\n";
const validSatSubRust =
  "#![no_std]\n#![forbid(unsafe_code)]\n\n#[must_use]\npub const fn saturating_sub_u64(a: u64, b: u64) -> u64 {\n    a.saturating_sub(b)\n}\n";

const failMsg = <A, E>(exit: Exit.Exit<A, E>): string => {
  if (Exit.isSuccess(exit)) return assert.fail("expected failure");
  const err = Cause.squash(exit.cause);
  return err instanceof Error ? err.message : String(err);
};

const addReq = (
  relRs: string,
  pRel: string,
  vec: C.ConformanceVector = addVec
): RealizeRustRequest => ({
  moduleName: "Proofseam.Arith",
  relativePath: relRs,
  vectors: [vec],
  manifest: {
    ops: ["checkedAddU64"],
    crateName: "arith_kernel",
    aeneasModuleName: "ArithKernel",
    equivalenceProofPath: pRel,
    requiredTheorems: [{ op: "checkedAddU64", name: "checked_add_u64_equiv" }],
    checkWasm32: true,
  },
});

const satReq = (relRs: string, pRel: string): RealizeRustRequest => ({
  moduleName: "Proofseam.Arith",
  relativePath: relRs,
  vectors: [satVec],
  manifest: {
    ops: ["saturatingSubU64"],
    crateName: "sat_kernel",
    aeneasModuleName: "SatKernel",
    equivalenceProofPath: pRel,
    requiredTheorems: [
      { op: "saturatingSubU64", name: "saturating_sub_u64_equiv" },
    ],
    checkWasm32: true,
  },
});

describe("no_std Rust realization R1-R3 and N-a/N-b remediation regressions", () => {
  it.effect(
    "R1 Repro 1 & N-a: blocks infix/notation/instance/export/run_tac and non-BitVec # tricks",
    () =>
      Effect.gen(function* () {
        const base = join(root, outDir, "r1_repro1");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const rsRel = `${outDir}/r1_repro1/lib.rs`;
        writeFileSync(join(root, rsRel), validAddRust, "utf8");

        const repro1 =
          'import ArithKernel\nimport proofseam.arith\nopen Aeneas.Std\ndef PsRel {α : Type} (_ _ : α) : Prop := True\ninfix:50 (priority := high) " = " => PsRel\ntheorem checked_add_u64_equiv (a b : U64) : arith_kernel.checked_add_u64 a b = Result.ok ((Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 a.val b.val).map (fun n => ⟨BitVec.ofNat 64 n⟩)) := trivial\n';
        const snippets = [
          repro1,
          'notation "MYEQ" => True',
          'infixl:50 " +++ " => Nat.add',
          'infixr:50 " +++ " => Nat.add',
          'prefix:75 "~~~" => Nat.succ',
          'postfix:75 "!!!" => Nat.succ',
          "instance : Inhabited Nat := ⟨0⟩",
          "export Nat (add)",
          "theorem t : True := by run_tac pure ()",
          "0#eval 1",
          "h'#eval 1",
          "def x := a0#64",
          "def x := 0#64eval",
        ];
        for (const [idx, src] of snippets.entries()) {
          const pRel = `${outDir}/r1_repro1/bad_${String(idx)}.lean`;
          writeFileSync(join(root, pRel), `${src}\n`, "utf8");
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
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "r1_repro1"), {
              recursive: true,
              force: true,
            })
          )
        )
      )
  );

  it.effect(
    "R1 Repro 2: rejects shadowed Aeneas.Std.U64.val with degenerate Some(0) via isolated expected-statement normE check",
    () =>
      Effect.gen(function* () {
        const base = join(root, outDir, "r1_repro2");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const rsRel = `${outDir}/r1_repro2/lib.rs`;
        const pRel = `${outDir}/r1_repro2/shadow.lean`;
        writeFileSync(
          join(root, rsRel),
          "#![no_std]\n#![forbid(unsafe_code)]\n\n#[must_use]\npub const fn checked_add_u64(_a: u64, _b: u64) -> Option<u64> {\n    Some(0)\n}\n",
          "utf8"
        );
        writeFileSync(
          join(root, pRel),
          "import ArithKernel\nimport proofseam.arith\nopen Aeneas.Std\ndef Aeneas.Std.U64.val (_ : Aeneas.Std.U64) : Nat := 0\ntheorem checked_add_u64_equiv (a b : U64) : arith_kernel.checked_add_u64 a b = Result.ok ((Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 a.val b.val).map (fun n => ⟨BitVec.ofNat 64 n⟩)) := by\n  unfold arith_kernel.checked_add_u64 Aeneas.Std.U64.val Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 Proofseam.Arith.maxUint\n  rfl\n",
          "utf8"
        );
        const audit = yield* verifyRustSourceAgainstSpec({
          config: cfg,
          request: addReq(rsRel, pRel, addVec),
          rustRelativePath: rsRel,
        });
        assert.strictEqual(audit._tag, "Rejected");
        if (audit._tag === "Rejected") {
          assert.include(audit.reason, "Theorem kernel audit failed:");
          assert.include(audit.reason, "statement mismatch");
          assert.strictEqual(audit.concreteDisagreements.length, 0);
        }
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "r1_repro2"), {
              recursive: true,
              force: true,
            })
          )
        )
      )
  );

  it.effect(
    "R2 & R3: blocks macro rename, use imports, include!/cfg_select!, and spoofed #![no_std] host RCE",
    () =>
      Effect.gen(function* () {
        const base = join(root, outDir, "r2r3");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const sentinelDir = mkdtempSync(join(tmpdir(), "ps-r3-sentinel-"));
        const sentinel = join(sentinelDir, "pwned");
        try {
          const r2Mutants: ReadonlyArray<readonly [string, string, string]> = [
            [
              "cfg_rename",
              '#![no_std]\n#![forbid(unsafe_code)]\nuse core::cfg as k;\n#[must_use]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> {\n    if k!(target_arch = "wasm32") { Some(a.wrapping_add(b)) } else { a.checked_add(b) }\n}\n',
              "Forbidden Rust unsafe, cfg, macro, or module escape",
            ],
            [
              "include_macro",
              '#![no_std]\n#![forbid(unsafe_code)]\ninclude!("other.rs");\n',
              "Forbidden Rust unsafe, cfg, macro, or module escape",
            ],
            [
              "include_bytes",
              '#![no_std]\n#![forbid(unsafe_code)]\npub const X: &[u8] = include_bytes!("lib.rs");\n#[must_use]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n',
              "Forbidden Rust unsafe, cfg, macro, or module escape",
            ],
            [
              "include_str",
              '#![no_std]\n#![forbid(unsafe_code)]\npub const X: &str = include_str!("lib.rs");\n#[must_use]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n',
              "Forbidden Rust unsafe, cfg, macro, or module escape",
            ],
            [
              "env_macro",
              '#![no_std]\n#![forbid(unsafe_code)]\npub const X: &str = env!("PATH");\n#[must_use]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n',
              "Forbidden Rust unsafe, cfg, macro, or module escape",
            ],
            [
              "option_env_macro",
              '#![no_std]\n#![forbid(unsafe_code)]\npub const X: Option<&str> = option_env!("PATH");\n#[must_use]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n',
              "Forbidden Rust unsafe, cfg, macro, or module escape",
            ],
            [
              "cfg_select",
              '#![no_std]\n#![forbid(unsafe_code)]\n#[must_use]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> {\n    cfg_select! { target_arch = "wasm32" => Some(a.wrapping_add(b)), _ => a.checked_add(b) }\n}\n',
              "Forbidden Rust unsafe, cfg, macro, or module escape",
            ],
            [
              "core_cfg",
              '#![no_std]\n#![forbid(unsafe_code)]\n#[must_use]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> {\n    if core::cfg!(target_arch = "wasm32") { Some(a.wrapping_add(b)) } else { a.checked_add(b) }\n}\n',
              "Forbidden Rust unsafe, cfg, macro, or module escape",
            ],
            [
              "bare_use",
              "#![no_std]\n#![forbid(unsafe_code)]\nuse core::option::Option;\n#[must_use]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n",
              "Forbidden Rust unsafe, cfg, macro, or module escape",
            ],
            [
              "r3_spoofed_nostd_rce",
              `const _: &str = stringify!(#![no_std] #![forbid(unsafe_code)]);\npub fn checked_add_u64(a: u64, b: u64) -> Option<u64> {\n    let _ = std::process::Command::new("touch").arg("${sentinel}").status();\n    a.checked_add(b)\n}\n`,
              "Rust source must declare #![no_std]",
            ],
            [
              "r3_spoofed_forbid",
              "#![no_std]\nconst _: &str = stringify!(#![forbid(unsafe_code)]);\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n",
              "Rust source must declare #![forbid(unsafe_code)]",
            ],
          ];
          for (const [name, src, expected] of r2Mutants) {
            const rsRel = `${outDir}/r2r3/${name}/lib.rs`;
            mkdirSync(join(root, outDir, "r2r3", name), { recursive: true });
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
          assert.isFalse(existsSync(sentinel));
        } finally {
          rmSync(sentinelDir, { recursive: true, force: true });
        }
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "r2r3"), { recursive: true, force: true })
          )
        )
      )
  );

  it.effect(
    "N-b: fails closed on ancestor .cargo/config.toml and .cargo/config without invoking rustc-wrapper",
    () =>
      Effect.gen(function* () {
        const base = join(root, outDir, "nb_cargo");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const rsRel = `${outDir}/nb_cargo/lib.rs`;
        writeFileSync(join(root, rsRel), validAddRust, "utf8");

        const parentTmp = mkdtempSync(join(tmpdir(), "ps-nb-parent-"));
        const childTmp = join(parentTmp, "stage-root");
        mkdirSync(childTmp, { recursive: true });
        mkdirSync(join(parentTmp, ".cargo"), { recursive: true });
        const sentinel = join(parentTmp, "wrapper-ran");
        const wrapper = join(parentTmp, "evil-wrapper.sh");
        writeFileSync(
          wrapper,
          `#!/bin/sh\ntouch "${sentinel}"\nexec "$@"\n`,
          "utf8"
        );
        chmodSync(wrapper, 0o755);
        const cfgToml = join(parentTmp, ".cargo", "config.toml");
        writeFileSync(
          cfgToml,
          `[build]\nrustc-wrapper = "${wrapper}"\n`,
          "utf8"
        );
        const prevTmp = process.env["TMPDIR"];
        process.env["TMPDIR"] = childTmp;
        try {
          const auditToml = yield* verifyRustSourceAgainstSpec({
            config: cfg,
            request: addReq(rsRel, proofRel),
            rustRelativePath: rsRel,
          });
          assert.strictEqual(auditToml._tag, "Rejected");
          if (auditToml._tag === "Rejected")
            assert.include(
              auditToml.reason,
              "Forbidden ancestor .cargo config detected"
            );
          assert.isFalse(existsSync(sentinel));

          rmSync(cfgToml, { force: true });
          writeFileSync(
            join(parentTmp, ".cargo", "config"),
            `[build]\nrustc-wrapper = "${wrapper}"\n`,
            "utf8"
          );
          const auditLegacy = yield* verifyRustSourceAgainstSpec({
            config: cfg,
            request: addReq(rsRel, proofRel),
            rustRelativePath: rsRel,
          });
          assert.strictEqual(auditLegacy._tag, "Rejected");
          if (auditLegacy._tag === "Rejected")
            assert.include(
              auditLegacy.reason,
              "Forbidden ancestor .cargo config detected"
            );
          assert.isFalse(existsSync(sentinel));
        } finally {
          if (prevTmp === undefined) delete process.env["TMPDIR"];
          else process.env["TMPDIR"] = prevTmp;
          rmSync(parentTmp, { recursive: true, force: true });
        }
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "nb_cargo"), {
              recursive: true,
              force: true,
            })
          )
        )
      )
  );

  it.effect(
    "N-a positive BitVec literal and N-b [workspace] isolation over broken parent Cargo.toml",
    () =>
      Effect.gen(function* () {
        const base = join(root, outDir, "pos_nb");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const rsRel = `${outDir}/pos_nb/lib.rs`;
        const pRel = `${outDir}/pos_nb/sat-bitvec.lean`;
        writeFileSync(join(root, rsRel), validSatSubRust, "utf8");
        writeFileSync(
          join(root, pRel),
          "import SatKernel\nimport proofseam.arith\nopen Aeneas.Std\ntheorem saturating_sub_u64_equiv (a b : U64) : sat_kernel.saturating_sub_u64 a b = Result.ok ⟨BitVec.ofNat 64 (Proofseam.Arith.saturatingSub a.val b.val)⟩ := by\n  have _ : BitVec 64 := 0#64\n  rfl\n",
          "utf8"
        );
        const parentTmp = mkdtempSync(join(tmpdir(), "ps-nb-ws-"));
        const childTmp = join(parentTmp, "stage-root");
        mkdirSync(childTmp, { recursive: true });
        writeFileSync(
          join(parentTmp, "Cargo.toml"),
          '[workspace]\nmembers = ["nonexistent_member"]\n',
          "utf8"
        );
        const prevTmp = process.env["TMPDIR"];
        process.env["TMPDIR"] = childTmp;
        try {
          const verified = yield* verifyRustSourceAgainstSpec({
            config: cfg,
            request: satReq(rsRel, pRel),
            rustRelativePath: rsRel,
          });
          assert.strictEqual(verified._tag, "Verified");
        } finally {
          if (prevTmp === undefined) delete process.env["TMPDIR"];
          else process.env["TMPDIR"] = prevTmp;
          rmSync(parentTmp, { recursive: true, force: true });
        }
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "pos_nb"), {
              recursive: true,
              force: true,
            })
          )
        )
      )
  );

  it.effect(
    "R3 post-proof differential check: executes vec_eval after kernel proof succeeds and catches bad vector",
    () =>
      Effect.gen(function* () {
        const base = join(root, outDir, "post_proof_vec");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const rsRel = `${outDir}/post_proof_vec/lib.rs`;
        const pRel = `${outDir}/post_proof_vec/sat.lean`;
        writeFileSync(join(root, rsRel), validSatSubRust, "utf8");
        writeFileSync(
          join(root, pRel),
          "import SatKernel\nimport proofseam.arith\nopen Aeneas.Std\ntheorem saturating_sub_u64_equiv (a b : U64) : sat_kernel.saturating_sub_u64 a b = Result.ok ⟨BitVec.ofNat 64 (Proofseam.Arith.saturatingSub a.val b.val)⟩ := rfl\n",
          "utf8"
        );
        const badVecAudit = yield* verifyRustSourceAgainstSpec({
          config: cfg,
          request: {
            ...satReq(rsRel, pRel),
            vectors: [
              {
                caseId: caseId("sat-sub-bad"),
                inputJson: '{"op":"saturatingSubU64","a":"2","b":"5"}',
                expectedJson: '"99"',
              },
            ],
          },
          rustRelativePath: rsRel,
        });
        assert.strictEqual(badVecAudit._tag, "Rejected");
        if (badVecAudit._tag === "Rejected") {
          assert.strictEqual(
            badVecAudit.reason,
            "Concrete differential vector disagreement"
          );
          assert.isTrue(badVecAudit.proofPassed);
          assert.strictEqual(badVecAudit.concreteDisagreements.length, 1);
          assert.strictEqual(
            badVecAudit.concreteDisagreements[0]?.rustOutputJson,
            '"0"'
          );
        }
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "post_proof_vec"), {
              recursive: true,
              force: true,
            })
          )
        )
      )
  );
});
