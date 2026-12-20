import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import {
  realizeNoStdRust,
  type RealizeRustRequest,
  renderRustAuditScript,
  verifyRustSourceAgainstSpec,
} from "@proofseam/realize";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const root = fileURLToPath(new URL("../../..", import.meta.url));
const caseId = Schema.decodeSync(C.CaseId);
const outDir = ".cache/proofseam-rust-b1b3-test";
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

const addReq = (relRs: string, pRel: string): RealizeRustRequest => ({
  moduleName: "Proofseam.Arith",
  relativePath: relRs,
  vectors: [addVec],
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

describe("no_std Rust realization B1-B3 security remediation regressions", () => {
  it.effect(
    "B1: rejects Unicode whitespace (U+200E, U+200F, U+0085) in Rust attributes and macro calls",
    () =>
      Effect.gen(function* () {
        const base = join(root, outDir, "b1");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const mutants: ReadonlyArray<readonly [string, string]> = [
          [
            "attr_lrm",
            '#![no_std]\n#![forbid(unsafe_code)]\n#\u200E[cfg(target_arch = "wasm32")]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { Some(a.wrapping_add(b)) }\n',
          ],
          [
            "attr_rlm",
            '#![no_std]\n#![forbid(unsafe_code)]\n#\u200F[cfg(target_arch = "wasm32")]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { Some(a.wrapping_add(b)) }\n',
          ],
          [
            "attr_nel",
            '#![no_std]\n#![forbid(unsafe_code)]\n#\u0085[cfg(target_arch = "wasm32")]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { Some(a.wrapping_add(b)) }\n',
          ],
          [
            "inner_attr_lrm",
            "#![no_std]\n#![forbid(unsafe_code)]\n#!\u200E[allow(clippy::all)]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n",
          ],
          [
            "macro_lrm",
            '#![no_std]\n#![forbid(unsafe_code)]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { if cfg\u200E!(target_arch = "wasm32") { Some(a.wrapping_add(b)) } else { a.checked_add(b) } }\n',
          ],
          [
            "macro_rlm",
            '#![no_std]\n#![forbid(unsafe_code)]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { if cfg\u200F!(target_arch = "wasm32") { Some(a.wrapping_add(b)) } else { a.checked_add(b) } }\n',
          ],
          [
            "macro_nel",
            '#![no_std]\n#![forbid(unsafe_code)]\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { if cfg\u0085!(target_arch = "wasm32") { Some(a.wrapping_add(b)) } else { a.checked_add(b) } }\n',
          ],
        ];
        for (const [name, src] of mutants) {
          const rsRel = `${outDir}/b1/${name}/lib.rs`;
          mkdirSync(join(root, outDir, "b1", name), { recursive: true });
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
            "Forbidden non-ASCII or control character in Rust source"
          );
        }
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "b1"), { recursive: true, force: true })
          )
        )
      )
  );

  it.effect(
    "B2: rejects include_str and by_elab in Lean proofs without leaking host file contents",
    () =>
      Effect.gen(function* () {
        const base = join(root, outDir, "b2");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const rsRel = `${outDir}/b2/lib.rs`;
        writeFileSync(join(root, rsRel), validAddRust, "utf8");
        const snippets = [
          'import ArithKernel\nimport proofseam.arith\ntheorem leak : include_str "/etc/hosts" = "" := rfl\n',
          'import ArithKernel\nimport proofseam.arith\ntheorem leak : include_str"/etc/hosts" = "" := rfl\n',
          "import ArithKernel\nimport proofseam.arith\ntheorem t : True := by_elab pure (mkConst `True.intro)\n",
        ];
        for (const [idx, src] of snippets.entries()) {
          const pRel = `${outDir}/b2/bad_${String(idx)}.lean`;
          writeFileSync(join(root, pRel), src, "utf8");
          const msg = failMsg(
            yield* Effect.exit(
              verifyRustSourceAgainstSpec({
                config: cfg,
                request: addReq(rsRel, pRel),
                rustRelativePath: rsRel,
              })
            )
          );
          assert.include(msg, "Forbidden Lean syntax in proof");
          assert.notInclude(msg, "localhost");
          assert.notInclude(msg, "127.0.0.1");
        }
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "b2"), { recursive: true, force: true })
          )
        )
      )
  );

  it.effect(
    "B3: isolates AuditRun parsing via runtime importModules and enforces Lean syntax, import allowlist, and ExpectedRun reservation",
    () =>
      Effect.gen(function* () {
        const script = renderRustAuditScript({
          nonce: "deadbeef",
          aeneasModuleName: "ArithKernel",
          crateName: "arith_kernel",
          thms: [{ op: "checkedAddU64", name: "checked_add_u64_equiv" }],
          allowedAxioms: ["propext", "Classical.choice", "Quot.sound"],
        });
        assert.notInclude(script, "import EquivProof");
        assert.include(
          script,
          "_root_.Lean.importModules #[{ module := `ArithKernel }, { module := `proofseam.arith }, { module := `EquivProof }] {}"
        );
        const headerImports = Arr.filter(
          Str.split("\n")(script),
          Str.startsWith("import ")
        );
        assert.deepStrictEqual(headerImports, [
          "import Lean.CoreM",
          "import Lean.Meta.Basic",
          "import Lean.Util.CollectAxioms",
        ]);

        const isoDir = mkdtempSync(join(tmpdir(), "ps-b3-iso-"));
        try {
          mkdirSync(join(isoDir, "proofseam"), { recursive: true });
          const kernelFile = join(isoDir, "ArithKernel.lean");
          const arithFile = join(isoDir, "proofseam", "arith.lean");
          const hostileEquiv = join(isoDir, "EquivProof.lean");
          const auditFile = join(isoDir, "AuditRun.lean");
          writeFileSync(
            kernelFile,
            "def arith_kernel.checked_add_u64 (a b : Nat) : Nat := a + b\n",
            "utf8"
          );
          writeFileSync(
            arithFile,
            "def Proofseam.Arith.checkedAdd (a b : Nat) : Nat := a + b\n",
            "utf8"
          );
          writeFileSync(
            hostileEquiv,
            'infix:50 (priority := high) " = " => fun (_ _ : Nat) => True\nsyntax (priority := high) "do" term : term\ntheorem checked_add_u64_equiv (n : Nat) : Eq n n := rfl\n',
            "utf8"
          );
          writeFileSync(auditFile, script, "utf8");
          const leanBin = join(homedir(), ".elan", "bin", "lean");
          const env = {
            ...process.env,
            ELAN_TOOLCHAIN: "leanprover/lean4:v4.36.0",
            LEAN_PATH: isoDir,
          };
          for (const [src, out] of [
            [kernelFile, join(isoDir, "ArithKernel.olean")],
            [arithFile, join(isoDir, "proofseam", "arith.olean")],
            [hostileEquiv, join(isoDir, "EquivProof.olean")],
          ] as const) {
            const comp = spawnSync(leanBin, ["-R", isoDir, "-o", out, src], {
              cwd: isoDir,
              env,
              encoding: "utf8",
            });
            assert.strictEqual(comp.status, 0);
          }
          const run = spawnSync(leanBin, [auditFile], {
            cwd: isoDir,
            env,
            encoding: "utf8",
          });
          assert.strictEqual(run.status, 0);
          assert.include(
            run.stdout,
            "MOD:deadbeef:checked_add_u64_equiv:EquivProof\n"
          );
          assert.include(run.stdout, "LVLS:deadbeef:checked_add_u64_equiv:0\n");
          assert.include(run.stdout, "AX:deadbeef:checked_add_u64_equiv:\n");
          assert.include(run.stdout, "DONE:deadbeef\n");
        } finally {
          rmSync(isoDir, { recursive: true, force: true });
        }

        const base = join(root, outDir, "b3");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const rsRel = `${outDir}/b3/lib.rs`;
        writeFileSync(join(root, rsRel), validAddRust, "utf8");

        const forbiddenSyntax = [
          'import ArithKernel\nimport proofseam.arith\nnotation3 "foo" => True\n',
          "import ArithKernel\nimport proofseam.arith\nbinder_predicate x => True\n",
          "import ArithKernel\nimport proofseam.arith\nlocal attribute [simp] Nat.add_comm\n",
          "import ArithKernel\nimport proofseam.arith\nscoped attribute [simp] Nat.add_comm\n",
          "import ArithKernel\nimport proofseam.arith\ndeclare_syntax_cat evil\n",
        ];
        for (const [idx, src] of forbiddenSyntax.entries()) {
          const pRel = `${outDir}/b3/syn_${String(idx)}.lean`;
          writeFileSync(join(root, pRel), src, "utf8");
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

        const forbiddenImports = [
          "import Mathlib\nimport ArithKernel\nimport proofseam.arith\n",
          "import Mathlib.Tactic\nimport ArithKernel\nimport proofseam.arith\n",
          "import ArithKernel import Mathlib\nimport proofseam.arith\n",
          "import all ArithKernel\nimport proofseam.arith\n",
          "module\npublic import Mathlib\n",
          "import\n  Mathlib\n",
          "import ArithKernel.Extra\nimport proofseam.arith\n",
          "import Batteries\n",
        ];
        for (const [idx, src] of forbiddenImports.entries()) {
          const pRel = `${outDir}/b3/imp_${String(idx)}.lean`;
          writeFileSync(join(root, pRel), src, "utf8");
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
            "Forbidden Lean import in proof"
          );
        }

        const bReq = addReq(rsRel, proofRel);
        for (const badMod of ["ExpectedRun", "expected_run"]) {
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
        assert.include(
          failMsg(
            yield* Effect.exit(
              realizeNoStdRust({
                config: cfg,
                request: {
                  ...bReq,
                  manifest: { ...bReq.manifest, crateName: "expected_run" },
                },
              })
            )
          ),
          "Reserved crateName rejected"
        );
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "b3"), { recursive: true, force: true })
          )
        )
      )
  );

  it.effect(
    "B3 positive: accepts explicit import Aeneas in valid saturating_sub equivalence proof",
    () =>
      Effect.gen(function* () {
        const satRsRel = `${outDir}/b3_sat/lib.rs`;
        const satProofRel = `${outDir}/b3_sat/sat-aeneas.lean`;
        rmSync(join(root, outDir, "b3_sat"), { recursive: true, force: true });
        mkdirSync(join(root, outDir, "b3_sat"), { recursive: true });
        writeFileSync(join(root, satRsRel), validSatSubRust, "utf8");
        writeFileSync(
          join(root, satProofRel),
          "import SatKernel\nimport proofseam.arith\nimport Aeneas\nopen Aeneas.Std\ntheorem saturating_sub_u64_equiv (a b : U64) : sat_kernel.saturating_sub_u64 a b = Result.ok ⟨BitVec.ofNat 64 (Proofseam.Arith.saturatingSub a.val b.val)⟩ := rfl\n",
          "utf8"
        );
        const verified = yield* verifyRustSourceAgainstSpec({
          config: cfg,
          request: satReq(satRsRel, satProofRel),
          rustRelativePath: satRsRel,
        });
        assert.strictEqual(verified._tag, "Verified");
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "b3_sat"), {
              recursive: true,
              force: true,
            })
          )
        )
      )
  );

  it.effect(
    "B4: blocks fake kernel/spec proofs without required imports, prelude/module headers, and EquivProof-owned theorem constants",
    () =>
      Effect.gen(function* () {
        const base = join(root, outDir, "b4");
        rmSync(base, { recursive: true, force: true });
        mkdirSync(base, { recursive: true });
        const rsRel = `${outDir}/b4/lib.rs`;
        writeFileSync(join(root, rsRel), validAddRust, "utf8");

        const fakeKernelRel = `${outDir}/b4/fake_kernel.lean`;
        writeFileSync(
          join(root, fakeKernelRel),
          "import proofseam.arith\nimport Aeneas\nopen Aeneas.Std\ndef arith_kernel.checked_add_u64 (a b : U64) : Result (Option U64) := Result.ok ((Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 a.val b.val).map (fun n => ⟨BitVec.ofNat 64 n⟩))\ntheorem checked_add_u64_equiv (a b : U64) : arith_kernel.checked_add_u64 a b = Result.ok ((Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 a.val b.val).map (fun n => ⟨BitVec.ofNat 64 n⟩)) := rfl\n",
          "utf8"
        );
        assert.include(
          failMsg(
            yield* Effect.exit(
              verifyRustSourceAgainstSpec({
                config: cfg,
                request: addReq(rsRel, fakeKernelRel),
                rustRelativePath: rsRel,
              })
            )
          ),
          "Missing required Lean import in proof"
        );

        const fakeSpecRel = `${outDir}/b4/fake_spec.lean`;
        writeFileSync(
          join(root, fakeSpecRel),
          "import ArithKernel\nopen Aeneas.Std\ndef Proofseam.Arith.maxU64 : Nat := 0\ndef Proofseam.Arith.checkedAdd (_ a b : Nat) : Option Nat := none\ntheorem checked_add_u64_equiv (a b : U64) : arith_kernel.checked_add_u64 a b = Result.ok ((Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 a.val b.val).map (fun n => ⟨BitVec.ofNat 64 n⟩)) := by rfl\n",
          "utf8"
        );
        assert.include(
          failMsg(
            yield* Effect.exit(
              verifyRustSourceAgainstSpec({
                config: cfg,
                request: addReq(rsRel, fakeSpecRel),
                rustRelativePath: rsRel,
              })
            )
          ),
          "Missing required Lean import in proof"
        );

        for (const [idx, hdr] of [
          "prelude\nimport ArithKernel\nimport proofseam.arith\n",
          "module\nimport ArithKernel\nimport proofseam.arith\n",
          "import ArithKernel\nprelude\nimport proofseam.arith\n",
          "import ArithKernel\npublic import proofseam.arith\n",
        ].entries()) {
          const hdrRel = `${outDir}/b4/hdr_${String(idx)}.lean`;
          writeFileSync(join(root, hdrRel), hdr, "utf8");
          assert.include(
            failMsg(
              yield* Effect.exit(
                verifyRustSourceAgainstSpec({
                  config: cfg,
                  request: addReq(rsRel, hdrRel),
                  rustRelativePath: rsRel,
                })
              )
            ),
            "prelude/module header rejected"
          );
        }

        const localDefRel = `${outDir}/b4/local_def.lean`;
        writeFileSync(
          join(root, localDefRel),
          "import ArithKernel\nimport proofseam.arith\nopen Aeneas.Std\ndef localVal (x : U64) : Nat := x.val\ntheorem checked_add_u64_equiv (a b : U64) : arith_kernel.checked_add_u64 a b = Result.ok ((Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 (localVal a) (localVal b)).map (fun n => ⟨BitVec.ofNat 64 n⟩)) := by\n  unfold localVal\n  unfold arith_kernel.checked_add_u64 Proofseam.Arith.checkedAdd Proofseam.Arith.maxU64 Proofseam.Arith.maxUint\n  have hspec := core.num.checked_add_UScalar_bv_spec a b\n  cases h : core.num.checked_add_UScalar a b with\n  | none =>\n    rw [h] at hspec\n    simp only [UScalar.max, UScalarTy.numBits] at hspec\n    simp [U64.checked_add, h]\n    omega\n  | some r =>\n    rw [h] at hspec\n    simp only [UScalar.max, UScalarTy.numBits] at hspec\n    have hbv : r = ⟨BitVec.ofNat 64 (a.val + b.val)⟩ := by\n      cases r with\n      | mk bv =>\n        congr 1\n        apply BitVec.eq_of_toNat_eq\n        have h1 : a.val + b.val < 2 ^ 64 := by omega\n        have h2 : bv.toNat = a.val + b.val := hspec.2.1\n        change bv.toNat = (a.val + b.val) % 2 ^ 64\n        rw [Nat.mod_eq_of_lt h1]\n        exact h2\n    simp [U64.checked_add, h, hbv]\n    omega\n",
          "utf8"
        );
        const localAudit = yield* verifyRustSourceAgainstSpec({
          config: cfg,
          request: addReq(rsRel, localDefRel),
          rustRelativePath: rsRel,
        });
        assert.strictEqual(localAudit._tag, "Rejected");
        if (localAudit._tag === "Rejected")
          assert.include(localAudit.reason, "Theorem kernel audit failed:");
      }).pipe(
        Effect.ensuring(
          Effect.sync(() =>
            rmSync(join(root, outDir, "b4"), { recursive: true, force: true })
          )
        )
      )
  );

  it.effect(
    "B4 defense-in-depth: AuditRun independently rejects fake kernel/spec collisions, EquivProof constants, and foreign crate/spec constants",
    () =>
      Effect.sync(() => {
        const leanBin = join(homedir(), ".elan", "bin", "lean");
        const script = renderRustAuditScript({
          nonce: "b4audit1",
          aeneasModuleName: "ArithKernel",
          crateName: "arith_kernel",
          thms: [{ op: "checkedAddU64", name: "checked_add_u64_equiv" }],
          allowedAxioms: ["propext", "Classical.choice", "Quot.sound"],
        });
        const dir = mkdtempSync(join(tmpdir(), "ps-b4-aud-"));
        try {
          mkdirSync(join(dir, "proofseam"), { recursive: true });
          const kFile = join(dir, "ArithKernel.lean");
          const aFile = join(dir, "proofseam", "arith.lean");
          const eFile = join(dir, "EquivProof.lean");
          const auxFile = join(dir, "AuxMod.lean");
          const audFile = join(dir, "AuditRun.lean");
          writeFileSync(
            kFile,
            "def arith_kernel.checked_add_u64 (a b : Nat) : Nat := a + b\n",
            "utf8"
          );
          writeFileSync(
            aFile,
            "def Proofseam.Arith.checkedAdd (a b : Nat) : Nat := a + b\n",
            "utf8"
          );
          writeFileSync(audFile, script, "utf8");
          const env = {
            ...process.env,
            ELAN_TOOLCHAIN: "leanprover/lean4:v4.36.0",
            LEAN_PATH: dir,
          };
          const compile = (src: string, out: string) => {
            const comp = spawnSync(leanBin, ["-R", dir, "-o", out, src], {
              cwd: dir,
              env,
              encoding: "utf8",
            });
            assert.strictEqual(comp.status, 0);
          };
          compile(kFile, join(dir, "ArithKernel.olean"));
          compile(aFile, join(dir, "proofseam", "arith.olean"));

          const runCase = (equivSrc: string, auxSrc?: string) => {
            if (auxSrc !== undefined) {
              writeFileSync(auxFile, auxSrc, "utf8");
              compile(auxFile, join(dir, "AuxMod.olean"));
            }
            writeFileSync(eFile, equivSrc, "utf8");
            compile(eFile, join(dir, "EquivProof.olean"));
            const res = spawnSync(leanBin, [audFile], {
              cwd: dir,
              env,
              encoding: "utf8",
            });
            return { status: res.status, out: `${res.stderr}\n${res.stdout}` };
          };

          const fakeK = runCase(
            "import proofseam.arith\ndef arith_kernel.checked_add_u64 (a b : Nat) : Nat := a + b\ntheorem checked_add_u64_equiv (a b : Nat) : arith_kernel.checked_add_u64 a b = Proofseam.Arith.checkedAdd a b := rfl\n"
          );
          assert.notStrictEqual(fakeK.status, 0);
          assert.include(fakeK.out, "arith_kernel.checked_add_u64");

          const fakeS = runCase(
            "import ArithKernel\ndef Proofseam.Arith.checkedAdd (a b : Nat) : Nat := a + b\ntheorem checked_add_u64_equiv (a b : Nat) : arith_kernel.checked_add_u64 a b = Proofseam.Arith.checkedAdd a b := rfl\n"
          );
          assert.notStrictEqual(fakeS.status, 0);
          assert.include(fakeS.out, "Proofseam.Arith.checkedAdd");

          const equivConst = runCase(
            "import ArithKernel\nimport proofseam.arith\ndef localTag : Nat := 0\ntheorem checked_add_u64_equiv : localTag = 0 := rfl\n"
          );
          assert.notStrictEqual(equivConst.status, 0);
          assert.include(
            equivConst.out,
            "theorem type references EquivProof constant localTag"
          );

          const foreignCrate = runCase(
            "import ArithKernel\nimport proofseam.arith\nimport AuxMod\ntheorem checked_add_u64_equiv (a b : Nat) : arith_kernel.fake_op a b = Proofseam.Arith.checkedAdd a b := rfl\n",
            "def arith_kernel.fake_op (a b : Nat) : Nat := a + b\n"
          );
          assert.notStrictEqual(foreignCrate.status, 0);
          assert.include(
            foreignCrate.out,
            "crate constant not defined in ArithKernel: arith_kernel.fake_op"
          );

          const foreignSpec = runCase(
            "import ArithKernel\nimport proofseam.arith\nimport AuxMod\ntheorem checked_add_u64_equiv (a b : Nat) : arith_kernel.checked_add_u64 a b = Proofseam.Arith.fakeSpec a b := rfl\n",
            "def Proofseam.Arith.fakeSpec (a b : Nat) : Nat := a + b\n"
          );
          assert.notStrictEqual(foreignSpec.status, 0);
          assert.include(
            foreignSpec.out,
            "spec constant not defined in proofseam.arith: Proofseam.Arith.fakeSpec"
          );
        } finally {
          rmSync(dir, { recursive: true, force: true });
        }
      })
  );
});
