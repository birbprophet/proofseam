import {
  chmodSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { expect, it } from "@effect/vitest";
import { makeTape } from "@milkenjoyer/formal/mbt";
import {
  auditLeanProofRoot,
  buildBoundaryArithVectors,
  checkWasmAbi,
  DEFAULT_ALLOWED_AXIOMS,
  maxForWidth,
  runLeanRustArithDiff,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/String";

const repoRoot = fileURLToPath(new URL("../../../../", import.meta.url));
const leanRoot = join(repoRoot, "lean");
const leanToolchain = S.trim(
  readFileSync(join(leanRoot, "lean-toolchain"), "utf8")
);

const encodeUleb128 = (value: number): ReadonlyArray<number> => {
  const bytes: Array<number> = [];
  let v = value >>> 0;
  do {
    let b = v & 0x7f;
    v >>>= 7;
    if (v !== 0) b |= 0x80;
    bytes.push(b);
  } while (v !== 0);
  return bytes;
};

const encodeSleb128 = (value: bigint): ReadonlyArray<number> => {
  const bytes: Array<number> = [];
  let v = value;
  for (;;) {
    const b = Number(v & 0x7fn);
    v >>= 7n;
    const done =
      (v === 0n && (b & 0x40) === 0) || (v === -1n && (b & 0x40) !== 0);
    bytes.push(done ? b : b | 0x80);
    if (done) break;
  }
  return bytes;
};

const wasmSection = (
  id: number,
  body: ReadonlyArray<number>
): ReadonlyArray<number> => [id, ...encodeUleb128(body.length), ...body];

const wasmString = (s: string): ReadonlyArray<number> => {
  const buf = Buffer.from(s, "utf8");
  return [...encodeUleb128(buf.length), ...buf];
};

const wasmBody = (code: ReadonlyArray<number>): ReadonlyArray<number> => [
  ...encodeUleb128(code.length + 2),
  0x00,
  ...code,
  0x0b,
];

const buildBpsWasmModule = (): Uint8Array => {
  const scale = encodeSleb128(10_000n);
  const half = encodeSleb128(5_000n);
  const ceilingAdj = encodeSleb128(9_999n);
  const typeSection = wasmSection(
    1,
    [0x01, 0x60, 0x02, 0x7e, 0x7e, 0x01, 0x7e]
  );
  const funcSection = wasmSection(3, [0x03, 0x00, 0x00, 0x00]);
  const exportSection = wasmSection(7, [
    0x03,
    ...wasmString("bps_floor"),
    0x00,
    0x00,
    ...wasmString("bps_round"),
    0x00,
    0x01,
    ...wasmString("bps_ceil"),
    0x00,
    0x02,
  ]);
  const floorCode = [0x20, 0x00, 0x20, 0x01, 0x7e, 0x42, ...scale, 0x80];
  const roundCode = [
    0x20,
    0x00,
    0x20,
    0x01,
    0x7e,
    0x42,
    ...half,
    0x7c,
    0x42,
    ...scale,
    0x80,
  ];
  const ceilCode = [
    0x20,
    0x00,
    0x20,
    0x01,
    0x7e,
    0x42,
    ...ceilingAdj,
    0x7c,
    0x42,
    ...scale,
    0x80,
  ];
  const codeSection = wasmSection(10, [
    0x03,
    ...wasmBody(floorCode),
    ...wasmBody(roundCode),
    ...wasmBody(ceilCode),
  ]);
  return Uint8Array.from([
    0x00,
    0x61,
    0x73,
    0x6d,
    0x01,
    0x00,
    0x00,
    0x00,
    ...typeSection,
    ...funcSection,
    ...exportSection,
    ...codeSection,
  ]);
};

it.effect(
  "executes native Lean 4 <-> Rust differential arithmetic and catches Nat vs saturating u64 overflow divergence",
  () =>
    E.gen(function* () {
      const boundedVectors = buildBoundaryArithVectors({
        ops: [
          "add",
          "sub",
          "mul",
          "div",
          "ceil_div",
          "bps_floor",
          "bps_ceil",
          "bps_round",
        ],
        modes: ["wrap", "sat", "chk", "panic"],
        widths: [2, 64],
        randomCount: 16,
        seed: 0x664_1234n,
      });
      const boundedReport = yield* runLeanRustArithDiff({
        repoRoot,
        vectors: boundedVectors,
        leanSemantic: "bounded",
      });
      expect(boundedReport.error).toBeUndefined();
      expect(boundedReport.ok).toBe(true);
      expect(boundedReport.mismatches).toStrictEqual([]);
      expect(boundedReport.overflowDivergences).toBe(0);
      expect(boundedReport.matchedVectors).toBe(boundedVectors.length);

      const max64 = maxForWidth(64);
      const overflowVectors = [
        {
          op: "add" as const,
          mode: "sat" as const,
          width: 64 as const,
          a: String(max64),
          b: "1",
        },
        {
          op: "add" as const,
          mode: "wrap" as const,
          width: 64 as const,
          a: String(max64),
          b: "1",
        },
        {
          op: "add" as const,
          mode: "chk" as const,
          width: 64 as const,
          a: String(max64),
          b: "1",
        },
        {
          op: "add" as const,
          mode: "panic" as const,
          width: 64 as const,
          a: String(max64),
          b: "1",
        },
        {
          op: "mul" as const,
          mode: "sat" as const,
          width: 64 as const,
          a: String(max64),
          b: "2",
        },
        {
          op: "mul" as const,
          mode: "chk" as const,
          width: 64 as const,
          a: String(max64),
          b: "2",
        },
      ];
      const natDivergence = yield* runLeanRustArithDiff({
        repoRoot,
        vectors: overflowVectors,
        leanSemantic: "unbounded-nat",
      });
      expect(natDivergence.ok).toBe(false);
      expect(natDivergence.overflowDivergences).toBe(overflowVectors.length);
      expect(natDivergence.mismatches[0]).toMatchObject({
        kind: "overflow-nat-vs-u64",
        leanValue: String(max64 + 1n),
        rustValue: String(max64),
      });

      const bpsVectors = buildBoundaryArithVectors({
        ops: ["bps_floor"],
        modes: ["chk"],
        widths: [64],
        randomCount: 24,
        seed: 0x664_5678n,
      }).filter((v) => BigInt(v.a) * BigInt(v.b) <= max64 * 10_000n - 10_000n);
      const exactCross = yield* runLeanRustArithDiff({
        repoRoot,
        vectors: bpsVectors,
        leanSemantic: "bounded",
        leanOpOverride: "bps_ceil",
        toleranceUnits: 0,
      });
      expect(exactCross.ok).toBe(false);
      const tol1Cross = yield* runLeanRustArithDiff({
        repoRoot,
        vectors: bpsVectors,
        leanSemantic: "bounded",
        leanOpOverride: "bps_ceil",
        toleranceUnits: 1,
      });
      expect(tol1Cross.ok).toBe(true);
      expect(tol1Cross.matchedVectors).toBe(bpsVectors.length);

      const fakeTmp = mkdtempSync(join(tmpdir(), "ps-cargo-json-diff-"));
      try {
        const customBinDir = join(
          fakeTmp,
          "target",
          "x86_64-custom",
          "debug",
          "examples"
        );
        mkdirSync(customBinDir, { recursive: true });
        const customExe = join(customBinDir, "arith_eval");
        writeFileSync(customExe, "#!/bin/sh\nprintf '4\\n'\n");
        chmodSync(customExe, 0o755);
        const artifactLine = JSON.stringify({
          reason: "compiler-artifact",
          target: { name: "arith_eval", kind: ["example"] },
          executable: customExe,
        });
        const doneLine = JSON.stringify({
          reason: "build-finished",
          success: true,
        });
        const fakeCargo = join(fakeTmp, "fake-cargo");
        writeFileSync(
          fakeCargo,
          `#!/bin/sh
case " $* " in
  *" --message-format=json "*)
    printf '%s\\n%s\\n' '${artifactLine}' '${doneLine}'
    ;;
  *)
    echo "missing --message-format=json" >&2
    exit 1
    ;;
esac
`
        );
        chmodSync(fakeCargo, 0o755);
        const customTripleRep = yield* runLeanRustArithDiff({
          repoRoot,
          vectors: [
            {
              op: "add",
              mode: "sat",
              width: 2,
              a: "1",
              b: "2",
            },
          ],
          leanSemantic: "bounded",
          toleranceUnits: 1,
          cargoBin: fakeCargo,
        });
        expect(customTripleRep.ok).toBe(false);
        expect(customTripleRep.error).toBeUndefined();
        expect(customTripleRep.overflowDivergences).toBe(1);
        expect(customTripleRep.mismatches[0]).toMatchObject({
          kind: "overflow-nat-vs-u64",
          leanValue: "3",
          rustValue: "4",
        });

        const emptyCargo = join(fakeTmp, "empty-cargo");
        writeFileSync(emptyCargo, `#!/bin/sh\nprintf '%s\\n' '${doneLine}'\n`);
        chmodSync(emptyCargo, 0o755);
        const missingArtRep = yield* runLeanRustArithDiff({
          repoRoot,
          vectors: [
            {
              op: "add",
              mode: "sat",
              width: 2,
              a: "1",
              b: "2",
            },
          ],
          leanSemantic: "bounded",
          cargoBin: emptyCargo,
        });
        expect(missingArtRep.ok).toBe(false);
        expect(missingArtRep.error).toContain(
          "Expected exactly 1 Cargo example artifact"
        );
      } finally {
        rmSync(fakeTmp, { recursive: true, force: true });
      }
    }),
  60_000
);

it.effect(
  "verifies 4-way Rust <-> Lean <-> WASM <-> TypeScript ±1-unit fixed-point tolerance seam",
  () =>
    E.gen(function* () {
      const wasmBytes = buildBpsWasmModule();
      const abi = checkWasmAbi({ bytes: wasmBytes });
      expect(abi.accepted).toBe(true);
      const instantiated = yield* E.promise(() =>
        WebAssembly.instantiate(wasmBytes)
      );
      const isWasmBinOp = (
        v: unknown
      ): v is (a: bigint, b: bigint) => unknown => typeof v === "function";
      const callWasm = (name: string, a: bigint, b: bigint): bigint => {
        const fn = instantiated.instance.exports[name];
        expect(isWasmBinOp(fn), name).toBe(true);
        const out = isWasmBinOp(fn) ? fn(a, b) : 0n;
        expect(typeof out, name).toBe("bigint");
        return typeof out === "bigint" ? BigInt.asUintN(64, out) : 0n;
      };
      const tape = makeTape({ seed: 6640 });
      const pairs: Array<readonly [bigint, bigint]> = [
        [0n, 0n],
        [1n, 1n],
        [999n, 4_999n],
        [999n, 5_000n],
        [1_000n, 2_500n],
        [123_456n, 3_333n],
        [999_999_999n, 9_999n],
      ];
      for (let i = 0; i < 32; i += 1) {
        const a = BigInt((tape.next() >>> 0) % 100_000_000);
        const b = BigInt((tape.next() >>> 0) % 10_001);
        pairs.push([a, b]);
      }
      const rustLeanFloor = yield* runLeanRustArithDiff({
        repoRoot,
        vectors: A.map(pairs, ([a, b]) => ({
          op: "bps_floor" as const,
          mode: "chk" as const,
          width: 64 as const,
          a: String(a),
          b: String(b),
        })),
        leanSemantic: "bounded",
      });
      expect(rustLeanFloor.ok).toBe(true);
      const rustLeanRound = yield* runLeanRustArithDiff({
        repoRoot,
        vectors: A.map(pairs, ([a, b]) => ({
          op: "bps_round" as const,
          mode: "chk" as const,
          width: 64 as const,
          a: String(a),
          b: String(b),
        })),
        leanSemantic: "bounded",
      });
      expect(rustLeanRound.ok).toBe(true);
      const rustLeanCeil = yield* runLeanRustArithDiff({
        repoRoot,
        vectors: A.map(pairs, ([a, b]) => ({
          op: "bps_ceil" as const,
          mode: "chk" as const,
          width: 64 as const,
          a: String(a),
          b: String(b),
        })),
        leanSemantic: "bounded",
      });
      expect(rustLeanCeil.ok).toBe(true);

      const tsFloor = (a: bigint, b: bigint) => (a * b) / 10_000n;
      const tsRound = (a: bigint, b: bigint) => (a * b + 5_000n) / 10_000n;
      const tsCeil = (a: bigint, b: bigint) => (a * b + 9_999n) / 10_000n;
      for (const [a, b] of pairs) {
        const wf = callWasm("bps_floor", a, b);
        const wr = callWasm("bps_round", a, b);
        const wc = callWasm("bps_ceil", a, b);
        expect(wf).toBe(tsFloor(a, b));
        expect(wr).toBe(tsRound(a, b));
        expect(wc).toBe(tsCeil(a, b));
        expect(wc - wf <= 1n && wc >= wf).toBe(true);
        expect(wr - wf <= 1n && wr >= wf).toBe(true);
        expect(wc - wr <= 1n && wc >= wr).toBe(true);
      }
    }),
  60_000
);

it.effect(
  "audits live Lean 4 proof roots with lake --wfail build, #print axioms allowlist, zero-sorry, and Aeneas imports",
  () =>
    E.gen(function* () {
      const repoAudit = yield* auditLeanProofRoot({
        rootDir: leanRoot,
        buildTargets: ["proofseam.arith"],
        imports: ["proofseam.arith"],
        theorems: [
          "Proofseam.Arith.withinTolerance_refl",
          "Proofseam.Arith.ceilDiv_within_one_of_floor",
          "Proofseam.Arith.bpsMulFloor_within_one_of_ceil",
          "Proofseam.Arith.bpsMulFloor_within_one_of_round",
          "Proofseam.Arith.bpsMulRound_within_one_of_ceil",
          "Proofseam.Arith.saturatingAdd_diverges_from_nat",
        ],
      });
      expect(repoAudit.error).toBeUndefined();
      expect(repoAudit.ok).toBe(true);
      expect(repoAudit.buildArgs).toStrictEqual([
        "--wfail",
        "build",
        "proofseam.arith",
      ]);
      expect(repoAudit.theoremAxioms[0]).toStrictEqual({
        theorem: "Proofseam.Arith.withinTolerance_refl",
        axioms: [],
      });
      for (const entry of repoAudit.theoremAxioms)
        for (const ax of entry.axioms)
          expect(DEFAULT_ALLOWED_AXIOMS).toContain(ax);

      const disallowedAudit = yield* auditLeanProofRoot({
        rootDir: leanRoot,
        buildTargets: ["proofseam.arith"],
        imports: ["proofseam.arith"],
        theorems: ["Proofseam.Arith.bpsMulFloor_within_one_of_ceil"],
        allowedAxioms: [],
      });
      expect(disallowedAudit.ok).toBe(false);
      expect(disallowedAudit.errorCode).toBe("disallowed-axiom");

      const tmp = mkdtempSync(join(tmpdir(), "ps-aeneas-root-"));
      try {
        const lakefile = `name = "aeneas_root"
defaultTargets = ["Proof"]
[[lean_lib]]
name = "Aeneas"
[[lean_lib]]
name = "Proof"
`;
        const writeRoot = (
          dir: string,
          proofSrc: string,
          aeneasStd: string
        ) => {
          mkdirSync(join(dir, "Aeneas"), { recursive: true });
          writeFileSync(join(dir, "lean-toolchain"), `${leanToolchain}\n`);
          writeFileSync(join(dir, "lakefile.toml"), lakefile);
          writeFileSync(join(dir, "Aeneas.lean"), "import Aeneas.Std\n");
          writeFileSync(join(dir, "Aeneas", "Std.lean"), aeneasStd);
          writeFileSync(join(dir, "Proof.lean"), proofSrc);
        };

        const cleanDir = join(tmp, "clean");
        writeRoot(
          cleanDir,
          `import Aeneas.Std
theorem bps_tol (a b : Nat) :
    Int.natAbs (((Aeneas.Std.bpsFloor a b : Nat) : Int) - ((Aeneas.Std.bpsCeil a b : Nat) : Int)) ≤ 1 := by
  unfold Aeneas.Std.bpsFloor Aeneas.Std.bpsCeil
  have h1 : (a * b) / 10000 ≤ (a * b + 9999) / 10000 := Nat.div_le_div_right (by omega)
  have h2 : (a * b + 9999) / 10000 ≤ (a * b + 10000) / 10000 := Nat.div_le_div_right (by omega)
  have h3 : (a * b + 10000) / 10000 = (a * b) / 10000 + 1 := Nat.add_div_right (a * b) (by decide)
  omega
`,
          `namespace Aeneas.Std
def bpsFloor (a b : Nat) : Nat := (a * b) / 10000
def bpsCeil (a b : Nat) : Nat := (a * b + 9999) / 10000
end Aeneas.Std
`
        );
        const cleanAudit = yield* auditLeanProofRoot({
          rootDir: cleanDir,
          buildTargets: ["Proof"],
          imports: ["Proof"],
          theorems: ["bps_tol"],
        });
        expect(cleanAudit.error).toBeUndefined();
        expect(cleanAudit.ok).toBe(true);
        expect(cleanAudit.aeneasImports).toStrictEqual(["Aeneas.Std"]);

        const warnDir = join(tmp, "warn");
        writeRoot(
          warnDir,
          `import Aeneas.Std
theorem unused_arg (unused : Nat) : True := trivial
`,
          "namespace Aeneas.Std\nend Aeneas.Std\n"
        );
        const warnAudit = yield* auditLeanProofRoot({
          rootDir: warnDir,
          buildTargets: ["Proof"],
          imports: ["Proof"],
          theorems: ["unused_arg"],
        });
        expect(warnAudit.ok).toBe(false);
        expect(warnAudit.errorCode).toBe("lake-build-failed");

        const sorryDir = join(tmp, "sorry");
        writeRoot(
          sorryDir,
          `import Aeneas.Std
theorem hole : False := sorry
`,
          "namespace Aeneas.Std\nend Aeneas.Std\n"
        );
        const sorryAudit = yield* auditLeanProofRoot({
          rootDir: sorryDir,
          buildTargets: ["Proof"],
          imports: ["Proof"],
          theorems: ["hole"],
        });
        expect(sorryAudit.ok).toBe(false);
        expect(sorryAudit.errorCode).toBe("forbidden-token");

        const emptyDir = join(tmp, "empty-local");
        mkdirSync(join(emptyDir, ".lake", "packages", "ext"), {
          recursive: true,
        });
        writeFileSync(join(emptyDir, "lean-toolchain"), `${leanToolchain}\n`);
        writeFileSync(
          join(emptyDir, "lakefile.toml"),
          'name = "empty_local"\n'
        );
        writeFileSync(
          join(emptyDir, ".lake", "packages", "ext", "Ext.lean"),
          "theorem ext_thm : True := trivial\n"
        );
        const emptyAudit = yield* auditLeanProofRoot({
          rootDir: emptyDir,
          imports: ["Init"],
          theorems: ["Nat.add_comm"],
        });
        expect(emptyAudit.ok).toBe(false);
        expect(emptyAudit.errorCode).toBe("empty-proof-root");

        const depDir = join(tmp, "ext-dep");
        mkdirSync(depDir, { recursive: true });
        writeFileSync(join(depDir, "lean-toolchain"), `${leanToolchain}\n`);
        writeFileSync(
          join(depDir, "lakefile.toml"),
          `name = "ext_dep"
defaultTargets = ["ExtDep"]
[[lean_lib]]
name = "ExtDep"
`
        );
        writeFileSync(
          join(depDir, "lake-manifest.json"),
          JSON.stringify({
            version: "1.1.0",
            packagesDir: ".lake/packages",
            packages: [],
            name: "ext_dep",
            lakeDir: ".lake",
          })
        );
        writeFileSync(
          join(depDir, "ExtDep.lean"),
          "theorem ext_dep_thm : True := trivial\n"
        );

        const consumerDir = join(tmp, "dep-consumer");
        mkdirSync(consumerDir, { recursive: true });
        writeFileSync(
          join(consumerDir, "lean-toolchain"),
          `${leanToolchain}\n`
        );
        writeFileSync(
          join(consumerDir, "lakefile.toml"),
          `name = "dep_consumer"
defaultTargets = ["Consumer"]
[[require]]
name = "ext_dep"
path = "../ext-dep"
[[lean_lib]]
name = "Consumer"
`
        );
        writeFileSync(
          join(consumerDir, "Consumer.lean"),
          `import ExtDep
def local_value : Nat := 1
theorem local_ok : True := trivial
`
        );
        const importedDepAudit = yield* auditLeanProofRoot({
          rootDir: consumerDir,
          buildTargets: ["Consumer"],
          imports: ["Consumer"],
          theorems: ["ext_dep_thm"],
        });
        expect(importedDepAudit.ok).toBe(false);
        expect(importedDepAudit.errorCode).toBe("non-local-theorem");

        const stdlibThmAudit = yield* auditLeanProofRoot({
          rootDir: consumerDir,
          buildTargets: ["Consumer"],
          imports: ["Consumer"],
          theorems: ["Nat.add_comm"],
        });
        expect(stdlibThmAudit.ok).toBe(false);
        expect(stdlibThmAudit.errorCode).toBe("non-local-theorem");

        const nonThmAudit = yield* auditLeanProofRoot({
          rootDir: consumerDir,
          buildTargets: ["Consumer"],
          imports: ["Consumer"],
          theorems: ["local_value"],
        });
        expect(nonThmAudit.ok).toBe(false);
        expect(nonThmAudit.errorCode).toBe("not-a-theorem");

        const localOkAudit = yield* auditLeanProofRoot({
          rootDir: consumerDir,
          buildTargets: ["Consumer"],
          imports: ["Consumer"],
          theorems: ["local_ok"],
        });
        expect(localOkAudit.error).toBeUndefined();
        expect(localOkAudit.ok).toBe(true);

        const missingAudit = yield* auditLeanProofRoot({
          rootDir: join(tmp, "does-not-exist"),
          imports: ["Proof"],
          theorems: ["t"],
        });
        expect(missingAudit.ok).toBe(false);
        expect(missingAudit.errorCode).toBe("missing-proof-root");
      } finally {
        rmSync(tmp, { recursive: true, force: true });
      }
    }),
  90_000
);
