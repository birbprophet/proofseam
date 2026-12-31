import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import {
  prepareCrateRealization,
  prepareRustSyntax,
  VerifiedToolchainProvenance,
  verifyToolchainProvenance,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { buildWasm, settleWasmResult } from "./rust-crate-exec.ts";
import type { ProbedToolchain } from "./rust-toolchain.ts";

await Effect.runPromise(prepareRustSyntax());

const U32 = { kind: "scalar", scalar: "u32" } as const;
const PROFILES = ["valid", "devFail", "releaseFail", "bothFail"] as const;
type Profile = (typeof PROFILES)[number];

const DEV_FAIL =
  '#[cfg(all(target_arch = "wasm32", debug_assertions))]\nconst _: u8 = false;\n';
const RELEASE_FAIL =
  '#[cfg(all(target_arch = "wasm32", not(debug_assertions)))]\nconst _: u8 = false;\n';

const EXTRA_BY_PROFILE: Readonly<Record<Profile, string>> = {
  valid: "",
  devFail: DEV_FAIL,
  releaseFail: RELEASE_FAIL,
  bothFail: `${DEV_FAIL}${RELEASE_FAIL}`,
};

const FILES = {
  "Cargo.toml":
    '[package]\nname = "wasmprof"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\n',
  "lean/Spec.lean":
    "import Aeneas\n\nnamespace WasmProfSpec\ndef pick (a : Aeneas.Std.U32) : Aeneas.Std.U32 := a\nend WasmProfSpec\n",
  "lean/Proof.lean":
    "import Aeneas\nimport Spec\nimport Wasmprof\n\ntheorem pick_eq : ∀ (a : Aeneas.Std.U32), _root_.wasmprof.pick a = _root_.Aeneas.Std.Result.ok (_root_.WasmProfSpec.pick a : Aeneas.Std.U32) := by\n  intro a\n  simp [wasmprof.pick, WasmProfSpec.pick]\n",
} satisfies Readonly<Record<string, string>>;

const REQUEST = {
  crateManifest: {
    crateRoot: ".",
    crateName: "wasmprof",
    edition: "2024",
    targetFunctions: ["pick"],
    leanBundle: {
      specModulePath: "lean/Spec.lean",
      specModuleName: "Spec",
      theoremName: "pick_eq",
      proofModulePath: "lean/Proof.lean",
      proofModuleName: "Proof",
    },
  },
  signatures: [
    {
      rustPath: "pick",
      leanName: "WasmProfSpec.pick",
      params: [{ name: "a", type: U32 }],
      returnType: U32,
    },
  ],
  vectors: [],
  vectorPolicy: "none",
  aeneasModuleName: "Wasmprof",
  checkWasm: true,
};

const SHIM = (logFile: string) => `#!/bin/sh
cmd="$1"
shift
printf '%s %s\\n' "$cmd" "$*" >> '${logFile}'
rel=0
lib=0
tgt=""
man=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --release) rel=1; shift ;;
    --lib) lib=1; shift ;;
    --target) tgt="$2"; shift 2 ;;
    --manifest-path) man="$2"; shift 2 ;;
    *) shift ;;
  esac
done
[ "$lib" -eq 1 ] && [ "$tgt" = "wasm32-unknown-unknown" ] && [ -n "$man" ] || exit 2
if [ "$cmd" = "check" ]; then
  [ "$rel" -eq 0 ] || { echo "unexpected release check" >&2; exit 2; }
  src="$(dirname "$man")/src/lib.rs"
  if grep -Fq 'all(target_arch = "wasm32", debug_assertions)' "$src"; then
    echo "error[E0308]: mismatched types" >&2
    exit 101
  fi
  exit 0
fi
if [ "$cmd" = "build" ]; then
  [ "$rel" -eq 1 ] || { echo "expected release build" >&2; exit 2; }
  dep="$(sed -n 's/.*path = "\\([^"]*\\)".*/\\1/p' "$man" | head -n 1)"
  src="$dep/src/lib.rs"
  if grep -Fq 'all(target_arch = "wasm32", not(debug_assertions))' "$src"; then
    echo "error[E0308]: mismatched types" >&2
    exit 101
  fi
  out="$CARGO_TARGET_DIR/wasm32-unknown-unknown/release"
  mkdir -p "$out"
  printf '\\000asm\\001\\000\\000\\000' > "$out/wasm_harness.wasm"
  exit 0
fi
exit 2
`;

const decodeVerified = Schema.decodeUnknownSync(VerifiedToolchainProvenance);

const fakeToolchain = (cargo: string): ProbedToolchain => ({
  lean: cargo,
  kernelVersion: "leanchecker:fake",
  checker: cargo,
  cargo,
  charon: cargo,
  aeneas: cargo,
  leanPaths: [],
  provenance: decodeVerified(
    verifyToolchainProvenance({
      leanCommit: "611c117bfaf7",
      kernelVersion: "leanchecker:fake",
      cargoVersion: "1.98.0",
      charonVersion: "0.1.328",
      charonCommit: Str.repeat(40)("a"),
      aeneasVersion: "0.1.0",
    })
  ),
});

const EXTRA_EXPORT_ABI: C.WasmAbiSpec = {
  schemaVersion: C.WASM_ABI_SCHEMA_VERSION,
  imports: [],
  exports: [{ name: "missing", type: { _tag: "memory" } }],
};

const shimBase = () => {
  const runner = process.env["RUNNER_TEMP"];
  if (
    runner !== undefined &&
    runner !== "" &&
    runner !== "/tmp" &&
    !Str.startsWith("/tmp/")(runner)
  )
    return runner;
  const sys = os.tmpdir();
  return (sys === "/tmp" || Str.startsWith("/tmp/")(sys)) &&
    fs.existsSync("/var/tmp")
    ? "/var/tmp"
    : sys;
};

it.effect(
  "buildWasm enforces dev-profile wasm32 cargo check and propagates CRATE_WASM_CHECK_FAILED",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const abiKinds = ["absent", "mismatch"] as const;
        const pairs = Arr.flatMap(PROFILES, (profile) =>
          Arr.map(abiKinds, (abiKind) => ({ profile, abiKind }))
        );
        const expectedPairs = Arr.map(
          pairs,
          ({ profile, abiKind }) => `${profile}:${abiKind}`
        );
        assert.strictEqual(expectedPairs.length, 8);
        const results = yield* Effect.forEach(
          pairs,
          ({ profile, abiKind }) =>
            Effect.acquireUseRelease(
              Effect.sync(() => {
                const root = fs.realpathSync(
                  fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-wasmprof-"))
                );
                const shimDir = fs.realpathSync(
                  fs.mkdtempSync(path.join(shimBase(), "proofseam-wasmshim-"))
                );
                const ws = path.join(root, "ws");
                const stage = path.join(root, "stage");
                const cargoHome = path.join(root, "cargo-home");
                const logFile = path.join(root, "cargo.log");
                const cargo = path.join(shimDir, "cargo-shim");
                fs.mkdirSync(stage, { recursive: true });
                fs.mkdirSync(cargoHome, { recursive: true });
                fs.writeFileSync(logFile, "");
                for (const [rel, text] of Rec.toEntries(FILES)) {
                  const file = path.join(ws, rel);
                  fs.mkdirSync(path.dirname(file), { recursive: true });
                  fs.writeFileSync(file, text);
                }
                const lib = path.join(ws, "src", "lib.rs");
                fs.mkdirSync(path.dirname(lib), { recursive: true });
                fs.writeFileSync(
                  lib,
                  `#![no_std]\n#![forbid(unsafe_code)]\n\npub fn pick(a: u32) -> u32 { a }\n${EXTRA_BY_PROFILE[profile]}`
                );
                fs.writeFileSync(cargo, SHIM(logFile), { mode: 0o755 });
                return { root, shimDir, ws, stage, cargoHome, logFile, cargo };
              }),
              ({ ws, stage, cargoHome, logFile, cargo }) =>
                Effect.gen(function* () {
                  const prep = prepareCrateRealization({
                    workspaceRoot: ws,
                    request: REQUEST,
                  });
                  assert(prep._tag === "Ok", JSON.stringify(prep));
                  const wr = yield* buildWasm({
                    p: prep.data,
                    t: fakeToolchain(cargo),
                    stage,
                    ws,
                    crateDir: ws,
                    ch: cargoHome,
                  });
                  const calls = Arr.filter(
                    Str.split("\n")(fs.readFileSync(logFile, "utf8")),
                    (l) => l.length > 0
                  );
                  const settled = settleWasmResult({
                    wr,
                    wasmAbi:
                      abiKind === "absent" ? undefined : EXTRA_EXPORT_ABI,
                    base: { coverage: prep.data.coverage },
                    deadCodeDiags: prep.data.deadCodeDiags,
                  });
                  return [
                    `${profile}:${abiKind}`,
                    { ws, wr, calls, settled },
                  ] as const;
                }),
              ({ root, shimDir }) =>
                Effect.sync(() => {
                  fs.rmSync(root, { recursive: true, force: true });
                  fs.rmSync(shimDir, { recursive: true, force: true });
                })
            ),
          { concurrency: 4 }
        );
        const byPair = new Map(results);
        const completed = new Set<string>();
        const verdict = yield* exhaustive({
          axes: {
            profile: PROFILES,
            abiKind: abiKinds,
          },
          prop: ({ profile, abiKind }) =>
            Effect.sync(() => {
              const key = `${profile}:${abiKind}` as const;
              const entry = byPair.get(key);
              assert.isDefined(entry, key);
              const { ws, wr, calls, settled } = entry;
              assert.isTrue(calls.length >= 1, profile);
              assert.isTrue(
                Str.startsWith("check ")(calls[0] ?? "") &&
                  !Str.includes("--release")(calls[0] ?? "") &&
                  Str.includes(path.join(ws, "Cargo.toml"))(calls[0] ?? ""),
                JSON.stringify(calls)
              );
              if (profile === "valid") {
                assert.isTrue(Result.isSuccess(wr), JSON.stringify(wr));
                assert.strictEqual(calls.length, 2, JSON.stringify(calls));
                assert.isTrue(
                  Str.startsWith("build ")(calls[1] ?? "") &&
                    Str.includes("--release")(calls[1] ?? "") &&
                    Str.includes("wasm_harness")(calls[1] ?? ""),
                  JSON.stringify(calls)
                );
                if (abiKind === "absent") {
                  assert.isUndefined(settled);
                } else {
                  assert.strictEqual(settled?._tag, "Rejected");
                  if (settled?._tag === "Rejected") {
                    assert.strictEqual(settled.stage, "wasm");
                    assert.isTrue(
                      Str.includes("ABI closure failed")(settled.reason)
                    );
                  }
                }
              } else {
                assert.isTrue(Result.isFailure(wr), JSON.stringify(wr));
                assert.strictEqual(
                  calls.length,
                  profile === "releaseFail" ? 2 : 1,
                  JSON.stringify(calls)
                );
                assert.strictEqual(settled?._tag, "Rejected");
                if (settled?._tag === "Rejected") {
                  assert.strictEqual(settled.stage, "wasm");
                  assert.isTrue(
                    Arr.some(
                      settled.diagnostics,
                      (d) => d.code === "CRATE_WASM_CHECK_FAILED"
                    ),
                    JSON.stringify(settled.diagnostics)
                  );
                }
              }
              completed.add(key);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...completed], expectedPairs);
      })
    ),
  30_000
);
