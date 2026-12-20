import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, relative, sep } from "node:path";
import { fileURLToPath } from "node:url";

import { describe, expect, it } from "@effect/vitest";
import {
  auditRustFunctionCoverage,
  collectAndValidateRustCrate,
  extractQualifiedRustFunctionNames,
  RustTargetFunction,
  validateRustSource,
} from "@proofseam/realize";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const ROOT = fileURLToPath(new URL("../", import.meta.url));
const RUST_WS = join(ROOT, "rust");
const CORE_CRATE = join(RUST_WS, "proofseam-core");

const BASE_TOML = '[package]\nname = "pilot_matrix"\nedition = "2024"\n';
const CLEAN_LIB =
  "#![no_std]\n#![forbid(unsafe_code)]\npub const fn checked_inc(x: u64) -> Option<u64> {\n    x.checked_add(1)\n}\n";

interface CrateBox {
  readonly root: string;
  readonly crateDir: string;
  readonly outsideDir: string;
}

const withCrateBox = (fn: (box: CrateBox) => void): void => {
  const root = fs.mkdtempSync(join(tmpdir(), "proofseam-pilot-matrix-"));
  try {
    const crateDir = join(root, "crate");
    const outsideDir = join(root, "outside");
    fs.mkdirSync(join(crateDir, "src"), { recursive: true });
    fs.mkdirSync(join(outsideDir, "src"), { recursive: true });
    fs.writeFileSync(join(outsideDir, "Cargo.toml"), BASE_TOML);
    fs.writeFileSync(join(outsideDir, "src", "lib.rs"), CLEAN_LIB);
    fn({ root, crateDir, outsideDir });
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
};

const writeStubLeanBundle = (workspaceRoot: string): void => {
  const leanDir = join(workspaceRoot, "pilot_lean");
  fs.mkdirSync(leanDir, { recursive: true });
  fs.writeFileSync(
    join(leanDir, "Spec.lean"),
    "import Aeneas\ndef pilot : Nat := 0\n"
  );
  fs.writeFileSync(
    join(leanDir, "Proof.lean"),
    "import PilotCrate\nimport Pilot.Spec\ntheorem pilot_ok : True := trivial\n"
  );
};

const writePilot = (
  dir: string,
  libRs: string,
  cargoToml = BASE_TOML,
  extraFiles: Readonly<Record<string, string>> = {}
): void => {
  fs.mkdirSync(join(dir, "src"), { recursive: true });
  fs.writeFileSync(join(dir, "Cargo.toml"), cargoToml);
  fs.writeFileSync(join(dir, "src", "lib.rs"), libRs);
  for (const [rel, content] of Rec.toEntries(extraFiles)) {
    const full = join(dir, rel);
    fs.mkdirSync(dirname(full), { recursive: true });
    fs.writeFileSync(full, content);
  }
  writeStubLeanBundle(dir);
};

const validatePilot = (
  dir: string,
  libRs: string,
  options: {
    readonly excludeCfgTest?: boolean;
    readonly targetFunctions?: ReadonlyArray<string>;
  } = {}
) => {
  const discovered = Arr.filter(
    extractQualifiedRustFunctionNames({ code: libRs, modulePath: [] }),
    (fn) => Schema.is(RustTargetFunction)(fn)
  );
  const targets = options.targetFunctions ?? discovered;
  const [first, ...rest] = targets;
  if (first === undefined) return Result.fail("NO_TARGET_FUNCTION");
  return collectAndValidateRustCrate({
    workspaceRoot: dir,
    aeneasModuleName: "PilotCrate",
    manifest: {
      crateRoot: ".",
      crateName: "pilot_matrix",
      edition: "2024",
      targetFunctions: [first, ...rest],
      ...(options.excludeCfgTest === true ? { excludeCfgTest: true } : {}),
      leanBundle: {
        specModulePath: "pilot_lean/Spec.lean",
        specModuleName: "Pilot.Spec",
        theoremName: "pilot_ok",
        proofModulePath: "pilot_lean/Proof.lean",
        proofModuleName: "Pilot.Proof",
      },
    },
  });
};

describe("pilot-crate adversarial refusal matrix", () => {
  it("audits rust/proofseam-core read-only via @proofseam/realize and cleans its temp staging dir", () => {
    const before = Arr.sort(fs.readdirSync(CORE_CRATE), Order.String);
    const stageRoot = fs.mkdtempSync(join(tmpdir(), "proofseam-pilot-core-"));
    try {
      const stagedCrate = join(stageRoot, "proofseam-core");
      fs.mkdirSync(join(stagedCrate, "src"), { recursive: true });
      fs.copyFileSync(
        join(RUST_WS, "Cargo.toml"),
        join(stageRoot, "Cargo.toml")
      );
      fs.copyFileSync(
        join(RUST_WS, "Cargo.lock"),
        join(stageRoot, "Cargo.lock")
      );
      fs.copyFileSync(
        join(CORE_CRATE, "Cargo.toml"),
        join(stagedCrate, "Cargo.toml")
      );
      const srcRoot = join(CORE_CRATE, "src");
      const stagedSrc = join(stagedCrate, "src");
      const functions: Array<string> = [];
      const copyRs = (dir: string, dst: string): void => {
        fs.mkdirSync(dst, { recursive: true });
        for (const name of Arr.sort(fs.readdirSync(dir), Order.String)) {
          const from = join(dir, name);
          const to = join(dst, name);
          if (fs.statSync(from).isDirectory()) {
            copyRs(from, to);
          } else {
            fs.copyFileSync(from, to);
            if (Str.endsWith(".rs")(name)) {
              const rel = Str.split(sep)(relative(srcRoot, from));
              const last = rel.at(-1) ?? "";
              let modulePath: ReadonlyArray<string>;
              if (rel.length === 1 && last === "lib.rs") {
                modulePath = [];
              } else if (last === "mod.rs") {
                modulePath = rel.slice(0, -1);
              } else {
                modulePath = [
                  ...rel.slice(0, -1),
                  Str.replace(/\.rs$/u, "")(last),
                ];
              }
              functions.push(
                ...extractQualifiedRustFunctionNames({
                  code: fs.readFileSync(from, "utf8"),
                  modulePath,
                })
              );
            }
          }
        }
      };
      copyRs(srcRoot, stagedSrc);
      const uniqueFns = Arr.sort(Arr.dedupe(functions), Order.String);
      const targetFunctions = Arr.filter(uniqueFns, (fn) =>
        Schema.is(RustTargetFunction)(fn)
      );
      const [first, ...rest] = targetFunctions;
      expect(first).toBeDefined();
      writeStubLeanBundle(stageRoot);
      const res = collectAndValidateRustCrate({
        workspaceRoot: stageRoot,
        aeneasModuleName: "PilotCrate",
        manifest: {
          crateRoot: "proofseam-core",
          crateName: "proofseam-core",
          edition: "2024",
          targetFunctions: [first ?? "ceil_div_u64", ...rest],
          excludeCfgTest: true,
          workspaceSubset: true,
          leanBundle: {
            specModulePath: "pilot_lean/Spec.lean",
            specModuleName: "Pilot.Spec",
            theoremName: "pilot_ok",
            proofModulePath: "pilot_lean/Proof.lean",
            proofModuleName: "Pilot.Proof",
          },
        },
      });
      expect(Result.isSuccess(res)).toBe(true);
      expect(uniqueFns).toContain("ceil_div_u64");
      expect(uniqueFns).toContain("bps_mul_floor_u64");
      expect(uniqueFns).toContain("sdf::sd_sphere");
      expect(uniqueFns).toContain("sdf::op_smooth_union_approx");
      expect(uniqueFns).toContain("rigid6dof::normal_impulse");
      expect(uniqueFns).toContain("rigid6dof::trajectory_digest");
    } finally {
      fs.rmSync(stageRoot, { recursive: true, force: true });
    }
    const after = Arr.sort(fs.readdirSync(CORE_CRATE), Order.String);
    expect(fs.existsSync(stageRoot)).toBe(false);
    expect(after).toStrictEqual(before);
  });

  it("accepts a clean #![no_std] checked-arithmetic control crate", () => {
    withCrateBox((box) => {
      writePilot(box.crateDir, CLEAN_LIB);
      const res = validatePilot(box.crateDir, CLEAN_LIB);
      expect(Result.isSuccess(res)).toBe(true);
    });
  });

  it.each([
    [
      "missing #![no_std]",
      "#![forbid(unsafe_code)]\npub fn f(x: u64) -> u64 { x }\n",
      BASE_TOML,
    ],
    [
      "missing #![forbid(unsafe_code)]",
      "#![no_std]\npub fn f(x: u64) -> u64 { x }\n",
      BASE_TOML,
    ],
    [
      "unsafe block escape",
      "#![no_std]\n#![forbid(unsafe_code)]\npub fn f(x: u64) -> u64 { unsafe { x } }\n",
      BASE_TOML,
    ],
    [
      "unsafe fn escape",
      "#![no_std]\n#![forbid(unsafe_code)]\npub unsafe fn f(x: u64) -> u64 { x }\n",
      BASE_TOML,
    ],
    [
      "std path escape",
      "#![no_std]\n#![forbid(unsafe_code)]\npub fn f() -> usize { std::mem::size_of::<u64>() }\n",
      BASE_TOML,
    ],
    [
      "root ::std path escape",
      "#![no_std]\n#![forbid(unsafe_code)]\npub fn f() -> usize { ::std::mem::size_of::<u64>() }\n",
      BASE_TOML,
    ],
    [
      "extern C FFI escape",
      '#![no_std]\n#![forbid(unsafe_code)]\nextern "C" { fn ext() -> u64; }\npub fn f() -> u64 { 0 }\n',
      BASE_TOML,
    ],
    [
      "macro_rules escape",
      "#![no_std]\n#![forbid(unsafe_code)]\nmacro_rules! m { () => { 1 } }\npub fn f() -> u64 { m!() }\n",
      BASE_TOML,
    ],
    [
      "include! macro escape",
      '#![no_std]\n#![forbid(unsafe_code)]\npub fn f() -> u64 { include!("other.rs") }\n',
      BASE_TOML,
    ],
    [
      "include_str! macro escape",
      '#![no_std]\n#![forbid(unsafe_code)]\npub fn f() -> &\'static str { include_str!("Cargo.toml") }\n',
      BASE_TOML,
    ],
    [
      "env! macro escape",
      '#![no_std]\n#![forbid(unsafe_code)]\npub fn f() -> &\'static str { env!("PATH") }\n',
      BASE_TOML,
    ],
    [
      "asm! macro escape",
      '#![no_std]\n#![forbid(unsafe_code)]\npub fn f() { asm!("nop"); }\n',
      BASE_TOML,
    ],
    [
      "#[allow(unsafe_code)] safety escape",
      "#![no_std]\n#![forbid(unsafe_code)]\n#[allow(unsafe_code)]\npub fn f(x: u64) -> u64 { x }\n",
      BASE_TOML,
    ],
    [
      "#[expect(...)] lint escape",
      "#![no_std]\n#![forbid(unsafe_code)]\n#[expect(dead_code)]\npub fn f(x: u64) -> u64 { x }\n",
      BASE_TOML,
    ],
    [
      "#[cfg_attr(...)] escape",
      "#![no_std]\n#![forbid(unsafe_code)]\n#[cfg_attr(all(), allow(unused))]\npub fn f(x: u64) -> u64 { x }\n",
      BASE_TOML,
    ],
    [
      "#[no_mangle] symbol escape",
      "#![no_std]\n#![forbid(unsafe_code)]\n#[no_mangle]\npub fn f(x: u64) -> u64 { x }\n",
      BASE_TOML,
    ],
    [
      "#[export_name = ...] symbol escape",
      '#![no_std]\n#![forbid(unsafe_code)]\n#[export_name = "hijack"]\npub fn f(x: u64) -> u64 { x }\n',
      BASE_TOML,
    ],
    [
      "#[link_section = ...] linker escape",
      '#![no_std]\n#![forbid(unsafe_code)]\n#[link_section = ".init_array"]\npub fn f(x: u64) -> u64 { x }\n',
      BASE_TOML,
    ],
    [
      "#[path = ...] module escape",
      '#![no_std]\n#![forbid(unsafe_code)]\n#[path = "../outside/src/lib.rs"]\nmod leak;\npub fn f(x: u64) -> u64 { x }\n',
      BASE_TOML,
    ],
    [
      "floating Cargo dependency",
      CLEAN_LIB,
      `${BASE_TOML}\n[dependencies]\nsome_dep = "1.0"\n`,
    ],
    [
      "unapproved exact Cargo dependency",
      CLEAN_LIB,
      `${BASE_TOML}\n[dependencies]\nsome_dep = "=1.0.0"\n`,
    ],
    [
      "escaping path Cargo dependency",
      CLEAN_LIB,
      `${BASE_TOML}\n[dependencies]\noutside = { path = "../outside" }\n`,
    ],
    [
      "unapproved Cargo.toml table [package.metadata]",
      CLEAN_LIB,
      `${BASE_TOML}\n[package.metadata]\n`,
    ],
    [
      "unterminated block comment",
      "#![no_std]\n#![forbid(unsafe_code)]\npub fn f(x: u64) -> u64 { /* unterminated\n",
      BASE_TOML,
    ],
  ])("refuses adversarial pilot crate: %s", (_label, libRs, cargoToml) => {
    withCrateBox((box) => {
      writePilot(box.crateDir, libRs, cargoToml);
      const res = validatePilot(box.crateDir, libRs);
      expect(Result.isFailure(res)).toBe(true);
    });
  });

  it("refuses crates with build.rs, symlinks escaping crate root, and missing target functions", () => {
    withCrateBox((box) => {
      writePilot(box.crateDir, CLEAN_LIB, BASE_TOML, {
        "build.rs": "fn main() {}\n",
      });
      expect(Result.isFailure(validatePilot(box.crateDir, CLEAN_LIB))).toBe(
        true
      );
    });

    withCrateBox((box) => {
      writePilot(box.crateDir, CLEAN_LIB);
      fs.symlinkSync(
        join(box.outsideDir, "src", "lib.rs"),
        join(box.crateDir, "src", "linked.rs")
      );
      expect(Result.isFailure(validatePilot(box.crateDir, CLEAN_LIB))).toBe(
        true
      );
    });

    withCrateBox((box) => {
      const emptyLib =
        "#![no_std]\n#![forbid(unsafe_code)]\npub struct Empty;\n";
      writePilot(box.crateDir, emptyLib);
      expect(Result.isFailure(validatePilot(box.crateDir, emptyLib))).toBe(
        true
      );
      const phantom = auditRustFunctionCoverage({
        code: emptyLib,
        provenFunctions: ["nonexistent_fn"],
      });
      expect(phantom.missingProvenFunctions).toStrictEqual(["nonexistent_fn"]);
      expect(phantom.provenFunctions).toStrictEqual([]);

      const uncovered = auditRustFunctionCoverage({
        code: `${CLEAN_LIB}pub const fn hidden_backdoor(x: u64) -> u64 { x }\n`,
        provenFunctions: ["checked_inc"],
      });
      expect(uncovered.uncoveredFunctions).toStrictEqual(["hidden_backdoor"]);
      expect(uncovered.provenFunctions).toStrictEqual(["checked_inc"]);
    });
  });

  it("enforces cross-boundary cfg(test) exclusion without permitting unsafe escapes outside tests", () => {
    const withCfgTest =
      "#![no_std]\n#![forbid(unsafe_code)]\npub const fn safe_add(a: u64, b: u64) -> Option<u64> {\n    a.checked_add(b)\n}\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn t() { assert_eq!(super::safe_add(1, 2), Some(3)); }\n}\n";
    withCrateBox((box) => {
      writePilot(box.crateDir, withCfgTest);
      const excluded = validatePilot(box.crateDir, withCfgTest, {
        excludeCfgTest: true,
        targetFunctions: ["safe_add"],
      });
      expect(Result.isSuccess(excluded)).toBe(true);
    });

    const leakyOutsideTest =
      "#![no_std]\n#![forbid(unsafe_code)]\npub fn bad(x: u64) -> u64 { unsafe { x } }\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn t() { assert_eq!(super::bad(1), 1); }\n}\n";
    withCrateBox((box) => {
      writePilot(box.crateDir, leakyOutsideTest);
      const rejected = validatePilot(box.crateDir, leakyOutsideTest, {
        excludeCfgTest: true,
        targetFunctions: ["bad"],
      });
      expect(Result.isFailure(rejected)).toBe(true);
    });
  });

  it("refuses single-file Rust guard escapes including control chars, comments, lint allows, and macros", () => {
    expect(validateRustSource(CLEAN_LIB)).toBeUndefined();
    const cases: ReadonlyArray<readonly [string, string]> = [
      ["non-ASCII control char", `${CLEAN_LIB}\u0007`],
      ["line comment", `${CLEAN_LIB}// comment\n`],
      ["block comment", `${CLEAN_LIB}/* comment */\n`],
      [
        "#[allow(...)] clippy escape",
        "#![no_std]\n#![forbid(unsafe_code)]\n#[allow(clippy::arithmetic_side_effects)]\npub fn f(x: u64) -> u64 { x }\n",
      ],
      [
        "panic! macro",
        '#![no_std]\n#![forbid(unsafe_code)]\npub fn f() { panic!("x"); }\n',
      ],
      [
        "todo! macro",
        "#![no_std]\n#![forbid(unsafe_code)]\npub fn f() { todo!(); }\n",
      ],
      [
        "unimplemented! macro",
        "#![no_std]\n#![forbid(unsafe_code)]\npub fn f() { unimplemented!(); }\n",
      ],
      [
        "derive attribute",
        "#![no_std]\n#![forbid(unsafe_code)]\n#[derive(Debug)]\npub struct S;\n",
      ],
      [
        "use import escape",
        "#![no_std]\n#![forbid(unsafe_code)]\nuse core::mem;\npub fn f() {}\n",
      ],
    ];
    for (const [label, src] of cases) {
      expect(validateRustSource(src), label).toBeDefined();
    }
  });
});
