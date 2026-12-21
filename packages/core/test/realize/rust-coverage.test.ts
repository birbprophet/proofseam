import { describe, expect, it } from "@effect/vitest";
import * as R from "@proofseam/core/realize";

const HDR = "#![no_std]\n#![forbid(unsafe_code)]\n";
const ADD =
  "pub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n";

describe("rust source guard and function coverage", () => {
  it("extracts functions, ignores strings/comments/attributes, and reports coverage", () => {
    const code = `${HDR}#[must_use]\n${ADD}pub fn extra(x: u64) -> u64 { x }\nconst S: &str = "pub fn in_str() {}";\n`;
    expect(R.extractRustFunctionNames(code)).toStrictEqual([
      "checked_add_u64",
      "extra",
    ]);
    expect(
      R.auditRustFunctionCoverage({
        code,
        provenFunctions: ["checked_add_u64"],
      })
    ).toStrictEqual({
      policy: "strict",
      definedFunctions: ["checked_add_u64", "extra"],
      provenFunctions: ["checked_add_u64"],
      uncoveredFunctions: ["extra"],
      missingProvenFunctions: [],
    });
    expect(
      R.auditRustFunctionCoverage({
        code,
        provenFunctions: ["checked_add_u64", "missing"],
        policy: "disclose",
      }).missingProvenFunctions
    ).toStrictEqual(["missing"]);
    expect(R.extractRustFunctionNames(`${HDR}fn r#match() {}\n`)).toStrictEqual(
      ["match"]
    );
    expect(
      R.extractQualifiedRustFunctionNames({
        code: "mod a { pub fn dup() {} }\nmod b { pub fn dup() {} }\npub fn real() {}\n",
        modulePath: ["k"],
      })
    ).toStrictEqual(["k::a::dup", "k::b::dup", "k::real"]);
    expect(
      R.extractQualifiedRustFunctionNames({
        code: "/* outer /* inner } */ */\n// pub fn ghost() {}\nmod a { pub fn real() {} }\n",
        modulePath: [],
      })
    ).toStrictEqual(["a::real"]);
  });

  it("enforces single-file no_std and rejects escapes", () => {
    expect(R.validateRustSource(ADD)).toBeDefined();
    expect(R.validateRustSource(`${HDR}${ADD}`)).toBeUndefined();
    expect(
      R.validateRustSource(`${HDR}pub fn bad() { unsafe {} }`)
    ).toBeDefined();
    expect(
      R.validateRustSource(`${HDR}#[allow(dead_code)] fn f() {}`)
    ).toBeDefined();
    expect(R.validateRustSource(`${HDR}${ADD}// comment\n`)).toBeDefined();
    expect(
      R.validateRustSource(`${HDR}pub fn bad() { use std::vec; }`)
    ).toBeDefined();
    expect(
      R.validateRustSource(`${HDR}pub fn good() { let v = "é"; }\n`)
    ).toBeDefined();
  });
});
