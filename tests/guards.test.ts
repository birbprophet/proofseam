import { existsSync, readdirSync, readFileSync } from "node:fs";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

import { describe, expect, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

const ROOT = fileURLToPath(new URL("../", import.meta.url));
const IGNORED_DIRS = new Set(
  Str.split(
    ".git node_modules .cache .alchemy .venv dist target .lake .proofseam",
    " "
  )
);

const walkFiles = (dir: string): Array<string> => {
  if (!existsSync(dir)) return [];
  return Arr.flatMap(readdirSync(dir, { withFileTypes: true }), (entry) => {
    if (IGNORED_DIRS.has(entry.name)) return [];
    const full = join(dir, entry.name);
    if (entry.isDirectory()) return walkFiles(full);
    return entry.isFile() ? [full] : [];
  });
};

const PROTOCOL_LEAK_RE = /\/Users\/|\/Volumes\/|C:\\Users\\/u;

const REQUIRED_RUST_FORBIDS = Str.split(
  "unsafe_code arithmetic_side_effects as_conversions float_arithmetic unwrap_used expect_used panic indexing_slicing integer_division allow_attributes",
  " "
);

const CRATE_SCOPE_DP = "packages/core/src/realize/rust-crate.ts";
const CRATE_SCOPE_BANS: ReadonlyArray<
  readonly [RegExp, ReadonlyArray<string>]
> = [
  [/\bmodulePath\s*\(/u, []],
  [/\b(?:const|let|var|function)\s+modulePath\b/u, []],
  [/\bmoduleSegsFor\b/u, []],
  [/\btrimCargoWorkspaceToml\s*\(/u, []],
  [/\bstripRustCfgTestItems\s*\(/u, []],
  [
    /\bextractQualifiedRustFunctionNames\s*\(/u,
    ["packages/core/src/realize/rust-guard.ts"],
  ],
];

const productRels = Arr.filter(
  Arr.map(walkFiles(ROOT), (file) =>
    Str.replaceAll("\\", "/")(relative(ROOT, file))
  ),
  (rel) => /^(?:packages|rust|lean|formal)\//u.test(rel)
);

describe("Proofseam structural invariants", () => {
  it("keeps product code free of machine-local path leaks and target-protocol hardcoding", () => {
    const findings = Arr.flatMap(productRels, (rel) => {
      const text = readFileSync(join(ROOT, rel), "utf8");
      const match = Option.getOrNull(Str.match(PROTOCOL_LEAK_RE)(text));
      return match === null ? [] : [`${rel}:${match[0]}`];
    });
    expect(findings).toStrictEqual([]);
  });

  it("enforces Rust no_std, forbid lints, and release overflow checks", () => {
    const cargoText = readFileSync(join(ROOT, "rust", "Cargo.toml"), "utf8");
    const findings: Array<string> = [];
    for (const lint of REQUIRED_RUST_FORBIDS) {
      const re = new RegExp(`^\\s*${lint}\\s*=\\s*["']forbid["']`, "mu");
      if (!re.test(cargoText)) {
        findings.push(`rust/Cargo.toml: missing ${lint} = "forbid"`);
      }
    }
    const releaseBlock =
      /\[profile\.release\]([\s\S]*?)(?:\n\[|$)/u.exec(cargoText)?.[1] ?? "";
    if (!/^\s*overflow-checks\s*=\s*true\b/mu.test(releaseBlock)) {
      findings.push(
        "rust/Cargo.toml: missing [profile.release] overflow-checks = true"
      );
    }
    const crateRoots = Arr.filter(productRels, (rel) =>
      /^rust\/[^/]+\/src\/lib\.rs$/u.test(rel)
    );
    expect(crateRoots.length).toBeGreaterThan(0);
    for (const rel of crateRoots) {
      const body = Str.replaceAll(
        /r#*"[\s\S]*?"#*|"(?:\\.|[^"\\])*"/gu,
        '""'
      )(readFileSync(join(ROOT, rel), "utf8"));
      if (!/^\s*#!\[no_std\]/mu.test(body)) {
        findings.push(`${rel}: missing #![no_std]`);
      }
      if (!/^\s*#!\[forbid\(\s*unsafe_code\s*\)\]/mu.test(body)) {
        findings.push(`${rel}: missing #![forbid(unsafe_code)]`);
      }
    }
    expect(findings).toStrictEqual([]);
  });

  it("keeps Rust crate scope and qualified-name semantics in the single scope DP", () => {
    const srcFiles = Arr.filter(productRels, (rel) =>
      /^packages\/[^/]+\/src\/.+\.ts$/u.test(rel)
    );
    expect(Arr.contains(srcFiles, CRATE_SCOPE_DP)).toBe(true);
    const findings = Arr.flatMap(srcFiles, (rel) => {
      if (rel === CRATE_SCOPE_DP) return [];
      const lines = Str.split("\n")(readFileSync(join(ROOT, rel), "utf8"));
      return Arr.flatMap(lines, (line, index) =>
        Arr.some(
          CRATE_SCOPE_BANS,
          ([re, allow]) => re.test(line) && !Arr.contains(allow, rel)
        )
          ? [`${rel}:${String(index + 1)}`]
          : []
      );
    });
    expect(findings).toStrictEqual([]);
  });
});
