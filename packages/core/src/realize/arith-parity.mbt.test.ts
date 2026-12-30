import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { homedir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { expect, it } from "@effect/vitest";
import { makeTape } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as S from "effect/String";

const leanBin = join(
  process.env["ELAN_HOME"] ?? join(homedir(), ".elan"),
  "bin",
  "lean"
);
const root = fileURLToPath(new URL("../../../../", import.meta.url));
const lean = join(root, "lean");
const max = (1n << 64n) - 1n;
const declarations = [
  ["wrap", "toString ((a + b) % (bound + 1))"],
  ["sat", "toString (saturatingAdd bound a b)"],
  ["chk", '(checkedAdd bound a b).elim "none" toString'],
  ["panic", '(checkedAdd bound a b).elim "panic" toString'],
] as const;

const vectors = () => {
  const pairs: Array<string> = [];
  for (const width of [2, 4]) {
    for (let a = 0; a < 2 ** width; a += 1)
      for (let b = 0; b < 2 ** width; b += 1)
        pairs.push(`${String(width)} ${String(a)} ${String(b)}`);
  }
  const edges = [0n, 1n, 2n, max >> 1n, 1n << 63n, max - 1n, max];
  for (const a of edges)
    for (const b of edges) pairs.push(`64 ${String(a)} ${String(b)}`);
  const tape = makeTape({ seed: 664 });
  const next = () =>
    (BigInt(tape.next() >>> 0) << 32n) | BigInt(tape.next() >>> 0);
  for (let i = 0; i < 128; i += 1)
    pairs.push(`64 ${String(next())} ${String(next())}`);
  return pairs;
};

it("compares declared addition with Rust and detects unbounded Nat in every mode", () => {
  const pairs = vectors();
  const rows = A.flatMap(declarations, ([mode]) =>
    A.map(pairs, (pair) => `${mode} ${pair}`)
  );
  const input = A.join(rows, "\n");
  const rustOut = execFileSync(
    "cargo",
    [
      "run",
      "--quiet",
      "--manifest-path",
      "rust/Cargo.toml",
      "--example",
      "arith_eval",
    ],
    {
      cwd: root,
      encoding: "utf8",
      input: `${input}\n`,
    }
  );
  const branches = A.map(
    declarations,
    ([mode, expr]) => `  | "${mode}" => ${expr}`
  );
  const leanOut = execFileSync(
    leanBin,
    ["-DwarningAsError=true", "-DautoImplicit=false", "--stdin"],
    {
      cwd: lean,
      env: {
        ...process.env,
        ELAN_TOOLCHAIN: S.trim(
          readFileSync(join(lean, "lean-toolchain"), "utf8")
        ),
      },
      encoding: "utf8",
      input: `${readFileSync(join(lean, "proofseam/arith.lean"), "utf8")}
open Proofseam.Arith
def unbounded (a b : Nat) := a + b
def boundFor (width : Nat) := if width == 64 then maxU64 else maxUint width
def declared (mode : String) (bound a b : Nat) : String :=
  match mode with
${A.join(branches, "\n")}
  | _ => "invalid"
#eval show IO Unit from do
  for row in "${input}".splitOn "\\n" do
    let [mode, w, x, y] := row.splitOn " " | throw (IO.userError "bad vector")
    let a := x.toNat!
    let b := y.toNat!
    IO.println s!"{declared mode (boundFor w.toNat!) a b} {unbounded a b}"
`,
    }
  );
  const rust = S.split("\n")(S.trim(rustOut));
  const actual = S.split("\n")(S.trim(leanOut));
  expect(rows.length).toBe(1796);
  expect(rust.length).toBe(rows.length);
  expect(actual.length).toBe(rows.length);
  const compare = (column: number) =>
    A.flatMap(rows, (row, i) => {
      const value = S.split(" ")(actual[i] ?? "")[column];
      return value === rust[i]
        ? []
        : [`${row}: Lean=${value ?? ""} Rust=${rust[i] ?? ""}`];
    });
  expect(compare(0)).toStrictEqual([]);
  const divergent = compare(1);
  for (const [mode, expected] of [
    ["wrap", "0"],
    ["sat", String(max)],
    ["chk", "none"],
    ["panic", "panic"],
  ] as const)
    expect(divergent).toContain(
      `${mode} 64 ${String(max)} 1: Lean=${String(max + 1n)} Rust=${expected}`
    );
}, 45000);
