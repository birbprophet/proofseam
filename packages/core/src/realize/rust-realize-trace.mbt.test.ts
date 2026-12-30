import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { encodeTraceJson } from "@proofseam/core/contract";
import { runDeclaredTraceSuite } from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/String";

const REPO_ROOT = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../../../.."
);

const requireTool = (cmd: string): string => {
  const probe = spawnSync("which", [cmd], { encoding: "utf8" });
  if (probe.status !== 0)
    throw new Error(`Required toolchain binary missing: ${cmd}`);
  const bin = S.trim(probe.stdout);
  if (bin === "") throw new Error(`Required toolchain binary empty: ${cmd}`);
  return bin;
};

const requireLean = (): string => {
  const elan = requireTool("elan");
  const probe = spawnSync(elan, ["which", "lean"], {
    cwd: path.join(REPO_ROOT, "lean"),
    encoding: "utf8",
  });
  if (probe.status !== 0)
    throw new Error(`elan which lean failed: ${probe.stderr}`);
  const bin = S.trim(probe.stdout);
  if (bin === "") throw new Error("elan which lean returned empty path");
  return bin;
};

const withTempDir = <X, Err>(fn: (dir: string) => E.Effect<X, Err>) =>
  E.acquireUseRelease(
    E.sync(() => fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-lang-"))),
    fn,
    (dir) => E.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const RUST_SRC = `fn main() {
    let base: u64 = 18446744073709551610;
    let count: usize = 3;
    for t in 0..count {
        let u = base + (t as u64);
        let i = (t as i64) - 1;
        let x = (t as f64) * 0.25;
        let hit = if t == 0 { "true" } else { "false" };
        println!("{{\\"tick\\":{},\\"state\\":{{\\"u\\":\\"{}\\",\\"i\\":\\"{}\\",\\"x\\":{},\\"hit\\":{}}}}}", t, u, i, x, hit);
    }
    println!("{{\\"end\\":{}}}", count);
}
`;

const LEAN_SRC = `def main : IO Unit := do
  let base : Nat := 18446744073709551610
  let count : Nat := 3
  for t in List.range count do
    let u := base + t
    let i := (Int.ofNat t) - 1
    let x :=
      match t with
      | 0 => "0"
      | 1 => "0.25"
      | _ => "0.5"
    let hit := if t == 0 then "true" else "false"
    IO.println ("{\\"tick\\":" ++ toString t ++ ",\\"state\\":{\\"u\\":\\"" ++ toString u ++ "\\",\\"i\\":\\"" ++ toString i ++ "\\",\\"x\\":" ++ x ++ ",\\"hit\\":" ++ hit ++ "}}")
  IO.println ("{\\"end\\":" ++ toString count ++ "}")
`;

const PY_SRC = `import json, sys
base = 18446744073709551610
count = 3
for t in range(count):
    row = {"tick": t, "state": {"u": str(base + t), "i": str(t - 1), "x": t * 0.25, "hit": t == 0}}
    sys.stdout.write(json.dumps(row, separators=(",", ":")) + "\\n")
sys.stdout.write(json.dumps({"end": count}, separators=(",", ":")) + "\\n")
`;

const TS_SRC = `const base = 18446744073709551610n;
const count = 3;
for (let t = 0; t < count; t += 1) {
  const row = {
    tick: t,
    state: {
      u: String(base + BigInt(t)),
      i: String(t - 1),
      x: t * 0.25,
      hit: t === 0,
    },
  };
  process.stdout.write(JSON.stringify(row) + "\\n");
}
process.stdout.write(JSON.stringify({ end: count }) + "\\n");
`;

const tomlArgv = (argv: ReadonlyArray<string>) =>
  `[${A.join(
    A.map(argv, (a) => JSON.stringify(a)),
    ", "
  )}]`;

const makeToml = (
  refArgv: ReadonlyArray<string>,
  candArgv: ReadonlyArray<string>
) => `[[trace-diff]]
name = "cross_lang"
reference = ${tomlArgv(refArgv)}
candidate = ${tomlArgv(candArgv)}
rows = { min = 1, max = 4 }
timeout_ms = 10000
max_bytes = 4096
fields = [
  { name = "u", type = "u64" },
  { name = "i", type = "i64" },
  { name = "x", type = "float", comparator = "abs", epsilon = 0.01, range = { min = 0, max = 10 } },
  { name = "hit", type = "boolean" },
]
must_hit = [{ name = "first", field = "hit", value = true }]
faults = [{ name = "x_jump", tick = 1, field = "x", value = 5.0 }]
`;

it.live(
  "declared trace runner matches compiled Rust, Lean, Python, and TypeScript producers",
  () =>
    withTempDir((dir) =>
      E.gen(function* () {
        const rustc = requireTool("rustc");
        const lean = requireLean();
        const python3 = requireTool("python3");
        const node = requireTool("node");
        const bun = requireTool("bun");

        const rsFile = path.join(dir, "producer.rs");
        const rsBin = path.join(dir, "producer_rs");
        fs.writeFileSync(rsFile, RUST_SRC);
        const rsBuild = spawnSync(rustc, [rsFile, "-o", rsBin], {
          encoding: "utf8",
        });
        assert.strictEqual(rsBuild.status, 0, rsBuild.stderr);

        const leanFile = path.join(dir, "producer.lean");
        const pyFile = path.join(dir, "producer.py");
        const tsFile = path.join(dir, "producer.ts");
        fs.writeFileSync(leanFile, LEAN_SRC);
        fs.writeFileSync(pyFile, PY_SRC);
        fs.writeFileSync(tsFile, TS_SRC);

        const producers = {
          rust: [rsBin],
          lean: [lean, "--run", leanFile],
          python: [python3, pyFile],
          nodeTs: [node, tsFile],
          bunTs: [bun, tsFile],
        } as const;

        const checked = yield* exhaustive({
          axes: {
            cand: ["lean", "python", "nodeTs", "bunTs"] as const,
          },
          prop: ({ cand }) =>
            E.gen(function* () {
              const source = makeToml(producers.rust, producers[cand]);
              const report = yield* runDeclaredTraceSuite({
                source,
                configPath: "proofseam.toml",
                cwd: dir,
              });
              const c = report.comparisons[0];
              assert.isTrue(
                report.ok,
                `${cand}: ${c?.refusal?.message ?? ""} | stderr=${c?.stderr?.candidate ?? ""}`
              );
              assert.isDefined(c);
              assert.strictEqual(c.verdict, "equivalent", cand);
              assert.deepStrictEqual(c.counts, { reference: 3, candidate: 3 });
              assert.strictEqual(c.plantedFaults[0]?.name, "x_jump");
            }),
        });
        assert.strictEqual(checked._tag, "Passed", encodeTraceJson(checked));
      })
    )
);
