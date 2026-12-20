import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import type * as C from "@proofseam/contract";
import * as R from "@proofseam/realize";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const ROOT = fileURLToPath(new URL("../../..", import.meta.url));
const LEAN_DIR = join(ROOT, "lean");
const elanLake = join(homedir(), ".elan", "bin", "lake");
const lake = fs.existsSync(elanLake) ? elanLake : "lake";
const LEAN_WORKER = `import proofseam.wire

open Proofseam.Wire

def field (name : String) : List (String × TaggedValue) → Option TaggedValue
  | [] => none
  | (k, v) :: xs => if k = name then some v else field name xs

def eval : TaggedValue → WorkerReply
  | .struct fields =>
    match field "x" fields with
    | some (.int n) => .ok (.int n)
    | _ => .err "rejected" "shape"
  | _ => .err "rejected" "shape"

def main : IO Unit := serveJsonl eval
`;
const TS_WORKER = `import { createInterface } from "node:readline";
const mode = process.argv[2] ?? "ok";
createInterface({ input: process.stdin }).on("line", (line) => {
  const req = JSON.parse(line);
  const shape = { _tag: "err", code: "rejected", message: "shape" };
  const out = req._tag === "echo" ? { _tag: "ok", value: req.value }
    : req.input?._tag !== "struct" || req.input.value.x?._tag !== "int" ? shape
    : {
        _tag: "ok",
        value: {
          _tag: "int",
          value: String(
            mode === "clamp" && BigInt(req.input.value.x.value) > 100n
              ? 100n
              : BigInt(req.input.value.x.value)
          ),
        },
      };
  console.log(JSON.stringify(out));
});
`;
const ENV_RUNNER = `import proofseam.envenum

def main : List String → IO UInt32 := Proofseam.EnvEnum.main
`;
type TV = C.TaggedValue;
const iv = (x: bigint): TV => ({ _tag: "int", value: String(x) });
const rec = (x: bigint): TV => ({ _tag: "struct", value: { x: iv(x) } });
const Inventory = S.Struct({
  module: S.String,
  declarations: S.Array(S.Struct({ name: S.String, kind: S.String })),
});
const decodeInventory = S.decodeUnknownSync(S.fromJsonString(Inventory));
const runSuite = () =>
  E.gen(function* () {
    const dir = yield* E.acquireRelease(
      E.sync(() => fs.mkdtempSync(join(tmpdir(), "proofseam-lean-diffo-"))),
      (d) => E.sync(() => fs.rmSync(d, { recursive: true, force: true }))
    );
    const leanFile = join(dir, "Worker.lean");
    const tsFile = join(dir, "worker.mjs");
    const enumFile = join(dir, "EnvEnumRun.lean");
    fs.writeFileSync(leanFile, LEAN_WORKER);
    fs.writeFileSync(tsFile, TS_WORKER);
    fs.writeFileSync(enumFile, ENV_RUNNER);
    execFileSync(
      lake,
      ["build", "proofseam.wire", "proofseam.envenum", "proofseam.arith"],
      { cwd: LEAN_DIR, stdio: "pipe" }
    );
    const spawnLean = R.acquireWorkerProcess({
      command: lake,
      args: ["env", "lean", "--run", leanFile],
      cwd: LEAN_DIR,
      timeoutMs: 10_000,
    });
    const spawnTs = (mode: string) =>
      R.acquireWorkerProcess({
        command: process.execPath,
        args: [tsFile, mode],
        timeoutMs: 10_000,
      });
    const [leanWorker, tsWorker, clampWorker] = yield* E.all(
      [spawnLean, spawnTs("ok"), spawnTs("clamp")],
      { concurrency: 3 }
    );
    const echoValues: ReadonlyArray<TV> = [
      { _tag: "none" },
      { _tag: "bool", value: true },
      iv(-(1n << 127n)),
      { _tag: "str", value: "hi\nλ" },
      { _tag: "bytes", value: "00deadbeef" },
      { _tag: "enum", value: "case" },
      { _tag: "list", value: [iv(0n), { _tag: "str", value: "" }] },
      {
        _tag: "tuple",
        value: [
          { _tag: "bool", value: false },
          { _tag: "bytes", value: "" },
        ],
      },
      { _tag: "struct", value: { a: iv(7n), b: { _tag: "none" } } },
    ];
    for (const value of echoValues) {
      const [leanEcho, tsEcho] = yield* E.all(
        [
          leanWorker.send({ _tag: "echo", value }),
          tsWorker.send({ _tag: "echo", value }),
        ],
        { concurrency: 2 }
      );
      assert.deepStrictEqual(
        [leanEcho, tsEcho],
        [
          { _tag: "ok", value },
          { _tag: "ok", value },
        ]
      );
    }
    const i128lo = -(1n << 127n);
    const i128hi = (1n << 127n) - 1n;
    const inputs = [
      rec(0n),
      rec(1n),
      rec(-1n),
      rec(i128lo),
      rec(i128hi),
      rec(i128lo - 1n),
      rec(i128hi + 1n),
      rec(9007199254740993n),
      rec(-9007199254740993n),
    ];
    const matching = yield* R.runDifferentialCampaign({
      left: leanWorker,
      right: tsWorker,
      inputs,
    });
    assert.deepStrictEqual(
      [
        matching.total,
        matching.accepted,
        matching.agreed,
        matching.discrepancies,
        matching.counterexamples,
      ],
      [inputs.length, inputs.length, inputs.length, 0, []]
    );
    const planted = yield* R.runDifferentialCampaign({
      left: leanWorker,
      right: clampWorker,
      inputs: [rec(1_000n)],
    });
    const counterexample = planted.counterexamples[0];
    assert.strictEqual(counterexample?.kind, "value_mismatch");
    assert.deepStrictEqual(counterexample?.shrunk, rec(101n));
    assert.isTrue((counterexample?.steps ?? 999) <= 64);
    const inventoryText = execFileSync(
      lake,
      ["env", "lean", "--run", enumFile, "proofseam.arith"],
      { cwd: LEAN_DIR, encoding: "utf8" }
    );
    const inventory = decodeInventory(inventoryText);
    const names = Arr.map(inventory.declarations, (d) => d.name);
    assert.strictEqual(inventory.module, "proofseam.arith");
    assert.strictEqual(inventory.declarations.length, 25);
    assert.deepStrictEqual(
      Arr.filter(
        inventory.declarations,
        (d) =>
          d.name === "Proofseam.Arith.checkedAdd" ||
          d.name === "Proofseam.Arith.checkedAdd_spec"
      ),
      [
        { kind: "def", name: "Proofseam.Arith.checkedAdd" },
        { kind: "theorem", name: "Proofseam.Arith.checkedAdd_spec" },
      ]
    );
    assert.deepStrictEqual(names, Arr.sort(names, Order.String));
    assert.isFalse(
      Arr.some(
        names,
        (name) =>
          Str.includes("._proof_")(name) ||
          Str.includes("._simp_")(name) ||
          Str.includes(".match_")(name)
      )
    );
  }).pipe(E.scoped);

describe("Lean 4.36.0 wire companion", () => {
  it.effect(
    "runs live Lean-TypeScript differential campaigns and enumerates the compiled environment",
    runSuite
  );
});
