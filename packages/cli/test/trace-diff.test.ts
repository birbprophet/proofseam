import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { afterEach, assert, describe, it } from "@effect/vitest";
import { USAGE } from "@proofseam/cli";
import * as C from "@proofseam/contract";
import { TRACE_DIFF_USAGE } from "@proofseam/realize/cli";
import * as A from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const CLI = fileURLToPath(new URL("../src/cli.ts", import.meta.url));

const STEPPER = A.join(
  [
    "const [flipAt = '-1', n = '120'] = process.argv.slice(2);",
    "const seed = Number(process.env.PROOFSEAM_TRACE_SEED ?? '0');",
    "const lines = [];",
    "for (let t = 0; t < Number(n); t += 1) {",
    "  const yaw = (t === Number(flipAt) ? -1 : 1) * (0.1 + t / 7);",
    "  const state = { entities: [{ vel: [1, t / 3] }], score: t * 10 + seed };",
    "  lines.push(JSON.stringify({ tick: t, actions: [{ yaw: 0 }, { yaw: -0.5 }, { yaw }], state, events: [] }));",
    "}",
    "process.stdout.write(lines.join('\\n') + '\\n');",
  ],
  "\n"
);

const roots: Array<string> = [];
afterEach(() => {
  for (const r of roots.splice(0))
    fs.rmSync(r, { recursive: true, force: true });
});

const workdir = () => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-cli-trace-")));
  roots.push(root);
  fs.writeFileSync(join(root, "reference.mjs"), STEPPER);
  fs.writeFileSync(join(root, "port.mjs"), STEPPER);
  return root;
};

const bin = (args: ReadonlyArray<string>, cwd: string) =>
  spawnSync("bun", [CLI, ...args], { encoding: "utf8", cwd, timeout: 60_000 });

const stepper = (script: string, flip: number, n = 120) =>
  `bun ${script} ${String(flip)} ${String(n)}`;

const receiptOf = (text: string): C.TraceDiffReceipt =>
  Result.match(
    Result.flatMap(C.decodeTraceJson(text), (j) =>
      Result.mapError(C.decodeTraceDiffReceipt(j), (e) => e.message)
    ),
    {
      onFailure: (e) => assert.fail(e),
      onSuccess: (r) => r,
    }
  );

describe("proofseam trace-diff end to end", () => {
  it("lists trace-diff and trace-audit in the top-level help and delegates help", () => {
    assert.isTrue(Str.includes("trace-diff")(USAGE));
    assert.isTrue(Str.includes("trace-audit")(USAGE));
    const help = bin(["trace-diff", "--help"], workdir());
    assert.strictEqual(help.status, 0);
    assert.strictEqual(help.stdout, `${TRACE_DIFF_USAGE}\n`);
  });

  it("passes identical live dual steppers with exit 0 and a sealed JSON receipt", () => {
    const root = workdir();
    const r = bin(
      [
        "trace-diff",
        "--seam",
        "controller",
        "--ref-cmd",
        stepper("reference.mjs", -1),
        "--port-cmd",
        stepper("port.mjs", -1),
        "--ref-entry",
        "reference.mjs",
        "--port-entry",
        "port.mjs",
        "--min-ticks",
        "120",
        "--seed",
        "7",
        "--json",
      ],
      root
    );
    assert.strictEqual(r.status, 0, r.stderr);
    const receipt = receiptOf(r.stdout);
    assert.strictEqual(receipt.verdict, "equivalent");
    assert.strictEqual(receipt.ticksChecked, 120);
    assert.strictEqual(receipt.seed, "7");
    assert.strictEqual(receipt.referenceDigest, C.sha256Digest(STEPPER));
    assert.strictEqual(
      receipt.receiptDigest,
      C.computeTraceDiffReceiptDigest(receipt)
    );
  });

  it("isolates a single-tick controller flip through realize delegation with exit 1", () => {
    const root = workdir();
    const r = bin(
      [
        "realize",
        "trace-diff",
        "--ref-cmd",
        stepper("reference.mjs", -1),
        "--port-cmd",
        stepper("port.mjs", 47),
        "--out-receipt",
        "receipt.json",
        "--out-vector",
        "vector.json",
        "--markdown",
      ],
      root
    );
    assert.strictEqual(r.status, 1, r.stderr);
    assert.isTrue(Str.includes("`DIVERGED`")(r.stdout));
    assert.isTrue(Str.includes("field `actions[2].yaw`")(r.stdout));
    const receipt = receiptOf(
      fs.readFileSync(join(root, "receipt.json"), "utf8")
    );
    assert.strictEqual(receipt.firstDivergence?.tick, 47);
    assert.strictEqual(receipt.firstDivergence?.phase, "actions");
    const vector = S.decodeUnknownSync(C.TraceFailingVector)(
      Result.getOrElse(
        C.decodeTraceJson(fs.readFileSync(join(root, "vector.json"), "utf8")),
        () => null
      )
    );
    assert.strictEqual(vector.portSteps.at(-1)?.tick, 47);
  });

  it("fails closed on a truncated port stream and on malformed JSONL", () => {
    const root = workdir();
    const short = bin(
      [
        "trace-diff",
        "--ref-cmd",
        stepper("reference.mjs", -1, 120),
        "--port-cmd",
        stepper("port.mjs", -1, 80),
        "--json",
      ],
      root
    );
    assert.strictEqual(short.status, 1);
    const receipt = receiptOf(short.stdout);
    assert.strictEqual(receipt.verdict, "incomplete");
    assert.strictEqual(receipt.firstDivergence?.phase, "length");
    assert.strictEqual(receipt.firstDivergence?.tick, 80);
    fs.writeFileSync(
      join(root, "bad.jsonl"),
      '{"tick":0,"state":{}}\n{"tick":1\n'
    );
    const bad = bin(
      ["trace-diff", "--ref-trace", "bad.jsonl", "--port-trace", "bad.jsonl"],
      root
    );
    assert.strictEqual(bad.status, 1);
    assert.isTrue(Str.startsWith("trace-diff: ")(bad.stderr));
    assert.isTrue(Str.includes("line 2")(bad.stderr));
  });

  it("gates wrapper seams with trace-audit and refuses once an entrypoint changes", () => {
    const root = workdir();
    const ok = bin(
      [
        "trace-diff",
        "--seam",
        "controller",
        "--ref-cmd",
        stepper("reference.mjs", -1),
        "--port-cmd",
        stepper("port.mjs", -1),
        "--ref-entry",
        "reference.mjs",
        "--port-entry",
        "port.mjs",
        "--min-ticks",
        "100",
        "--out-receipt",
        "controller.receipt.json",
      ],
      root
    );
    assert.strictEqual(ok.status, 0, ok.stderr);
    const manifest = {
      schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
      seams: [
        {
          seamId: "controller",
          referenceEntrypoint: "reference.mjs",
          portEntrypoint: "port.mjs",
          minTicks: 100,
          tolerance: { mode: "exact" },
        },
      ],
    };
    fs.writeFileSync(join(root, "seams.json"), C.encodeTraceJson(manifest));
    const audit = (extra: ReadonlyArray<string>) =>
      bin(["trace-audit", "--manifest", "seams.json", ...extra], root);
    const pass = audit(["controller.receipt.json", "--json"]);
    assert.strictEqual(pass.status, 0, pass.stdout);
    const none = audit(["--markdown"]);
    assert.strictEqual(none.status, 1);
    assert.isTrue(Str.includes("`missing-receipt`")(none.stdout));
    fs.appendFileSync(join(root, "port.mjs"), "\n");
    const stale = audit(["controller.receipt.json"]);
    assert.strictEqual(stale.status, 1);
    assert.isTrue(Str.includes("stale-port-digest")(stale.stdout));
  });
});
