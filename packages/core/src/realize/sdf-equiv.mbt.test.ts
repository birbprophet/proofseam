import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import { homedir, tmpdir } from "node:os";
import { delimiter, join } from "node:path";
import { fileURLToPath } from "node:url";

import { beforeAll, describe, expect, it } from "@effect/vitest";
import { checkTape, makeTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

const ROOT = fileURLToPath(new URL("../../../../", import.meta.url));
const LEAN_DIR = join(ROOT, "lean");
const I64_MIN = -(1n << 63n);
const I64_MAX = (1n << 63n) - 1n;
const U64_MAX = (1n << 64n) - 1n;

const I64_EDGES: ReadonlyArray<bigint> = [
  I64_MIN,
  I64_MIN + 1n,
  ...Arr.map(
    Str.split(" ")(
      "-3037000500 -3037000499 -1000000 -1 0 1 1000000 3037000499 3037000500"
    ),
    BigInt
  ),
  I64_MAX - 1n,
  I64_MAX,
];

const U64_EDGES: ReadonlyArray<bigint> = [
  ...Arr.map(Str.split(" ")("0 1 3 4 15 16 4294967295 4294967296"), BigInt),
  U64_MAX - 1n,
  U64_MAX,
];

const tapeU64 = (t: ReturnType<typeof makeTape>): bigint =>
  ((BigInt(t.next() >>> 0) << 32n) | BigInt(t.next() >>> 0)) & U64_MAX;

const rngI = (t: ReturnType<typeof makeTape>, full: boolean): bigint => {
  const u = tapeU64(t);
  if (!full) return (u % 2_000_001n) - 1_000_000n;
  return u >= 1n << 63n ? u - (1n << 64n) : u;
};

const rngU = (t: ReturnType<typeof makeTape>, full: boolean): bigint =>
  full ? tapeU64(t) : tapeU64(t) % 1_000_000n;

const buildSdfVectors = (): ReadonlyArray<string> => {
  const tape = makeTape({ seed: 0x9e37_79b9 });
  const out: Array<string> = [
    "nsq 2479700524 2479700524 2479700524",
    "nsq 2479700525 2479700525 2479700525",
    "sph 3 -4 12 9223372036854775821",
    "sph 3 -4 12 9223372036854775822",
    "sphsq 3037000500 0 0 3037000500",
    `box ${String(I64_MIN)} 0 0 ${String(I64_MAX)} 0 0`,
    "box 5 -6 2 2 2 2",
    "box 1 1 1 2 3 4",
    `plane ${String(I64_MAX)} 0 0 2 0 0 0`,
    `plane ${String(I64_MIN)} 0 0 -1 0 0 0`,
    "plane 2 3 4 0 1 0 -1",
    `sun ${String(I64_MIN)} ${String(I64_MIN)} 8`,
    `sun ${String(I64_MIN)} ${String(I64_MAX)} ${String(I64_MAX)}`,
    "sun 10 14 16",
    "sun 10 10 -4",
    "sun 10 20 8",
  ];
  for (const x of I64_EDGES) {
    const nx = -x === 1n << 63n ? I64_MIN : -x;
    out.push(
      `abs ${String(x)}`,
      `neg ${String(x)} ${String(nx)} 0`,
      `nsq ${String(x)} 0 0`,
      `tr ${String(x)} 0 0 1 -1 ${String(x)}`,
      `sub 0 ${String(x)}`,
      `un ${String(x)} ${String(I64_MAX)}`,
      `in ${String(x)} ${String(I64_MIN)}`
    );
  }
  for (const n of U64_EDGES) {
    out.push(
      `isqrt ${String(n)}`,
      `sphsq 3 -4 12 ${String(n)}`,
      `sph 3 -4 12 ${String(n)}`
    );
  }
  for (let i = 0; i < 20; i += 1) {
    const f = i % 2 === 1;
    const a = rngI(tape, f);
    const b = rngI(tape, f);
    const c = rngI(tape, f);
    const d = rngI(tape, f);
    const e = rngI(tape, f);
    const g = rngI(tape, f);
    const h = rngI(tape, f);
    const r = rngU(tape, f);
    out.push(
      `abs ${String(a)}`,
      `neg ${String(a)} ${String(b)} ${String(c)}`,
      `tr ${String(a)} ${String(b)} ${String(c)} ${String(d)} ${String(e)} ${String(g)}`,
      `isqrt ${String(r)}`,
      `nsq ${String(a)} ${String(b)} ${String(c)}`,
      `sphsq ${String(a)} ${String(b)} ${String(c)} ${String(r)}`,
      `sph ${String(a)} ${String(b)} ${String(c)} ${String(r)}`,
      `box ${String(a)} ${String(b)} ${String(c)} ${String(d)} ${String(e)} ${String(g)}`,
      `plane ${String(a)} ${String(b)} ${String(c)} ${String(d)} ${String(e)} ${String(g)} ${String(h)}`,
      `un ${String(a)} ${String(b)}`,
      `in ${String(a)} ${String(b)}`,
      `sub ${String(a)} ${String(b)}`,
      `sun ${String(a)} ${String(b)} ${String(c)}`
    );
  }
  return out;
};

const runCmd = (
  cmd: string,
  args: ReadonlyArray<string>,
  opts: { cwd: string; env?: NodeJS.ProcessEnv; input?: string }
): string => {
  const res = spawnSync(cmd, [...args], { encoding: "utf8", ...opts });
  if (res.error) throw res.error;
  if (res.status !== 0) {
    throw new Error(
      `${cmd} failed (${String(res.status)}): ${res.stderr}${res.stdout}`
    );
  }
  return res.stdout;
};

const leanEnv = (): NodeJS.ProcessEnv => ({
  ...process.env,
  ELAN_TOOLCHAIN: Str.trim(
    fs.readFileSync(join(LEAN_DIR, "lean-toolchain"), "utf8")
  ),
  PATH: `${join(process.env["ELAN_HOME"] ?? join(homedir(), ".elan"), "bin")}${delimiter}${process.env["PATH"] ?? ""}`,
});

const leanEval = (vectors: ReadonlyArray<string>): string => {
  const p = (s: string): string => (Str.startsWith("-")(s) ? `(${s})` : s);
  const v = (a: ReadonlyArray<string>, i: number): string =>
    `⟨${p(a[i] ?? "0")}, ${p(a[i + 1] ?? "0")}, ${p(a[i + 2] ?? "0")}⟩`;
  const body = Arr.map(vectors, (line) => {
    const [op, ...a] = Str.split(" ")(line);
    const expr = new Map<string, string>([
      ["abs", `fI (checkedAbs ${p(a[0] ?? "0")})`],
      ["neg", `fV (checkedNeg ${v(a, 0)})`],
      ["tr", `fV (checkedTranslate ${v(a, 0)} ${v(a, 3)})`],
      ["isqrt", `s!"{isqrt ${a[0] ?? "0"}}"`],
      ["nsq", `fN (checkedNormSq ${v(a, 0)})`],
      ["sphsq", `fI (checkedSdSphereSq ${v(a, 0)} ${a[3] ?? "0"})`],
      ["sph", `fI (checkedSdSphere ${v(a, 0)} ${a[3] ?? "0"})`],
      ["box", `fI (checkedSdBox ${v(a, 0)} ${v(a, 3)})`],
      ["plane", `fI (checkedSdPlane ${v(a, 0)} ${v(a, 3)} ${p(a[6] ?? "0")})`],
      ["un", `s!"{opUnion ${p(a[0] ?? "0")} ${p(a[1] ?? "0")}}"`],
      ["in", `s!"{opIntersect ${p(a[0] ?? "0")} ${p(a[1] ?? "0")}}"`],
      ["sub", `fI (checkedOpSubtract ${p(a[0] ?? "0")} ${p(a[1] ?? "0")})`],
      [
        "sun",
        `fI (checkedOpSmoothUnionApprox ${p(a[0] ?? "0")} ${p(a[1] ?? "0")} ${p(a[2] ?? "0")})`,
      ],
    ]);
    const e = expr.get(op);
    if (e === undefined) throw new Error(`unknown sdf op: ${op}`);
    return e;
  });
  return Arr.join(
    [
      "import proofseam.sdf",
      "open Proofseam.Sdf",
      'def fI : Option Int → String | none => "none" | some n => s!"some {n}"',
      'def fN : Option Nat → String | none => "none" | some n => s!"some {n}"',
      'def fV : Option Vec3 → String | none => "none" | some p => s!"some {p.x} {p.y} {p.z}"',
      `#eval (#[${Arr.join(body, ",\n")}] : Array String).forM IO.println`,
    ],
    "\n"
  );
};

const SHAPES = new Map(
  Arr.map(buildSdfVectors(), (v) => [Str.split(" ")(v)[0], v])
);
const OPS = Str.split(" ")(
  "abs neg tr isqrt nsq sphsq sph box plane un in sub sun"
);
const TRAILING = [
  "abs -5 trailing",
  ...Arr.flatMap(OPS, (op) =>
    Arr.map(["0", "trailing"], (token) => `${SHAPES.get(op) ?? op} ${token}`)
  ),
];

const resolveSdfBin = (): string => {
  const targetDir =
    process.env["CARGO_TARGET_DIR"] ?? join(ROOT, "rust", "target");
  const ext = process.platform === "win32" ? ".exe" : "";
  return join(targetDir, "debug", "examples", `sdf_eval${ext}`);
};

let cachedSdfBin: string | undefined;
const ensureSdfBin = (): string => {
  if (cachedSdfBin !== undefined && fs.existsSync(cachedSdfBin))
    return cachedSdfBin;
  runCmd(
    "cargo",
    [
      "build",
      "--quiet",
      "--manifest-path",
      join(ROOT, "rust", "Cargo.toml"),
      "--example",
      "sdf_eval",
    ],
    { cwd: ROOT }
  );
  cachedSdfBin = resolveSdfBin();
  return cachedSdfBin;
};

const ensureSdfOleanDir = (env: NodeJS.ProcessEnv): string => {
  const sdfLeanPath = join(LEAN_DIR, "proofseam", "sdf.lean");
  const toolchain = env["ELAN_TOOLCHAIN"] ?? "";
  const key = createHash("sha256")
    .update(toolchain)
    .update("\0")
    .update(fs.readFileSync(sdfLeanPath))
    .digest("hex");
  const dir = join(tmpdir(), `proofseam-sdf-olean-${key}`);
  const oleanFile = join(dir, "proofseam", "sdf.olean");
  if (fs.existsSync(oleanFile)) return dir;
  const stage = fs.mkdtempSync(join(tmpdir(), "proofseam-sdf-stage-"));
  const stageOlean = join(stage, "proofseam", "sdf.olean");
  fs.mkdirSync(join(stage, "proofseam"), { recursive: true });
  try {
    runCmd("lean", ["-o", stageOlean, sdfLeanPath], { cwd: LEAN_DIR, env });
    try {
      fs.renameSync(stage, dir);
    } catch {
      if (!fs.existsSync(oleanFile))
        throw new Error("failed to publish sdf.olean");
      fs.rmSync(stage, { recursive: true, force: true });
    }
  } catch (err) {
    fs.rmSync(stage, { recursive: true, force: true });
    throw err;
  }
  return dir;
};

describe("SDF Rust-Lean mechanical differential MBT", () => {
  beforeAll(() => {
    cachedSdfBin = undefined;
    ensureSdfBin();
  });

  it("matches compiled Rust sdf.rs against Lean proofseam.sdf across boundary, overflow, and tape vectors", () => {
    const vectors = buildSdfVectors();
    const sdfBin = ensureSdfBin();
    const rustOut = Str.split("\n")(
      Str.trim(
        runCmd(sdfBin, [], {
          cwd: ROOT,
          input: `${Arr.join(vectors, "\n")}\n`,
        })
      )
    );
    const env = leanEnv();
    const prebuiltDir = join(LEAN_DIR, ".lake", "build", "lib", "lean");
    const prebuiltOlean = join(prebuiltDir, "proofseam", "sdf.olean");
    const leanPathDir =
      process.env["PROOFSEAM_LEAN_PREBUILT"] === "1" &&
      fs.existsSync(prebuiltOlean)
        ? prebuiltDir
        : ensureSdfOleanDir(env);
    const existingLeanPath = env["LEAN_PATH"];
    const leanRunEnv: NodeJS.ProcessEnv = {
      ...env,
      LEAN_PATH:
        existingLeanPath !== undefined && existingLeanPath !== ""
          ? `${leanPathDir}${delimiter}${existingLeanPath}`
          : leanPathDir,
    };
    const leanOut = Str.split("\n")(
      Str.trim(
        runCmd("lean", ["--stdin"], {
          cwd: LEAN_DIR,
          env: leanRunEnv,
          input: leanEval(vectors),
        })
      )
    );
    expect(rustOut.length).toBe(vectors.length);
    expect(leanOut.length).toBe(vectors.length);
    const mismatches = Arr.flatMap(vectors, (vec, i) =>
      rustOut[i] === leanOut[i]
        ? []
        : [`${vec}: rust=${rustOut[i] ?? ""} lean=${leanOut[i] ?? ""}`]
    );
    expect(vectors.length).toBeGreaterThanOrEqual(350);
    expect(mismatches).toStrictEqual([]);
  }, 45_000);

  it.live("refuses a trailing token after every sdf_eval operation", () =>
    Effect.gen(function* () {
      const sdfBin = ensureSdfBin();
      const pending = new Set(TRAILING);
      let completed = 0;
      expect(SHAPES.size).toBe(OPS.length);
      const verdict = yield* checkTape({
        seed: 0x5d_f001,
        runs: pending.size,
        maxShrinks: 0,
        gen: (t) => t.pick([...pending]) ?? "",
        prop: (line) =>
          Effect.sync(() => {
            const res = spawnSync(sdfBin, [], {
              cwd: ROOT,
              encoding: "utf8",
              input: `${line}\n`,
            });
            expect([line, res.status, res.signal, res.stdout]).toStrictEqual([
              line,
              1,
              null,
              "",
            ]);
            pending.delete(line);
            completed += 1;
          }),
      });
      expect(verdict._tag, JSON.stringify(verdict)).toBe("Passed");
      expect([...pending]).toStrictEqual([]);
      expect(completed).toBe(27);
    })
  );
});
