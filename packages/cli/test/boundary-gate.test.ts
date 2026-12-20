import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { afterEach, assert, describe, it } from "@effect/vitest";
import {
  CLI_DIAGNOSTIC_CODES,
  evaluateBoundaryGate,
  explainCliDiagnostic,
  formatCliExplain,
  GateReport,
  runCli,
} from "@proofseam/cli";
import * as C from "@proofseam/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Option from "effect/Option";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const REPO = fileURLToPath(new URL("../../..", import.meta.url));
const CLI = fileURLToPath(new URL("../src/cli.ts", import.meta.url));

const roots: Array<string> = [];
afterEach(() => {
  for (const r of roots.splice(0))
    fs.rmSync(r, { recursive: true, force: true });
});

const tree = (files: Record<string, string>) => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-bg-")));
  roots.push(root);
  for (const [rel, text] of Rec.toEntries(files)) {
    fs.mkdirSync(dirname(join(root, rel)), { recursive: true });
    fs.writeFileSync(join(root, rel), text);
  }
  return root;
};

const bin = (args: ReadonlyArray<string>, input?: string) =>
  spawnSync("bun", [CLI, ...args], {
    encoding: "utf8",
    cwd: REPO,
    ...(input === undefined ? {} : { input }),
    timeout: 60_000,
  });

const gateFile = (dir: string, payload: unknown, name = "gate.json") => {
  const file = join(dir, name);
  fs.writeFileSync(file, `${JSON.stringify(payload)}\n`);
  return file;
};

const decodeGate = (out: string) =>
  S.decodeSync(S.fromJsonString(GateReport))(out);

const BoundaryVerdictSchema = S.Struct({
  accepted: S.Boolean,
  reachable: S.Array(S.String),
  allowlist: S.Array(S.String),
  assuranceDigest: S.NullOr(S.String),
  violations: S.Array(
    S.Struct({
      module: S.String,
      tag: S.String,
      path: S.Array(S.String),
    })
  ),
  diagnostics: S.Array(
    S.Struct({
      code: S.String,
      severity: S.Literal("error"),
      file: S.String,
      line: S.optionalKey(S.Number),
      message: S.String,
      path: S.Array(S.String),
    })
  ),
  refusals: S.Array(S.Struct({ check: S.String, reason: S.String })),
});
const verdictOf = (v: unknown) => S.decodeUnknownSync(BoundaryVerdictSchema)(v);

const unwrap = <T, E>(r: Result.Result<T, E>): T =>
  Result.match(r, {
    onFailure: (e) => assert.fail(String(e)),
    onSuccess: (v) => v,
  });

const makeAssuranceJson = (allowedExternalDeps: ReadonlyArray<string>) => {
  const assumptions = unwrap(
    C.makeAssumptionsLedger({
      status: "verified",
      sealed: true,
      entries: [
        {
          id: "ax-1",
          kind: "axiom",
          scope: "Seam",
          statement: "pure integer boundary",
          evidence: "kernel-checked",
        },
      ],
    })
  );
  const intent = unwrap(C.makeIntentLedger([]));
  const manifest = unwrap(
    C.makeAssuranceManifest({
      moduleName: "Seam",
      specSources: [{ path: "lean/Seam.lean", digest: C.sha256Digest("spec") }],
      theorems: [{ name: "Seam.ok", digest: C.sha256Digest("thm") }],
      receiptDigest: C.sha256Digest("receipt"),
      artifacts: [
        {
          path: "src/seam.ts",
          role: "verified",
          digest: C.sha256Digest("art"),
        },
      ],
      toolchain: {
        toolchain: "leanprover/lean4:v4.36.0",
        backend: "lean4",
        kernelVersion: "4.36.0",
      },
      allowedExternalDeps,
      assumptions,
      intent,
      differentialVectors: [
        {
          caseId: S.decodeSync(C.CaseId)("c1"),
          digest: C.sha256Digest("vec-1"),
        },
      ],
    })
  );
  return {
    digest: manifest.manifestDigest,
    text: `${JSON.stringify(manifest)}\n`,
  };
};

describe("proofseam gate boundary (seamDependencies)", () => {
  it.effect(
    "accepts clean sealed seams across workspace re-exports without string or type-only false positives",
    () =>
      E.gen(function* () {
        const root = tree({
          "package.json": JSON.stringify({
            name: "clean-ws",
            workspaces: ["packages/*"],
          }),
          "packages/math/package.json": JSON.stringify({
            name: "@clean/math",
            exports: { ".": { bun: "./src/index.ts" } },
          }),
          "packages/math/src/index.ts":
            'export { scaleBps } from "./impl.ts";\n',
          "packages/math/src/impl.ts": A.join(
            [
              'import type { UntrustedType } from "unverified-types-only";',
              'export const decoy = "Date.now() Math.random() eval(1) 0.5";',
              "export const scaleBps = (amount: bigint, bps: bigint): bigint => (amount * bps) / 10_000n;",
              "export type Ref = UntrustedType;",
              "",
            ],
            "\n"
          ),
          "src/cycle-a.ts":
            'import { bVal } from "./cycle-b.ts";\nexport const aVal = (n: number) => n + bVal;\n',
          "src/cycle-b.ts":
            'import { aVal } from "./cycle-a.ts";\nexport const bVal = 7;\nexport const useA = () => aVal(1);\n',
          "src/seam.ts": A.join(
            [
              'import { scaleBps } from "@clean/math";',
              'import { aVal } from "./cycle-a.ts";',
              "export const runSeam = (x: bigint) => scaleBps(x, 25n) + BigInt(aVal(3));",
              "",
            ],
            "\n"
          ),
        });
        const input = {
          cwd: root,
          roots: ["src/seam.ts"],
          seamDependencies: { require: true },
        };
        const file = gateFile(root, input);
        const first = yield* runCli(["gate", "boundary", file, "--json"]);
        assert.strictEqual(first.exitCode, 0, first.output);
        const second = yield* runCli(["gate", "boundary", file, "--json"]);
        assert.strictEqual(second.output, first.output);
        const report = decodeGate(first.output);
        assert.isTrue(report.ok);
        assert.isNull(report.error);
        const verdict = verdictOf(report.verdict);
        assert.isTrue(verdict.accepted);
        assert.deepStrictEqual(verdict.violations, []);
        assert.deepStrictEqual(verdict.diagnostics, []);
        assert.deepStrictEqual(verdict.refusals, []);
        assert.isTrue(
          A.contains(verdict.reachable, "packages/math/src/impl.ts")
        );
        assert.isTrue(A.contains(verdict.reachable, "src/cycle-b.ts"));
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "fails closed on transitive unverified re-exports across local barrels and workspace packages",
    () =>
      E.gen(function* () {
        const root = tree({
          "package.json": JSON.stringify({
            name: "reexport-ws",
            workspaces: { packages: ["packages/*"] },
          }),
          "packages/shared/package.json": JSON.stringify({
            name: "@acme/shared",
            exports: "./src/index.ts",
          }),
          "packages/shared/src/index.ts": 'export * from "./reexport.ts";\n',
          "packages/shared/src/reexport.ts":
            'export { mystery } from "unverified-external-pkg";\n',
          "src/barrel.ts": 'export * as shared from "@acme/shared";\n',
          "src/seam.ts":
            'import { shared } from "./barrel.ts";\nexport const run = () => shared.mystery();\n',
        });
        const r = yield* runCli([
          "gate",
          "boundary",
          gateFile(root, {
            cwd: root,
            roots: ["src/seam.ts"],
            seamDependencies: { require: true },
          }),
          "--json",
        ]);
        assert.strictEqual(r.exitCode, 2);
        const report = decodeGate(r.output);
        assert.isFalse(report.ok);
        const verdict = verdictOf(report.verdict);
        assert.isFalse(verdict.accepted);
        assert.deepStrictEqual(verdict.violations, [
          {
            module: "unverified-external-pkg",
            tag: "uninspected",
            path: [
              "src/seam.ts",
              "src/barrel.ts",
              "packages/shared/src/index.ts",
              "packages/shared/src/reexport.ts",
              "unverified-external-pkg",
            ],
          },
        ]);
        assert.strictEqual(
          verdict.diagnostics[0]?.code,
          "PROOFSEAM_UNVERIFIED_DEPENDENCY"
        );
      }).pipe(E.provide(NodeServices.layer))
  );

  it("fails closed on verifiedModules omissions, unresolved imports, and symlink escapes", () => {
    const outside = tree({ "escape.ts": "export const leaked = 1;\n" });
    const root = tree({
      "src/seam.ts":
        'import { helper } from "./helper.ts";\nexport const x = helper;\n',
      "src/helper.ts": "export const helper = 42;\n",
      "src/broken.ts":
        'import { nope } from "./missing.ts";\nexport const y = nope;\n',
      "src/esc.ts":
        'import { leaked } from "./link.ts";\nexport const z = leaked;\n',
    });
    fs.symlinkSync(join(outside, "escape.ts"), join(root, "src/link.ts"));

    const unverified = unwrap(
      evaluateBoundaryGate({
        cwd: root,
        roots: ["src/seam.ts"],
        seamDependencies: { require: true },
        verifiedModules: [],
      })
    );
    assert.isFalse(unverified.accepted);
    assert.strictEqual(
      unverified.diagnostics[0]?.code,
      "PROOFSEAM_UNVERIFIED_DEPENDENCY"
    );
    assert.strictEqual(unverified.violations[0]?.module, "src/helper.ts");

    const verified = unwrap(
      evaluateBoundaryGate({
        cwd: root,
        roots: ["src/seam.ts"],
        seamDependencies: { require: true },
        verifiedModules: ["src/helper.ts"],
      })
    );
    assert.isTrue(verified.accepted);

    const missing = unwrap(
      evaluateBoundaryGate({
        cwd: root,
        roots: ["src/broken.ts"],
        seamDependencies: { require: true },
      })
    );
    assert.isFalse(missing.accepted);
    assert.strictEqual(
      missing.diagnostics[0]?.code,
      "PROOFSEAM_UNVERIFIED_DEPENDENCY"
    );

    const escaped = unwrap(
      evaluateBoundaryGate({
        cwd: root,
        roots: ["src/esc.ts"],
        seamDependencies: { require: true },
      })
    );
    assert.isFalse(escaped.accepted);
    assert.strictEqual(
      escaped.diagnostics[0]?.code,
      "PROOFSEAM_UNVERIFIED_DEPENDENCY"
    );
  });

  it("fails closed on transitive nondeterministic globals, float arithmetic, and unsafe code", () => {
    const cases: ReadonlyArray<readonly [string, string, string]> = [
      [
        "date-now",
        "export const t = () => Date.now();\n",
        "PROOFSEAM_NONDETERMINISM",
      ],
      [
        "math-random",
        "export const r = () => globalThis.Math.random();\n",
        "PROOFSEAM_NONDETERMINISM",
      ],
      [
        "aliased-nondet",
        "const now = Date.now;\nexport const t = () => now();\n",
        "PROOFSEAM_NONDETERMINISM",
      ],
      [
        "new-date-and-env",
        "export const d = () => new Date();\nexport const e = process.env.NODE_ENV;\n",
        "PROOFSEAM_NONDETERMINISM",
      ],
      [
        "float-literal",
        "export const fee = (x: number) => x * 0.05;\n",
        "PROOFSEAM_FLOAT_ARITHMETIC",
      ],
      [
        "float-division",
        "export const half = (x: number) => x / 2;\n",
        "PROOFSEAM_FLOAT_ARITHMETIC",
      ],
      [
        "float-math",
        "export const root = (x: number) => Math.sqrt(x);\n",
        "PROOFSEAM_FLOAT_ARITHMETIC",
      ],
      [
        "unsafe-eval",
        "export const run = (s: string) => eval(s);\n",
        "PROOFSEAM_UNSAFE_CODE",
      ],
      [
        "unsafe-new-function",
        'export const fn = new Function("x", "return x");\n',
        "PROOFSEAM_UNSAFE_CODE",
      ],
      [
        "unsafe-dynamic-import",
        "export const load = (p: string) => import(p);\n",
        "PROOFSEAM_UNSAFE_CODE",
      ],
    ];
    for (const [label, leafSource, expectedCode] of cases) {
      const root = tree({
        "src/seam.ts": 'export { x } from "./barrel.ts";\n',
        "src/barrel.ts": 'export * from "./leaf.ts";\nexport const x = 1;\n',
        "src/leaf.ts": leafSource,
      });
      const v = unwrap(
        evaluateBoundaryGate({
          cwd: root,
          roots: ["src/seam.ts"],
          seamDependencies: { require: true },
        })
      );
      assert.isFalse(v.accepted, label);
      assert.isTrue(
        A.some(v.diagnostics, (d) => d.code === expectedCode),
        `${label}: ${JSON.stringify(v.diagnostics)}`
      );
      assert.deepStrictEqual(
        v.violations[0]?.path,
        ["src/seam.ts", "src/barrel.ts", "src/leaf.ts"],
        label
      );
    }
  });

  it("enforces explicit allowlist pinning against assurance.json and still traverses allowlisted intermediaries", () => {
    const { digest, text } = makeAssuranceJson([
      "pinned-external",
      "src/adapter.ts",
    ]);
    const root = tree({
      "assurance.json": text,
      "src/seam.ts":
        'import { ext } from "pinned-external";\nimport { clock } from "./adapter.ts";\nexport const run = () => [ext, clock()];\n',
      "src/adapter.ts": "export const clock = () => Date.now();\n",
      "src/leaky-seam.ts":
        'import { bad } from "./leaky-adapter.ts";\nexport const y = bad;\n',
      "src/leaky-adapter.ts":
        'import { hidden } from "unpinned-dep";\nexport const bad = () => [Date.now(), hidden];\n',
    });

    const pinnedOk = unwrap(
      evaluateBoundaryGate({
        cwd: root,
        roots: ["src/seam.ts"],
        seamDependencies: {
          require: true,
          allow: ["pinned-external", "src/adapter.ts"],
        },
        assurancePath: "assurance.json",
      })
    );
    assert.isTrue(pinnedOk.accepted);
    assert.strictEqual(pinnedOk.assuranceDigest, digest);
    assert.deepStrictEqual(pinnedOk.violations, []);

    const unpinnedFail = unwrap(
      evaluateBoundaryGate({
        cwd: root,
        roots: ["src/seam.ts"],
        seamDependencies: {
          require: true,
          allow: ["pinned-external", "src/adapter.ts", "rogue-pkg"],
        },
        assurancePath: "assurance.json",
      })
    );
    assert.isFalse(unpinnedFail.accepted);
    assert.isTrue(
      A.some(
        unpinnedFail.diagnostics,
        (d) => d.code === "PROOFSEAM_UNPINNED_ALLOWLIST"
      )
    );

    const traverseThrough = unwrap(
      evaluateBoundaryGate({
        cwd: root,
        roots: ["src/leaky-seam.ts"],
        seamDependencies: {
          require: true,
          allow: ["src/leaky-adapter.ts"],
        },
      })
    );
    assert.isFalse(traverseThrough.accepted);
    assert.deepStrictEqual(traverseThrough.violations, [
      {
        module: "unpinned-dep",
        tag: "uninspected",
        path: ["src/leaky-seam.ts", "src/leaky-adapter.ts", "unpinned-dep"],
      },
    ]);

    const tamperedRoot = tree({
      "assurance.json": Str.replace(digest, C.sha256Digest("forged"))(text),
      "src/seam.ts": "export const ok = 1;\n",
    });
    const tampered = evaluateBoundaryGate({
      cwd: tamperedRoot,
      roots: ["src/seam.ts"],
      seamDependencies: { require: true },
      assurancePath: "assurance.json",
    });
    assert.isTrue(Result.isFailure(tampered));

    const stdinPass = bin(
      ["gate", "boundary", "-"],
      JSON.stringify({
        cwd: root,
        roots: ["src/seam.ts"],
        seamDependencies: {
          require: true,
          allow: ["pinned-external", "src/adapter.ts"],
        },
        assurancePath: "assurance.json",
      })
    );
    assert.strictEqual(stdinPass.status, 0, stdinPass.stderr);
    assert.isTrue(decodeGate(stdinPass.stdout).ok);
  });
});

describe("PROOFSEAM_* explain diagnostics", () => {
  it("resolves every stable PROOFSEAM_* diagnostic code with deterministic Before -> After recipes", () => {
    assert.isAtLeast(CLI_DIAGNOSTIC_CODES.length, 8);
    for (const code of CLI_DIAGNOSTIC_CODES) {
      const recipe = explainCliDiagnostic(code);
      assert.isTrue(Option.isSome(recipe), code);
      if (Option.isSome(recipe)) {
        const rendered = formatCliExplain(recipe.value);
        assert.isTrue(Str.includes(code)(rendered), code);
        assert.isTrue(Str.includes("Before:")(rendered), code);
        assert.isTrue(Str.includes("After:")(rendered), code);

        const proc1 = bin(["witness", "explain", code]);
        const proc2 = bin(["witness", "explain", code]);
        assert.strictEqual(proc1.status, 0, `${code}: ${proc1.stderr}`);
        assert.strictEqual(proc1.stderr, "");
        assert.strictEqual(proc1.stdout, `${rendered}\n`);
        assert.strictEqual(proc2.stdout, proc1.stdout);
      }
    }

    assert.isTrue(
      Option.isNone(explainCliDiagnostic("PROOFSEAM_UNKNOWN_CODE"))
    );
    const unknown = bin(["witness", "explain", "PROOFSEAM_UNKNOWN_CODE"]);
    assert.strictEqual(unknown.status, 1);
    assert.strictEqual(unknown.stdout, "");
    assert.isTrue(
      Str.includes("Unknown diagnostic: PROOFSEAM_UNKNOWN_CODE")(
        unknown.stderr
      ),
      unknown.stderr
    );
  });
});
