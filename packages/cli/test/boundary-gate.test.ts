import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import {
  CLI_DIAGNOSTIC_CODES,
  evaluateBoundaryGate,
  explainCliDiagnostic,
  formatCliExplain,
  GateReport,
} from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { bin, run, tree } from "./cli-test-helpers.ts";

const gateFile = (dir: string, payload: unknown) => {
  const file = join(dir, "gate.json");
  fs.writeFileSync(file, `${JSON.stringify(payload)}\n`);
  return file;
};
const decodeGate = (out: string) =>
  S.decodeSync(S.fromJsonString(GateReport))(out);
const unwrap = <T, E>(r: Result.Result<T, E>): T =>
  Result.match(r, {
    onFailure: (e) => assert.fail(String(e)),
    onSuccess: (v) => v,
  });
const VerdictSchema = S.Struct({
  accepted: S.Boolean,
  violations: S.Array(S.Struct({ module: S.String, path: S.Array(S.String) })),
});
const verdictOf = (input: unknown) => S.decodeUnknownSync(VerdictSchema)(input);

const assuranceJson = (allowedExternalDeps: ReadonlyArray<string>) => {
  const manifest = unwrap(
    C.makeAssuranceManifest({
      moduleName: "Seam",
      specSources: [{ path: "lean/Seam.lean", digest: C.sha256Digest("spec") }],
      theorems: [{ name: "Seam.ok", digest: C.sha256Digest("thm") }],
      receiptDigest: C.sha256Digest("receipt"),
      artifacts: [
        { path: "src/seam.ts", role: "verified", digest: C.sha256Digest("a") },
      ],
      toolchain: {
        toolchain: "leanprover/lean4:v4.36.0",
        backend: "lean4",
        kernelVersion: "4.36.0",
      },
      allowedExternalDeps,
      assumptions: unwrap(
        C.makeAssumptionsLedger({
          status: "verified",
          sealed: true,
          entries: [
            {
              id: "ax-1",
              kind: "axiom",
              scope: "Seam",
              statement: "s",
              evidence: "e",
            },
          ],
        })
      ),
      intent: unwrap(C.makeIntentLedger([])),
      differentialVectors: [
        {
          caseId: S.decodeSync(C.CaseId)("c1"),
          digest: C.sha256Digest("v"),
        },
      ],
    })
  );
  return {
    digest: manifest.manifestDigest,
    text: `${JSON.stringify(manifest)}\n`,
  };
};

describe("proofseam gate boundary", () => {
  it.effect(
    "accepts sealed seams and fails closed on unverified re-exports",
    () =>
      E.gen(function* () {
        const root = tree({
          "package.json": JSON.stringify({
            name: "ws",
            workspaces: ["packages/*"],
          }),
          "packages/math/package.json": JSON.stringify({
            name: "@clean/math",
            exports: { ".": { bun: "./src/index.ts" } },
          }),
          "packages/math/src/index.ts": 'export { scale } from "./impl.ts";\n',
          "packages/math/src/impl.ts":
            'import type { T } from "types-only";\nexport const decoy = "Date.now() eval(1) 0.5";\nexport const scale = (a: bigint, b: bigint): bigint => (a * b) / 10_000n;\nexport type R = T;\n',
          "src/a.ts":
            'import { b } from "./b.ts";\nexport const a = (n: number) => n + b;\n',
          "src/b.ts":
            'import { a } from "./a.ts";\nexport const b = 7;\nexport const use = () => a(1);\n',
          "src/seam.ts":
            'import { scale } from "@clean/math";\nimport { a } from "./a.ts";\nexport const run = (x: bigint) => scale(x, 25n) + BigInt(a(3));\n',
        });
        const file = gateFile(root, {
          cwd: root,
          roots: ["src/seam.ts"],
          seamDependencies: { require: true },
        });
        const first = yield* run(["gate", "boundary", file, "--json"]);
        const second = yield* run(["gate", "boundary", file, "--json"]);
        assert.strictEqual(first.exitCode, 0, first.output);
        assert.strictEqual(second.output, first.output);
        const v = verdictOf(decodeGate(first.output).verdict);
        assert.isTrue(v.accepted);
        assert.deepStrictEqual(v.violations, []);

        const bad = tree({
          "package.json": JSON.stringify({
            name: "ws2",
            workspaces: { packages: ["packages/*"] },
          }),
          "packages/shared/package.json": JSON.stringify({
            name: "@acme/shared",
            exports: "./src/index.ts",
          }),
          "packages/shared/src/index.ts": 'export * from "./re.ts";\n',
          "packages/shared/src/re.ts": 'export { m } from "unverified-pkg";\n',
          "src/barrel.ts": 'export * as shared from "@acme/shared";\n',
          "src/seam.ts":
            'import { shared } from "./barrel.ts";\nexport const run = () => shared.m();\n',
        });
        const r = yield* run([
          "gate",
          "boundary",
          gateFile(bad, {
            cwd: bad,
            roots: ["src/seam.ts"],
            seamDependencies: { require: true },
          }),
          "--json",
        ]);
        assert.strictEqual(r.exitCode, 2);
        const bv = verdictOf(decodeGate(r.output).verdict);
        assert.isFalse(bv.accepted);
        assert.strictEqual(bv.violations[0]?.module, "unverified-pkg");
        assert.strictEqual(bv.violations[0]?.path.length, 5);
      })
  );

  it("fails closed on verifiedModules, unresolved imports, symlinks, and unsafe tags", () => {
    const outside = tree({ "escape.ts": "export const leaked = 1;\n" });
    const local = tree({
      "src/seam.ts":
        'import { helper } from "./helper.ts";\nexport const x = helper;\n',
      "src/helper.ts": "export const helper = 42;\n",
      "src/broken.ts":
        'import { nope } from "./missing.ts";\nexport const y = nope;\n',
      "src/esc.ts":
        'import { leaked } from "./link.ts";\nexport const z = leaked;\n',
    });
    fs.symlinkSync(join(outside, "escape.ts"), join(local, "src/link.ts"));
    const evaluate = (
      roots: readonly [string, ...Array<string>],
      verifiedModules?: ReadonlyArray<string>
    ) =>
      unwrap(
        evaluateBoundaryGate({
          cwd: local,
          roots,
          seamDependencies: { require: true },
          ...(verifiedModules === undefined ? {} : { verifiedModules }),
        })
      );
    assert.isFalse(evaluate(["src/seam.ts"], []).accepted);
    assert.isTrue(evaluate(["src/seam.ts"], ["src/helper.ts"]).accepted);
    assert.isFalse(evaluate(["src/esc.ts"]).accepted);
    const tags: ReadonlyArray<readonly [string, string]> = [
      ["export const t = () => Date.now();\n", "PROOFSEAM_NONDETERMINISM"],
      [
        "export const f = (x: number) => x * 0.05;\n",
        "PROOFSEAM_FLOAT_ARITHMETIC",
      ],
      ["export const run = (s: string) => eval(s);\n", "PROOFSEAM_UNSAFE_CODE"],
    ];
    for (const [leafSource, expected] of tags) {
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
      assert.isFalse(v.accepted, leafSource);
      assert.isTrue(A.some(v.diagnostics, (d) => d.code === expected));
    }
  });

  it("enforces assurance pinning, tamper rejection, and stdin input", () => {
    const { digest, text } = assuranceJson([
      "pinned-external",
      "src/adapter.ts",
    ]);
    const root = tree({
      "assurance.json": text,
      "src/seam.ts":
        'import { ext } from "pinned-external";\nimport { clock } from "./adapter.ts";\nexport const run = () => [ext, clock()];\n',
      "src/adapter.ts": "export const clock = () => Date.now();\n",
    });
    const evaluate = (input: Parameters<typeof evaluateBoundaryGate>[0]) =>
      unwrap(evaluateBoundaryGate(input));
    const ok = evaluate({
      cwd: root,
      roots: ["src/seam.ts"],
      seamDependencies: {
        require: true,
        allow: ["pinned-external", "src/adapter.ts"],
      },
      assurancePath: "assurance.json",
    });
    assert.isTrue(ok.accepted);
    const unpinned = evaluate({
      cwd: root,
      roots: ["src/seam.ts"],
      seamDependencies: {
        require: true,
        allow: ["pinned-external", "src/adapter.ts", "rogue-pkg"],
      },
      assurancePath: "assurance.json",
    });
    assert.isFalse(unpinned.accepted);
    assert.isTrue(
      A.some(
        unpinned.diagnostics,
        (d) => d.code === "PROOFSEAM_UNPINNED_ALLOWLIST"
      )
    );
    const tampered = tree({
      "assurance.json": Str.replace(digest, C.sha256Digest("forged"))(text),
      "src/seam.ts": "export const ok = 1;\n",
    });
    const rejected = evaluateBoundaryGate({
      cwd: tampered,
      roots: ["src/seam.ts"],
      seamDependencies: { require: true },
      assurancePath: "assurance.json",
    });
    assert.isTrue(Result.isFailure(rejected));
    const pass = bin({
      args: ["gate", "boundary", "-"],
      input: JSON.stringify({
        cwd: root,
        roots: ["src/seam.ts"],
        seamDependencies: {
          require: true,
          allow: ["pinned-external", "src/adapter.ts"],
        },
        assurancePath: "assurance.json",
      }),
    });
    assert.strictEqual(pass.status, 0, pass.stderr);
    assert.isTrue(decodeGate(pass.stdout).ok);
  });

  it("explains every diagnostic and routes witness explain consistently", () => {
    for (const code of CLI_DIAGNOSTIC_CODES) {
      const recipe = explainCliDiagnostic(code);
      assert.isTrue(Option.isSome(recipe), code);
      if (Option.isSome(recipe)) {
        const rendered = formatCliExplain(recipe.value);
        assert.isTrue(
          Str.includes(code)(rendered) && Str.includes("Before:")(rendered)
        );
      }
    }
    const sample = "PROOFSEAM_FLOAT_ARITHMETIC";
    const recipe = explainCliDiagnostic(sample);
    if (Option.isNone(recipe)) assert.fail("missing recipe");
    const proc = bin({ args: ["witness", "explain", sample] });
    assert.strictEqual(proc.status, 0, proc.stderr);
    assert.strictEqual(proc.stdout, `${formatCliExplain(recipe.value)}\n`);
  });
});
