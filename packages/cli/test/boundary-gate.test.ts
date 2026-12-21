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
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as H from "./cli-test-helpers.ts";

const decG = H.decJson(GateReport);
const vOf = S.decodeUnknownSync(
  S.Struct({
    accepted: S.Boolean,
    violations: S.Array(
      S.Struct({ module: S.String, path: S.Array(S.String) })
    ),
  })
);
const ev = (i: Parameters<typeof evaluateBoundaryGate>[0]) =>
  H.must(evaluateBoundaryGate(i));
const req = { require: true };
const assurance = (allowedExternalDeps: ReadonlyArray<string>) => {
  const m = H.must(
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
      assumptions: H.must(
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
      intent: H.must(C.makeIntentLedger([])),
      differentialVectors: [
        { caseId: S.decodeSync(C.CaseId)("c1"), digest: C.sha256Digest("v") },
      ],
    })
  );
  return { digest: m.manifestDigest, text: `${JSON.stringify(m)}\n` };
};

describe("proofseam gate boundary", () => {
  it.effect(
    "accepts sealed seams and fails closed on unverified re-exports",
    () =>
      E.gen(function* () {
        const root = H.tree({
          "package.json": '{"name":"ws","workspaces":["packages/*"]}',
          "packages/math/package.json":
            '{"name":"@clean/math","exports":{".":{"bun":"./src/index.ts"}}}',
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
        const f = H.writeJson({
          root,
          rel: "g.json",
          value: { cwd: root, roots: ["src/seam.ts"], seamDependencies: req },
        });
        const r1 = yield* H.run(["gate", "boundary", f, "--json"]);
        const r2 = yield* H.run(["gate", "boundary", f, "--json"]);
        assert.isTrue(r1.exitCode === 0 && r2.output === r1.output, r1.output);
        const v = vOf(decG(r1.output).verdict);
        H.ok(v.accepted && v.violations.length === 0);

        const bad = H.tree({
          "package.json":
            '{"name":"ws2","workspaces":{"packages":["packages/*"]}}',
          "packages/shared/package.json":
            '{"name":"@acme/shared","exports":"./src/index.ts"}',
          "packages/shared/src/index.ts": 'export * from "./re.ts";\n',
          "packages/shared/src/re.ts": 'export { m } from "unverified-pkg";\n',
          "src/barrel.ts": 'export * as shared from "@acme/shared";\n',
          "src/seam.ts":
            'import { shared } from "./barrel.ts";\nexport const run = () => shared.m();\n',
        });
        const bf = H.writeJson({
          root: bad,
          rel: "g.json",
          value: { cwd: bad, roots: ["src/seam.ts"], seamDependencies: req },
        });
        const r = yield* H.run(["gate", "boundary", bf, "--json"]);
        const bv = vOf(decG(r.output).verdict);
        H.ok(
          r.exitCode === 2 &&
            !bv.accepted &&
            bv.violations[0]?.module === "unverified-pkg" &&
            bv.violations[0].path.length === 5
        );
      })
  );

  it("fails closed on verifiedModules, unresolved imports, symlinks, and unsafe tags", () => {
    const out = H.tree({ "escape.ts": "export const leaked = 1;\n" });
    const loc = H.tree({
      "src/seam.ts":
        'import { helper } from "./helper.ts";\nexport const x = helper;\n',
      "src/helper.ts": "export const helper = 42;\n",
      "src/broken.ts":
        'import { nope } from "./missing.ts";\nexport const y = nope;\n',
      "src/esc.ts":
        'import { leaked } from "./link.ts";\nexport const z = leaked;\n',
    });
    fs.symlinkSync(join(out, "escape.ts"), join(loc, "src/link.ts"));
    const chk = (
      roots: readonly [string, ...Array<string>],
      vm?: ReadonlyArray<string>
    ) =>
      ev({
        cwd: loc,
        roots,
        seamDependencies: req,
        ...(vm ? { verifiedModules: vm } : {}),
      }).accepted;
    H.ok(
      !chk(["src/seam.ts"], []) &&
        chk(["src/seam.ts"], ["src/helper.ts"]) &&
        !chk(["src/esc.ts"])
    );
    for (const [leaf, exp] of [
      ["export const t = () => Date.now();\n", "PROOFSEAM_NONDETERMINISM"],
      [
        "export const f = (x: number) => x * 0.05;\n",
        "PROOFSEAM_FLOAT_ARITHMETIC",
      ],
      ["export const run = (s: string) => eval(s);\n", "PROOFSEAM_UNSAFE_CODE"],
    ] as const) {
      const r = H.tree({
        "src/seam.ts": 'export { x } from "./b.ts";\n',
        "src/b.ts": 'export * from "./l.ts";\nexport const x = 1;\n',
        "src/l.ts": leaf,
      });
      const v = ev({ cwd: r, roots: ["src/seam.ts"], seamDependencies: req });
      assert.isTrue(
        !v.accepted && A.some(v.diagnostics, (d) => d.code === exp),
        leaf
      );
    }
  });

  it("enforces assurance pinning, tamper rejection, and stdin input", () => {
    const { digest, text } = assurance(["pinned-external", "src/adapter.ts"]);
    const root = H.tree({
      "assurance.json": text,
      "src/seam.ts":
        'import { ext } from "pinned-external";\nimport { clock } from "./adapter.ts";\nexport const run = () => [ext, clock()];\n',
      "src/adapter.ts": "export const clock = () => Date.now();\n",
    });
    const bi = {
      cwd: root,
      roots: ["src/seam.ts"] as const,
      assurancePath: "assurance.json",
    };
    const allow = ["pinned-external", "src/adapter.ts"];
    H.ok(ev({ ...bi, seamDependencies: { require: true, allow } }).accepted);
    const unp = ev({
      ...bi,
      seamDependencies: { require: true, allow: [...allow, "rogue-pkg"] },
    });
    H.ok(
      !unp.accepted &&
        A.some(
          unp.diagnostics,
          (d) => d.code === "PROOFSEAM_UNPINNED_ALLOWLIST"
        )
    );
    const tam = H.tree({
      "assurance.json": T.replace(digest, C.sha256Digest("forged"))(text),
      "src/seam.ts": "export const ok = 1;\n",
    });
    H.ok(
      R.isFailure(
        evaluateBoundaryGate({
          cwd: tam,
          roots: ["src/seam.ts"],
          seamDependencies: req,
          assurancePath: "assurance.json",
        })
      )
    );
    const p = H.bin({
      args: ["gate", "boundary", "-"],
      input: JSON.stringify({
        ...bi,
        seamDependencies: { require: true, allow },
      }),
    });
    assert.isTrue(p.status === 0 && decG(p.stdout).ok, p.stderr);
  });

  it("explains every diagnostic and routes witness explain consistently", () => {
    for (const code of CLI_DIAGNOSTIC_CODES) {
      const r = explainCliDiagnostic(code);
      assert.isTrue(O.isSome(r), code);
      if (O.isSome(r)) {
        const s = formatCliExplain(r.value);
        H.ok(H.has({ s, sub: code }) && H.has({ s, sub: "Before:" }));
      }
    }
    const sample = "PROOFSEAM_FLOAT_ARITHMETIC";
    const r = explainCliDiagnostic(sample);
    if (O.isNone(r)) assert.fail("missing recipe");
    const p = H.bin({ args: ["witness", "explain", sample] });
    assert.isTrue(
      p.status === 0 && p.stdout === `${formatCliExplain(r.value)}\n`,
      p.stderr
    );
  });
});
