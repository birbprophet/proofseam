import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { afterAll, assert, beforeAll, describe, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";

import { findBinary, LIVE_MODE, NS, okVal, vh } from "./verifier-harness.ts";

const eq = assert.strictEqual;
const [nanodaBin, conRonBin, conLecheBin] = [
  findBinary("nanoda_bin"),
  findBinary("con-ron"),
  findBinary("con-leche"),
];
const req = (m: string, r: string): V.VerifyRequest => ({
  moduleName: m,
  specHash: "unpinned",
  sourcePath: `${r}.lean`,
});
const pair = (
  kind: "con-ron" | "con-leche",
  command: string
): ReadonlyArray<V.IndependentKernelChecker> => [
  {
    kind: "nanoda",
    kernelId: "nanoda-1",
    kernelFamily: "nanoda",
    command: nanodaBin ?? "",
    tcbLoc: 900,
    jobs: 4,
  },
  {
    kind,
    kernelId: `${kind}-1`,
    kernelFamily: kind,
    command,
    tcbLoc: 1200,
    jobs: 4,
  },
];
let dir = "";
let cache: V.LeanDriverCache;
let okE: Q.LeanExportArtifact,
  introE: Q.LeanExportArtifact,
  helperE: Q.LeanExportArtifact;
let mmE: Q.LeanExportArtifact,
  defOkE: Q.LeanExportArtifact,
  defAltE: Q.LeanExportArtifact,
  emE: Q.LeanExportArtifact;
const runV = (
  checkers: ReadonlyArray<V.IndependentKernelChecker>,
  r: V.VerifyRequest,
  ov: Partial<V.IndependentKernelVerifierConfig> = {}
) =>
  Effect.exit(
    Effect.flatMap(V.VerifierBackend, (b) => b.verifyModule(r)).pipe(
      Effect.provide(
        V.makeIndependentKernelVerifierLayer({
          projectDir: dir,
          workspaceDir: dir,
          sandboxMode: LIVE_MODE,
          driverCache: cache,
          checkers,
          ...ov,
        }).pipe(Layer.provide(NS))
      )
    )
  );
const rej = (
  checkers: ReadonlyArray<V.IndependentKernelChecker>,
  r: V.VerifyRequest,
  code: V.VerifierDiagnosticCode,
  ov: Partial<V.IndependentKernelVerifierConfig> = {},
  re?: RegExp
) =>
  Effect.map(runV(checkers, r, ov), (e) => {
    vh.failCode(e, code, re, "independent-kernel");
    assert.isTrue(e._tag === "Failure");
  });

describe.skipIf(nanodaBin === undefined || conRonBin === undefined)(
  "@proofseam/core/verifier live independent-kernel quorum (#20 Layer C)",
  () => {
    beforeAll(() => {
      cache = V.makeLeanDriverCache();
      dir = mkdtempSync(join(tmpdir(), "ps-ik-live-"));
      vh.writeFiles(dir, [
        ["ps/ok.lean", "theorem t : True := trivial\n"],
        ["ps/oki.lean", "theorem t : True := True.intro\n"],
        [
          "ps/okh.lean",
          "theorem t : True := by\n  have h : True := trivial\n  exact h\n",
        ],
        ["ps/mm.lean", "theorem t : 1 = 1 := rfl\n"],
        ["ps/defok.lean", "def p : Prop := True\ntheorem t : p := trivial\n"],
        ["ps/defalt.lean", "def p : Prop := 1 = 1\ntheorem t : p := rfl\n"],
        [
          "ps/em.lean",
          "theorem em_ok (P : Prop) : P ∨ ¬ P := Classical.em P\n",
        ],
        ["ps/sorry.lean", "theorem bad : False := sorry\n"],
        [
          "ps/axiom.lean",
          "axiom bogus : False\ntheorem bad : False := bogus\n",
        ],
        ["ps/vac.lean", "theorem v (h : False) : False := h\n"],
      ]);
      okE = vh.compileExport(dir, "ps.ok", "ps/ok", ["t"]);
      introE = vh.compileExport(dir, "ps.oki", "ps/oki", ["t"]);
      helperE = vh.compileExport(dir, "ps.okh", "ps/okh", ["t"]);
      mmE = vh.compileExport(dir, "ps.mm", "ps/mm", ["t"]);
      defOkE = vh.compileExport(dir, "ps.defok", "ps/defok", ["t"]);
      defAltE = vh.compileExport(dir, "ps.defalt", "ps/defalt", ["t"]);
      emE = vh.compileExport(dir, "ps.em", "ps/em", ["em_ok"]);
    });
    afterAll(() => {
      cache.dispose();
      if (dir) rmSync(dir, { recursive: true, force: true });
    });

    it.live(
      "passes strict-sandbox nanoda_bin + con-ron quorum with compareArtifact on True and Classical.em",
      () =>
        Effect.gen(function* () {
          const cs = pair("con-ron", conRonBin ?? "");
          const rTrue = okVal(
            yield* runV(cs, req("ps.ok", "ps/ok"), {
              compareArtifact: okE,
              requireCompare: true,
            })
          );
          eq(rTrue.backend, "independent-kernel");
          eq(rTrue.mode, "strict");
          assert.match(
            rTrue.claims[0]?.evidence ?? "",
            /quorum=proven\(nanoda-1,con-ron-1\); families=nanoda,con-ron; export=sha256:[a-f0-9]{64}; compare=matched\(con-ron-1\)/u
          );
          for (const [m, art] of [
            ["okh", okE],
            ["oki", okE],
            ["em", emE],
          ] as const) {
            const r = okVal(
              yield* runV(cs, req(`ps.${m}`, `ps/${m}`), {
                compareArtifact: art,
                requireCompare: true,
              })
            );
            eq(r.claims[0]?.status, "proven");
            if (m === "em")
              assert.match(
                r.claims[0]?.evidence ?? "",
                /compare=matched\(con-ron-1\)/u
              );
          }
          for (const [actual, expected] of [
            [helperE, okE],
            [introE, okE],
            [okE, introE],
          ] as const)
            assert.isTrue(
              Q.compareLeanExportStatements({
                actual,
                expected,
                requiredClaims: ["t"],
              }).ok
            );
        })
    );

    it.live(
      "fails closed on mismatched theorem statements and redefined referenced defs",
      () =>
        Effect.gen(function* () {
          const cs = pair("con-ron", conRonBin ?? "");
          for (const [m, compareArtifact] of [
            ["ok", mmE],
            ["defok", defAltE],
          ] as const)
            yield* rej(
              cs,
              req(`ps.${m}`, `ps/${m}`),
              "spoofing",
              { compareArtifact, requireCompare: true },
              /compare statement mismatch/u
            );
          const same = Q.compareLeanExportStatements({
            actual: defOkE,
            expected: defOkE,
            requiredClaims: ["t"],
          });
          if (!same.ok) assert.fail(same.reason);
          assert.isTrue(Arr.contains(same.compared, "t"));
          assert.isFalse(
            Q.compareLeanExportStatements({
              actual: defOkE,
              expected: defAltE,
              requiredClaims: ["t"],
            }).ok
          );
        })
    );

    it.live(
      "fails closed on sorry, custom axiom, and vacuous theorem under strict sandbox",
      () =>
        Effect.gen(function* () {
          const cs = pair("con-ron", conRonBin ?? "");
          for (const [m, code] of [
            ["sorry", "forbidden-syntax"],
            ["axiom", "unexpected-axiom"],
            ["vac", "vacuous-theorem"],
          ] as const)
            yield* rej(cs, req(`ps.${m}`, `ps/${m}`), code);
        })
    );

    it.live.skipIf(nanodaBin === undefined || conLecheBin === undefined)(
      "passes strict-sandbox nanoda_bin + con-leche quorum with compareArtifact",
      () =>
        Effect.gen(function* () {
          const r = okVal(
            yield* runV(
              pair("con-leche", conLecheBin ?? ""),
              req("ps.ok", "ps/ok"),
              { compareArtifact: okE, requireCompare: true }
            )
          );
          eq(r.backend, "independent-kernel");
          assert.match(
            r.claims[0]?.evidence ?? "",
            /quorum=proven\(nanoda-1,con-leche-1\); families=nanoda,con-leche; export=sha256:[a-f0-9]{64}; compare=matched\(con-leche-1\)/u
          );
        })
    );
  }
);
