import { expect } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { decodeProofseamConfig } from "@proofseam/core/contract";
import { validateLeanBundleSource } from "@proofseam/core/realize";
import * as E from "effect/Effect";
import * as R from "effect/Result";

const VALID_SHA =
  "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

export const testImportsAndLeanDeps = () =>
  E.gen(function* () {
    const importCases = [
      { imp: "Aeneas", allowAeneas: true, ok: true },
      { imp: "Aeneas.Std", allowAeneas: true, ok: true },
      { imp: "Aeneas.Std.WP", allowAeneas: true, ok: true },
      { imp: "Aeneas.Progress", allowAeneas: true, ok: true },
      { imp: "Aeneas.Std", allowAeneas: false, ok: false },
      { imp: "Aeneas.sorry", allowAeneas: true, ok: false },
      { imp: "Aeneas.axiom", allowAeneas: true, ok: false },
      { imp: "AeneasX.Std", allowAeneas: true, ok: false },
      { imp: "Mathlib.Data.Nat", allowAeneas: true, ok: false },
      { imp: "Lean.Meta", allowAeneas: true, ok: false },
    ] as const;
    const impVerdict = yield* exhaustive({
      axes: { tc: importCases },
      prop: ({ tc: { imp, allowAeneas, ok } }) =>
        E.sync(() => {
          const allowed = new Set(allowAeneas ? ["Aeneas", "Spec"] : ["Spec"]);
          const src = `import ${imp}\ntheorem t : True := trivial\n`;
          const res = validateLeanBundleSource({
            src,
            allowedImports: allowed,
          });
          expect(res === undefined, `${imp}/${String(allowAeneas)}`).toBe(ok);
          const badSrc = `import ${imp}\ntheorem t : True := sorry\n`;
          expect(
            validateLeanBundleSource({
              src: badSrc,
              allowedImports: allowed,
            })
          ).toBe("Forbidden Lean");
        }),
    });
    expect(impVerdict._tag).toBe("Passed");

    const configCases = [
      {
        name: "valid-pinned-aeneas",
        verifier: {
          leanRoots: ["lean"],
          leanPaths: ["vendor/aeneas/.lake/build/lib/lean"],
          leanDeps: [{ root: "Aeneas", sha256: VALID_SHA, meta: true }],
          maxTcbLoc: 5000,
        },
        ok: true,
      },
      {
        name: "unpinned-missing-sha256",
        verifier: {
          leanPaths: ["vendor/aeneas"],
          leanDeps: [{ root: "Aeneas" }],
        },
        ok: false,
      },
      {
        name: "bad-sha256-digest",
        verifier: {
          leanPaths: ["vendor/aeneas"],
          leanDeps: [{ root: "Aeneas", sha256: "sha256:deadbeef" }],
        },
        ok: false,
      },
      {
        name: "reserved-root-Lean",
        verifier: {
          leanPaths: ["vendor/aeneas"],
          leanDeps: [{ root: "Lean", sha256: VALID_SHA }],
        },
        ok: false,
      },
      {
        name: "reserved-root-Init",
        verifier: {
          leanPaths: ["vendor/aeneas"],
          leanDeps: [{ root: "Init", sha256: VALID_SHA }],
        },
        ok: false,
      },
      {
        name: "reserved-root-Std",
        verifier: {
          leanPaths: ["vendor/aeneas"],
          leanDeps: [{ root: "Std", sha256: VALID_SHA }],
        },
        ok: false,
      },
      {
        name: "reserved-root-Lake",
        verifier: {
          leanPaths: ["vendor/aeneas"],
          leanDeps: [{ root: "Lake", sha256: VALID_SHA }],
        },
        ok: false,
      },
      {
        name: "unpaired-leanDeps-without-leanPaths",
        verifier: {
          leanDeps: [{ root: "Aeneas", sha256: VALID_SHA }],
        },
        ok: false,
      },
      {
        name: "unpaired-leanPaths-without-leanDeps",
        verifier: {
          leanPaths: ["vendor/aeneas"],
        },
        ok: false,
      },
      {
        name: "duplicate-leanDeps-root",
        verifier: {
          leanPaths: ["vendor/aeneas"],
          leanDeps: [
            { root: "Aeneas", sha256: VALID_SHA },
            { root: "Aeneas", sha256: VALID_SHA },
          ],
        },
        ok: false,
      },
      {
        name: "duplicate-leanPaths",
        verifier: {
          leanPaths: ["vendor/aeneas", "vendor/aeneas"],
          leanDeps: [{ root: "Aeneas", sha256: VALID_SHA }],
        },
        ok: false,
      },
      {
        name: "escaping-leanPath",
        verifier: {
          leanPaths: ["../aeneas"],
          leanDeps: [{ root: "Aeneas", sha256: VALID_SHA }],
        },
        ok: false,
      },
      {
        name: "zero-maxTcbLoc",
        verifier: {
          maxTcbLoc: 0,
        },
        ok: false,
      },
    ] as const;
    const cfgVerdict = yield* exhaustive({
      axes: { tc: configCases },
      prop: ({ tc: { name, verifier, ok } }) =>
        E.sync(() => {
          const raw = JSON.stringify({
            version: 1,
            mode: "gate",
            verifier,
          });
          const dec = decodeProofseamConfig(raw);
          expect(R.isSuccess(dec), name).toBe(ok);
        }),
    });
    expect(cfgVerdict._tag).toBe("Passed");
  });
