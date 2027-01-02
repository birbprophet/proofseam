import * as path from "node:path";

import { expect, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { decodeProofseamConfig } from "@proofseam/core/contract";
import * as E from "effect/Effect";
import * as R from "effect/Result";

import { cliCheckSupportOps } from "./cli-check-support.ts";

const SHA =
  "sha256:abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789";

it.effect(
  "cli verifierDepConfig resolves pinned Aeneas leanPaths, leanDeps, and maxTcbLoc deterministically",
  () =>
    E.gen(function* () {
      const cwd = "/repo";
      const cases = [
        {
          label: "empty-verifier",
          raw: { version: 1, mode: "gate" },
          expected: {},
        },
        {
          label: "pinned-aeneas-with-budget",
          raw: {
            version: 1,
            mode: "gate",
            verifier: {
              leanRoots: ["lean"],
              leanPaths: ["vendor/aeneas/.lake/build/lib/lean"],
              leanDeps: [{ root: "Aeneas", sha256: SHA, meta: true }],
              maxTcbLoc: 8000,
            },
          },
          expected: {
            leanPaths: [
              path.resolve(cwd, "vendor/aeneas/.lake/build/lib/lean"),
            ],
            leanDeps: [{ root: "Aeneas", sha256: SHA, meta: true }],
            maxTcbLoc: 8000,
          },
        },
      ] as const;
      const verdict = yield* exhaustive({
        axes: { tc: cases },
        prop: ({ tc: { label, raw, expected } }) =>
          E.sync(() => {
            const dec = decodeProofseamConfig(JSON.stringify(raw));
            if (R.isFailure(dec)) {
              expect.unreachable(`${label}: ${dec.failure.message}`);
            } else {
              expect(
                cliCheckSupportOps.verifierDepConfig(cwd, dec.success),
                label
              ).toStrictEqual(expected);
            }
          }),
      });
      expect(verdict._tag).toBe("Passed");
    })
);
