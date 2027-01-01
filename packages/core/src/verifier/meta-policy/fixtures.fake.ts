import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import { resolveDepPolicy } from "../olean-deps.ts";
import { toErr } from "../types.ts";

export const sha = (text: string) => C.sha256Digest(text);

export const passed = (verdict: { readonly _tag: string }) =>
  assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

export const attempt = <A>(f: () => A) =>
  Result.try({ try: f, catch: toErr("") });

const refused = (
  result: Result.Result<unknown, unknown>,
  code: V.VerifierDiagnosticCode,
  message: RegExp,
  label: string
) => {
  assert.isTrue(Result.isFailure(result), label);
  if (Result.isSuccess(result)) return;
  const error = result.failure;
  assert.isTrue(Schema.is(V.VerifierError)(error), label);
  if (!Schema.is(V.VerifierError)(error)) return;
  assert.strictEqual(error.code, code, `${label} ${error.message}`);
  assert.match(error.message, message, label);
};

export const withRoot = <A, E, R>(
  f: (root: string) => Effect.Effect<A, E, R>
) =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "meta-deps-")))
        ),
        (dir) =>
          Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
      ),
      f
    )
  );

const write = (file: string, text: string) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
};

export const KINDS = ["absent", "plain", "meta"] as const;

const policyOf = (dep: (typeof KINDS)[number], other: (typeof KINDS)[number]) =>
  resolveDepPolicy({
    leanPaths: ["/ext"],
    leanDeps: Arr.flatMap(
      [
        ["Dep", dep],
        ["Other", other],
      ] as const,
      ([root, kind]) =>
        kind === "absent"
          ? []
          : [
              {
                root,
                sha256: sha(root),
                ...(kind === "meta" ? { meta: true } : {}),
              },
            ]
    ),
  });

export const metaPolicyOps = { policyOf, refused, write };
