import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import { toErr } from "../types.ts";

export const sha = (text: string) => C.sha256Digest(text);

export const attempt = <A>(f: () => A) =>
  Result.try({ try: f, catch: toErr("") });

export const decodeUtf8 = (bytes: Uint8Array): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(bytes);

const assertRefused = (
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
  assert.strictEqual(error.code, code, label);
  assert.match(error.message, message, label);
};

export const withRoot = <A, E, R>(
  f: (root: string) => Effect.Effect<A, E, R>
) =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "olean-deps-")))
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

export const passed = (verdict: { readonly _tag: string }) =>
  assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

export const oleanDepsOps = { assertRefused, write };
