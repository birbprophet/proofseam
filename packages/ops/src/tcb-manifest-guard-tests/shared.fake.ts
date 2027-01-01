import * as path from "node:path";

import * as Option from "effect/Option";
import * as Result from "effect/Result";

export const TIMEOUT = 60_000;
export const ROOT = path.resolve(import.meta.dirname, "../../../..");

export const expectSuccess = <A, E>(result: Result.Result<A, E>): A => {
  if (Result.isFailure(result)) {
    throw new Error(`expected success, got: ${String(result.failure)}`);
  }
  return result.success;
};

export const expectSome = <A>(opt: Option.Option<A>): A => {
  if (Option.isNone(opt)) {
    throw new Error("expected Some, got None");
  }
  return opt.value;
};

export const expectFailure = <A, E>(result: Result.Result<A, E>): E => {
  if (Result.isSuccess(result)) {
    throw new Error("expected failure, got success");
  }
  return result.failure;
};

export const makeManifestText = (manifest: {
  readonly version: number;
  readonly files: ReadonlyArray<{
    readonly path: string;
    readonly language: string;
    readonly maxLines: number;
    readonly markers: Readonly<Record<string, number>>;
    readonly embeddedLanguage?: string;
  }>;
}): string => JSON.stringify(manifest, null, 2);

export const decodeText = (bytes: Buffer): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(bytes);
