import * as fs from "node:fs";
import { join, resolve } from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export const repo = resolve(import.meta.dirname, "../../../..");

export const readUtf8 = (file: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(file));

const decodeStep = S.decodeSync(
  S.fromJsonString(
    S.Struct({
      action: S.String,
      args: S.optionalKey(S.Array(S.Union([S.Int, S.Boolean]))),
      state: S.Record(S.String, S.Union([S.Int, S.Boolean])),
    })
  )
);

export const trace = (name: string) =>
  Arr.map(
    Str.split("\n")(Str.trim(readUtf8(join(repo, "formal", name + ".jsonl")))),
    (line) => decodeStep(line)
  );

export const value = <A, E>(r: Result.Result<A, E>) =>
  Result.isSuccess(r) ? r.success : assert.fail(String(r.failure));
