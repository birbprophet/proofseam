import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { afterEach, assert } from "@effect/vitest";
import { runCli } from "@proofseam/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

export const REPO = fileURLToPath(new URL("../../..", import.meta.url));
export const CLI = fileURLToPath(new URL("../src/cli.ts", import.meta.url));
export const CONFIG_ONLY = '{"version":1}\n';
export const { deepStrictEqual: deq, strictEqual: eq } = assert;
export const ok = (v: boolean): void => {
  assert.isTrue(v);
};
export const no = (v: boolean): void => {
  assert.isFalse(v);
};
export const has = (o: { readonly s: string; readonly sub: string }) =>
  T.includes(o.sub)(o.s);

const roots: Array<string> = [];
afterEach(() => {
  for (const r of roots.splice(0))
    fs.rmSync(r, { recursive: true, force: true });
});
export const tree = (files: Record<string, string>) => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-cli-")));
  roots.push(root);
  for (const [rel, text] of Rec.toEntries(files)) {
    fs.mkdirSync(dirname(join(root, rel)), { recursive: true });
    fs.writeFileSync(join(root, rel), text);
  }
  return root;
};
export const writeJson = (i: {
  readonly root: string;
  readonly rel: string;
  readonly value: unknown;
}) => {
  const file = join(i.root, i.rel);
  fs.mkdirSync(dirname(file), { recursive: true });
  fs.writeFileSync(file, `${encJson(i.value)}\n`);
  return file;
};
export const bin = (i: {
  readonly args: ReadonlyArray<string>;
  readonly cwd?: string;
  readonly input?: string;
}) =>
  spawnSync("bun", [CLI, ...i.args], {
    encoding: "utf8",
    cwd: i.cwd ?? REPO,
    timeout: 60_000,
    ...(i.input === undefined ? {} : { input: i.input }),
  });
export const run = (args: ReadonlyArray<string>) =>
  runCli(args).pipe(E.provide(NodeServices.layer));
export const errCode = (args: ReadonlyArray<string>) =>
  run(args).pipe(
    E.flip,
    E.map((e) => e.code)
  );
export const encJson = S.encodeUnknownSync(S.fromJsonString(S.Unknown));
export const parseJson = S.decodeSync(S.fromJsonString(S.Unknown));
export const decJson = <X, I>(s: S.Codec<X, I>) =>
  S.decodeSync(S.fromJsonString(s));
export const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !A.isArray(v);
export const must = <X, Err>(r: R.Result<X, Err>): X =>
  R.isSuccess(r) ? r.success : assert.fail(String(r.failure));
export const failOf = <X, Err>(r: R.Result<X, Err>): Err =>
  R.isFailure(r) ? r.failure : assert.fail("expected failure");
export const captureOut = async <X>(fn: () => Promise<X>) => {
  const out: Array<string> = [];
  const oOut = process.stdout.write.bind(process.stdout);
  const oErr = process.stderr.write.bind(process.stderr);
  process.stdout.write = (c: string | Uint8Array) => (
    out.push(String(c)),
    true
  );
  process.stderr.write = () => true;
  try {
    return { value: await fn(), stdout: A.join(out, "") };
  } finally {
    process.stdout.write = oOut;
    process.stderr.write = oErr;
  }
};
