import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { afterEach } from "@effect/vitest";
import { runCli } from "@proofseam/cli";
import * as E from "effect/Effect";
import * as R from "effect/Record";

export const REPO = fileURLToPath(new URL("../../..", import.meta.url));
export const CLI = fileURLToPath(new URL("../src/cli.ts", import.meta.url));
export const CONFIG_ONLY = '{"version":1}\n';

const roots: Array<string> = [];
afterEach(() => {
  for (const r of roots.splice(0))
    fs.rmSync(r, { recursive: true, force: true });
});

export const tree = (files: Record<string, string>) => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-cli-")));
  roots.push(root);
  for (const [rel, text] of R.toEntries(files)) {
    fs.mkdirSync(dirname(join(root, rel)), { recursive: true });
    fs.writeFileSync(join(root, rel), text);
  }
  return root;
};

export const bin = (input: {
  readonly args: ReadonlyArray<string>;
  readonly cwd?: string;
  readonly input?: string;
}) =>
  spawnSync("bun", [CLI, ...input.args], {
    encoding: "utf8",
    cwd: input.cwd ?? REPO,
    timeout: 60_000,
    ...(input.input === undefined ? {} : { input: input.input }),
  });

export const run = (args: ReadonlyArray<string>) =>
  runCli(args).pipe(E.provide(NodeServices.layer));
export const errCode = (args: ReadonlyArray<string>) =>
  run(args).pipe(
    E.flip,
    E.map((e) => (e as { readonly code: string }).code)
  );
