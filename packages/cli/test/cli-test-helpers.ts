import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { afterEach } from "@effect/vitest";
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
