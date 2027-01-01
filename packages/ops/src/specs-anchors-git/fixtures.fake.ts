import * as fs from "node:fs";
import * as path from "node:path";

import { ROOT, write } from "../specs-anchors-harness.fake.ts";

export const runner = "packages/core/src/specs-anchors-runner.fake.ts";
export const twin = "accepts exactly the legal seam-run traces as trajectory/1";

export const readUtf8 = (file: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(file));

const copy = (root: string, file: string) =>
  write({ root, file, text: readUtf8(path.join(ROOT, file)) });

export const fixture = (root: string) => {
  fs.symlinkSync(
    path.join(ROOT, "node_modules"),
    path.join(root, "node_modules")
  );
  for (const file of [runner, ".github/workflows/ready.yml"]) copy(root, file);
  write({
    root,
    file: "vite.config.ts",
    text: 'export default {test:{name:"packages",runner:"./packages/core/src/specs-anchors-runner.fake.ts",include:["one","two","three","zero","*.test.ts"]}}',
  });
};

const nested = (root: string, dirs: ReadonlyArray<string>) => {
  fixture(root);
  for (const file of ["vite.config.ts", "package.json", "tsconfig.json"])
    copy(root, file);
  for (const dir of dirs) {
    for (const base of ["package.json", "vite.config.ts"])
      copy(root, path.join(dir, base));
    fs.symlinkSync(
      path.join(ROOT, dir, "node_modules"),
      path.join(root, dir, "node_modules")
    );
  }
};

export const specsAnchorsGitOps = { nested };
