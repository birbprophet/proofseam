import { realpathSync } from "node:fs";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";

import { allocCheckOps } from "./kcheck-alloc-guard/checks.ts";

const root = realpathSync(
  process.argv[2] ?? fileURLToPath(new URL("../../../", import.meta.url))
);
const nbeDir = join(root, "rust", "proofseam-kcheck-core", "src", "nbe");
const files = allocCheckOps.collectRustFiles(nbeDir);

if (files.length === 0) {
  process.stdout.write(
    `kcheck alloc guard: no Rust source files found under ${relative(root, nbeDir)}\n`
  );
  process.exitCode = 1;
} else {
  const violations = Arr.flatMap(files, (file) =>
    allocCheckOps.checkFile(root, file)
  );
  if (violations.length > 0) {
    process.stdout.write(
      Arr.join(
        Arr.map(violations, (line) => `kcheck alloc guard: ${line}\n`),
        ""
      )
    );
    process.exitCode = 1;
  } else {
    process.stdout.write(`kcheck alloc guard: ok (${files.length} files)\n`);
    process.exitCode = 0;
  }
}
