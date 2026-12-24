import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

export const withFixture = <A, X>(i: {
  readonly files: Readonly<Record<string, string>>;
  readonly use: (root: string) => Effect.Effect<A, X>;
}): Effect.Effect<A, X> =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const root = fs.mkdtempSync(
        path.join(fs.realpathSync(os.tmpdir()), "proofseam-fixture-")
      );
      for (const [rel, text] of Rec.toEntries(i.files)) {
        const file = path.join(root, rel);
        fs.mkdirSync(path.dirname(file), { recursive: true });
        fs.writeFileSync(file, text);
      }
      return root;
    }),
    i.use,
    (root) =>
      Effect.sync(() => fs.rmSync(root, { recursive: true, force: true }))
  );

export const HEADER = "#![no_std]\n#![forbid(unsafe_code)]\n";
export const packageToml = (i: {
  readonly name: string;
  readonly rest: string;
}): string =>
  `[package]\nname = "${i.name}"\nversion = "0.1.0"\nedition = "2024"\n${i.rest}`;
