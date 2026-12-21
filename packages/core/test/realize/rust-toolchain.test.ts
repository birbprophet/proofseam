import * as fs from "node:fs";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import {
  findAeneasTools,
  parsePinnedLeanKernelVersion as pVer,
} from "@proofseam/core/realize/rust-toolchain";

import { withTempTree as tmp } from "./rust-crate-exec-test-helpers.ts";

const wb = (p: string) => {
  fs.writeFileSync(p, Buffer.from([0xcf, 0xfa, 0xed, 0xfe]));
  fs.chmodSync(p, 0o755);
};
const lib = (b: string) => join(b, ".lake", "build", "lib", "lean");

describe("toolchain discovery", () => {
  it("discovers sibling and nested Lake package layouts", () =>
    tmp({
      prefix: "proofseam-aeneas-paths-",
      fn: (root) => {
        const pkg = join(root, "lake-packages", "default");
        const ae = join(pkg, "aeneas", "backends", "lean");
        const [aL, dL, nL] = [
          lib(ae),
          lib(join(pkg, "mathlib")),
          lib(join(ae, ".lake", "packages", "batteries")),
        ];
        for (const d of [aL, dL, nL]) fs.mkdirSync(d, { recursive: true });
        fs.writeFileSync(join(aL, "Aeneas.olean"), "");
        const [ch, bn] = [join(root, "charon"), join(root, "aeneas")];
        wb(ch);
        wb(bn);
        const f = findAeneasTools({
          workspaceRoot: root,
          charonBinary: ch,
          aeneasBinary: bn,
          aeneasLakePackagesDir: pkg,
        });
        expect([f?.charon, f?.aeneas]).toStrictEqual([ch, bn]);
        for (const p of [aL, dL, nL]) expect(f?.leanPaths).toContain(p);
      },
    }));

  it("honors PROOFSEAM_AENEAS_CACHE", () =>
    tmp({
      prefix: "proofseam-aeneas-env-",
      fn: (root) => {
        const prev = process.env["PROOFSEAM_AENEAS_CACHE"];
        try {
          const [bd, aL] = [
            join(root, "v99", "bin"),
            lib(
              join(
                root,
                "v99",
                "lake-packages",
                "default",
                "aeneas",
                "backends",
                "lean"
              )
            ),
          ];
          for (const d of [bd, aL]) fs.mkdirSync(d, { recursive: true });
          fs.writeFileSync(join(aL, "Aeneas.olean"), "");
          const [ch, bn] = [join(bd, "charon"), join(bd, "aeneas")];
          wb(ch);
          wb(bn);
          process.env["PROOFSEAM_AENEAS_CACHE"] = root;
          const f = findAeneasTools({ workspaceRoot: root });
          expect([f?.charon, f?.aeneas]).toStrictEqual([ch, bn]);
          expect(f?.leanPaths).toContain(aL);
        } finally {
          if (prev === undefined) delete process.env["PROOFSEAM_AENEAS_CACHE"];
          else process.env["PROOFSEAM_AENEAS_CACHE"] = prev;
        }
      },
    }));
});

describe("parsePinnedLeanKernelVersion", () => {
  it("accepts exact pinned banners and rejects prerelease or mismatched versions", () => {
    expect(
      pVer(
        "Lean (version 4.36.0, arm64-apple-darwin, commit 0123456789abcdef0123, Release)\n"
      )
    ).toBe("leanchecker:4.36.0+0123456789ab");
    expect(pVer("Lean (version 4.36.0, commit deadbeef1234)\n")).toBe(
      "leanchecker:4.36.0+deadbeef1234"
    );
    for (const b of [
      "Lean (version 4.36.0-rc1, arm64-apple-darwin, commit 0123456789abcdef, Release)",
      "Lean (version 4.36.0+foo, arm64-apple-darwin, commit 0123456789abcdef, Release)",
      "Lean (version 4.36.0-rc1+foo, commit 0123456789abcdef)",
      "Lean (version 4.36.1, commit 0123456789abcdef)",
      "Lean (version 4.35.0, commit 0123456789abcdef)",
      "Lean (version 04.36.0, commit 0123456789abcdef)",
      "Lean (version 4.36.0, commit 123456)",
    ])
      expect(pVer(b), b).toBeUndefined();
  });
});
