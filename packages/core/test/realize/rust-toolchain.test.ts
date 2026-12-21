import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import {
  findAeneasTools,
  parsePinnedLeanKernelVersion,
} from "@proofseam/core/realize/rust-toolchain";

const writeExecutable = (path: string) => {
  fs.writeFileSync(path, Buffer.from([0xcf, 0xfa, 0xed, 0xfe]));
  fs.chmodSync(path, 0o755);
};

describe("toolchain discovery", () => {
  it("discovers sibling and nested Lake package layouts", () => {
    const root = fs.mkdtempSync(join(tmpdir(), "proofseam-aeneas-paths-"));
    try {
      const pkgRoot = join(root, "lake-packages", "default");
      const aeneasLean = join(pkgRoot, "aeneas", "backends", "lean");
      const aLib = join(aeneasLean, ".lake", "build", "lib", "lean");
      const directLib = join(
        pkgRoot,
        "mathlib",
        ".lake",
        "build",
        "lib",
        "lean"
      );
      const nestedLib = join(
        aeneasLean,
        ".lake",
        "packages",
        "batteries",
        ".lake",
        "build",
        "lib",
        "lean"
      );
      fs.mkdirSync(aLib, { recursive: true });
      fs.mkdirSync(directLib, { recursive: true });
      fs.mkdirSync(nestedLib, { recursive: true });
      fs.writeFileSync(join(aLib, "Aeneas.olean"), "");
      const charon = join(root, "charon");
      const aeneas = join(root, "aeneas");
      writeExecutable(charon);
      writeExecutable(aeneas);
      const found = findAeneasTools({
        workspaceRoot: root,
        charonBinary: charon,
        aeneasBinary: aeneas,
        aeneasLakePackagesDir: pkgRoot,
      });
      expect(found?.charon).toBe(charon);
      expect(found?.aeneas).toBe(aeneas);
      expect(found?.leanPaths).toContain(aLib);
      expect(found?.leanPaths).toContain(directLib);
      expect(found?.leanPaths).toContain(nestedLib);
    } finally {
      fs.rmSync(root, { recursive: true, force: true });
    }
  });

  it("honors PROOFSEAM_AENEAS_CACHE", () => {
    const root = fs.mkdtempSync(join(tmpdir(), "proofseam-aeneas-env-"));
    const prev = process.env["PROOFSEAM_AENEAS_CACHE"];
    try {
      const binDir = join(root, "v99", "bin");
      const aLib = join(
        root,
        "v99",
        "lake-packages",
        "default",
        "aeneas",
        "backends",
        "lean",
        ".lake",
        "build",
        "lib",
        "lean"
      );
      fs.mkdirSync(binDir, { recursive: true });
      fs.mkdirSync(aLib, { recursive: true });
      fs.writeFileSync(join(aLib, "Aeneas.olean"), "");
      const charon = join(binDir, "charon");
      const aeneas = join(binDir, "aeneas");
      writeExecutable(charon);
      writeExecutable(aeneas);
      process.env["PROOFSEAM_AENEAS_CACHE"] = root;
      const found = findAeneasTools({ workspaceRoot: root });
      expect(found?.charon).toBe(charon);
      expect(found?.aeneas).toBe(aeneas);
      expect(found?.leanPaths).toContain(aLib);
    } finally {
      if (prev === undefined) delete process.env["PROOFSEAM_AENEAS_CACHE"];
      else process.env["PROOFSEAM_AENEAS_CACHE"] = prev;
      fs.rmSync(root, { recursive: true, force: true });
    }
  });
});

describe("parsePinnedLeanKernelVersion", () => {
  it("accepts exact pinned banners and rejects prerelease or mismatched versions", () => {
    expect(
      parsePinnedLeanKernelVersion(
        "Lean (version 4.36.0, arm64-apple-darwin, commit 0123456789abcdef0123, Release)\n"
      )
    ).toBe("leanchecker:4.36.0+0123456789ab");
    expect(
      parsePinnedLeanKernelVersion(
        "Lean (version 4.36.0, commit deadbeef1234)\n"
      )
    ).toBe("leanchecker:4.36.0+deadbeef1234");
    for (const banner of [
      "Lean (version 4.36.0-rc1, arm64-apple-darwin, commit 0123456789abcdef, Release)",
      "Lean (version 4.36.0+foo, arm64-apple-darwin, commit 0123456789abcdef, Release)",
      "Lean (version 4.36.0-rc1+foo, commit 0123456789abcdef)",
      "Lean (version 4.36.1, commit 0123456789abcdef)",
      "Lean (version 4.35.0, commit 0123456789abcdef)",
      "Lean (version 04.36.0, commit 0123456789abcdef)",
      "Lean (version 4.36.0, commit 123456)",
    ]) {
      expect(parsePinnedLeanKernelVersion(banner), banner).toBeUndefined();
    }
  });
});
