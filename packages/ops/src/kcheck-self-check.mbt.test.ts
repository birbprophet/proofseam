import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { withLakeWorkspaceLockPromise } from "@proofseam/core/realize";

const REPO_ROOT = path.resolve(import.meta.dirname, "../../..");

it("kcheck:self-check enforces Lake workspace lock, sets GIT_OPTIONAL_LOCKS=0, and releases lock on failure", async () => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "kcheck-self-lock-"));
  try {
    const script = "packages/ops/src/kcheck-self-check.ts";
    const lean = path.join(root, "lean");
    const fakeElan = path.join(root, "elan");
    const bin = path.join(fakeElan, "bin");
    fs.mkdirSync(lean, { recursive: true });
    fs.mkdirSync(bin, { recursive: true });
    fs.mkdirSync(path.join(root, "packages/ops/src"), { recursive: true });

    fs.symlinkSync(
      path.join(REPO_ROOT, "node_modules"),
      path.join(root, "node_modules")
    );
    fs.symlinkSync(
      path.join(REPO_ROOT, "tsconfig.json"),
      path.join(root, "tsconfig.json")
    );
    fs.symlinkSync(
      path.join(REPO_ROOT, "packages/core"),
      path.join(root, "packages/core")
    );
    fs.symlinkSync(path.join(REPO_ROOT, "rust"), path.join(root, "rust"));
    fs.symlinkSync(
      path.join(REPO_ROOT, "packages/ops/src/kcheck-optimize-gate"),
      path.join(root, "packages/ops/src/kcheck-optimize-gate")
    );
    fs.copyFileSync(path.join(REPO_ROOT, script), path.join(root, script));

    const envLog = path.join(root, "lake-git-env");
    fs.writeFileSync(
      path.join(bin, "lake"),
      `#!/bin/sh\nprintf '%s' "\${GIT_OPTIONAL_LOCKS:-unset}" > "${envLog}"\nexit 19\n`,
      { mode: 0o755 }
    );
    fs.writeFileSync(path.join(bin, "cargo"), "#!/bin/sh\nexit 0\n", {
      mode: 0o755,
    });

    const contended = await withLakeWorkspaceLockPromise({
      workspaceDir: lean,
      timeoutMs: 1_000,
      pollMs: 10,
      run: () =>
        Promise.resolve(
          spawnSync("bun", [script], {
            cwd: root,
            encoding: "utf8",
            env: {
              ...process.env,
              ELAN_HOME: fakeElan,
              PROOFSEAM_LAKE_LOCK_TIMEOUT_MS: "80",
            },
          })
        ),
    });
    assert.notStrictEqual(contended.status, 0);
    assert.isFalse(fs.existsSync(envLog));

    const released = spawnSync("bun", [script], {
      cwd: root,
      encoding: "utf8",
      env: {
        ...process.env,
        ELAN_HOME: fakeElan,
        PROOFSEAM_LAKE_LOCK_TIMEOUT_MS: "2000",
      },
    });
    assert.notStrictEqual(released.status, 0);
    assert.strictEqual(fs.readFileSync(envLog, "utf8"), "0");

    const unlocked = await withLakeWorkspaceLockPromise({
      workspaceDir: lean,
      timeoutMs: 0,
      pollMs: 10,
      run: () => Promise.resolve("reacquired"),
    });
    assert.strictEqual(unlocked, "reacquired");
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});
