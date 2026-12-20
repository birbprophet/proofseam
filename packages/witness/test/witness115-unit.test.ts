import { homedir } from "node:os";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
import { runCli } from "@proofseam/witness/cli";
import * as E from "effect/Effect";
import * as Str from "effect/String";

import { witnessErrMsg } from "./helpers.ts";

describe("Issue #115 pure unit checks", () => {
  it("allows explicit Lake package subpaths under ~/.cache while blocking hidden home dirs", () => {
    const home = homedir();
    const allowed = [
      join(home, ".cache", "pkg-cache"),
      join(home, ".cache", "pkg-cache", ".lake", "build", "lib", "lean"),
      join(home, ".cache", "pkg-cache", "v1", "lib", "lean"),
      join(home, "workspace", "dep", ".lake", "build", "lib", "lean"),
    ];
    for (const target of allowed) {
      assert.isFalse(W.isDisallowedDepPath(target), target);
    }
    const disallowed = [
      "/",
      "/etc",
      "/etc/passwd",
      home,
      join(home, ".cache"),
      join(home, ".cache", "proofseam-witness"),
      join(home, ".cache", "proofseam-witness", "drv-1"),
      join(home, ".cache", "proofseam-witness-run"),
      join(home, ".cache", "proofseam-witness-run", "r-1"),
      join(home, ".cache", "pkg-cache", ".git"),
      join(home, ".cache", "pkg-cache", ".git", "config"),
      join(home, ".cache", "pkg-cache", ".ssh"),
      join(home, ".cache", ".env"),
      join(home, "work", ".cache", "pkg-cache"),
      join(home, ".ssh"),
      join(home, ".ssh", "id_rsa"),
      join(home, ".aws", "credentials"),
      join(home, ".config", "tool"),
      join(home, ".gnupg"),
      join(home, ".env"),
      join(home, ".git"),
    ];
    for (const target of disallowed) {
      assert.isTrue(W.isDisallowedDepPath(target), target);
    }
  });

  it.live("documents and validates --timeout in CLI and API inputs", () =>
    E.gen(function* () {
      const help = yield* runCli(["--help"]);
      assert.strictEqual(help.exitCode, 0);
      assert.include(help.output, "--timeout MS");
      const badValues = [
        "0",
        "-1",
        "-500",
        "1.5",
        "abc",
        "1e4",
        "0100",
        "2147483648",
        "99999999999999999999999",
      ];
      for (const raw of badValues) {
        const ex = yield* E.exit(
          runCli(["a.lean", "b.lean", "--timeout", raw])
        );
        const msg = witnessErrMsg(ex);
        assert.isTrue(
          Str.includes(`Invalid --timeout: ${raw}`)(msg),
          `${raw}: ${msg}`
        );
        const exEq = yield* E.exit(
          runCli(["a.lean", "b.lean", `--timeout=${raw}`])
        );
        assert.isTrue(
          Str.includes(`Invalid --timeout: ${raw}`)(witnessErrMsg(exEq)),
          `eq ${raw}`
        );
      }
      const maxCliEx = yield* E.exit(runCli(["--timeout", "2147483647"]));
      assert.strictEqual(witnessErrMsg(maxCliEx), "Need --base --head");
      const badForms: ReadonlyArray<ReadonlyArray<string>> = [
        ["a.lean", "b.lean", "--timeout"],
        ["a.lean", "b.lean", "--timeout="],
        ["a.lean", "b.lean", "--timeout", "--gate"],
        ["a.lean", "b.lean", "--timeout", "1000", "--timeout", "2000"],
      ];
      for (const av of badForms) {
        const ex = yield* E.exit(runCli(av));
        assert.isTrue(Str.includes("Unknown")(witnessErrMsg(ex)));
      }
      for (const badMs of [
        0,
        -10,
        1.5,
        Number.NaN,
        Number.POSITIVE_INFINITY,
        2_147_483_648,
      ]) {
        const ex = yield* E.exit(
          W.diffLeanSpecs({
            baseSource: "theorem t : 1 = 1 := rfl\n",
            headSource: "theorem t : 1 = 1 := rfl\n",
            timeoutMs: badMs,
          })
        );
        assert.isTrue(Str.includes("Invalid timeoutMs")(witnessErrMsg(ex)));
      }
      const maxApiEx = yield* E.exit(
        W.diffLeanSpecs({ timeoutMs: 2_147_483_647 })
      );
      assert.strictEqual(witnessErrMsg(maxApiEx), "Provide base/head");
    })
  );
});
