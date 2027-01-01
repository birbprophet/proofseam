import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import * as S from "effect/Schema";

import { putFile } from "../consumer-harness.fake.ts";

export const CLEAN_PURE_TS = "export const ok = 1;\n";
export const CLEAN_MATH_TS =
  "export const fee = (amount: bigint, bps: bigint) => amount * bps;\n";
export const MAGIC_MATH_TS =
  "export const fee = (amount: bigint) => amount * 30n;\n";
export const DIRTY_WITNESS_TS = "export const now = () => Date.now();\n";

export const MONOTONICITY_CONFIGS = {
  "gate-plain": { version: 1, mode: "gate", witness: {} },
  "gate-math": {
    version: 1,
    mode: "gate",
    witness: { mathPaths: ["src/math/**"] },
  },
  advisory: { version: 1, mode: "advisory", witness: {} },
  "with-exclude": {
    version: 1,
    mode: "gate",
    witness: { exclude: ["src/ignored/**"] },
  },
} as const;

export const decodeCheckJson = S.decodeUnknownSync(
  S.fromJsonString(
    S.Struct({
      ok: S.Boolean,
      ran: S.Array(S.String),
      tiers: S.Array(S.Struct({ tier: S.String, ok: S.Boolean })),
      formula: S.optionalKey(
        S.Struct({
          ok: S.Boolean,
          findings: S.Array(S.Struct({ code: S.String, message: S.String })),
        })
      ),
      refusals: S.optionalKey(S.Array(S.String)),
    })
  )
);

export const decodeAnalyzeJson = S.decodeUnknownSync(
  S.fromJsonString(
    S.Struct({
      ok: S.Boolean,
      findings: S.Array(S.Struct({ code: S.String, message: S.String })),
    })
  )
);

export const SPOCK_LAYOUTS = [
  "clean-no-spock",
  "spock-only",
  "spec-json-only",
  "nested-uppercase-spock",
  "manual-specs",
  "manual-mbt",
  "manual-kani",
  "manual-included",
  "manual-sibling",
  "bom-manual-specs",
  "unparsable-included",
  "unparsable-sibling",
  "symlink-included",
  "symlink-sibling",
] as const;

type SpockLayout = (typeof SPOCK_LAYOUTS)[number];

export const GIT_SPOCK_STATES = [
  "untracked-tsconfig-spec",
  "tracked-in-dist",
  "tracked-deleted-spock",
  "tracked-manual-sibling",
  "corrupt-git",
] as const;

type GitSpockState = (typeof GIT_SPOCK_STATES)[number];

const setupSpockLayout = (cwd: string, layout: SpockLayout) => {
  putFile(cwd)(
    "proofseam.json",
    JSON.stringify({ version: 1, mode: "gate", witness: {} })
  );
  putFile(cwd)("src/pure.ts", CLEAN_PURE_TS);
  if (layout === "spock-only") putFile(cwd)("formal/a.spock", "model a {}\n");
  else if (layout === "spec-json-only")
    putFile(cwd)("formal/a.spec.json", "{}\n");
  else if (layout === "nested-uppercase-spock")
    putFile(cwd)("nested/A.SPOCK", "model a {}\n");
  else if (layout === "manual-specs")
    putFile(cwd)(
      "specs.json",
      JSON.stringify({ specs: { "formal/a.spock": { mode: "manual" } } })
    );
  else if (layout === "manual-mbt")
    putFile(cwd)(
      "specs.json",
      JSON.stringify({ mbt: { "src/a.mbt.test.ts": { mode: "manual" } } })
    );
  else if (layout === "manual-kani")
    putFile(cwd)(
      "specs.json",
      JSON.stringify({ kani: { "rust/a": { mode: "manual" } } })
    );
  else if (layout === "manual-included") {
    putFile(cwd)(
      "specs.json",
      JSON.stringify({ includes: ["formal/extra.json"] })
    );
    putFile(cwd)(
      "formal/extra.json",
      JSON.stringify({ specs: { "formal/a.spock": { mode: "manual" } } })
    );
  } else if (layout === "manual-sibling") {
    putFile(cwd)("specs.json", JSON.stringify({}));
    putFile(cwd)("formal/a.spec.json", JSON.stringify({ mode: "manual" }));
  } else if (layout === "bom-manual-specs") {
    putFile(cwd)(
      "specs.json",
      `\uFEFF${JSON.stringify({
        specs: { "formal/a.spock": { mode: "manual" } },
      })}`
    );
  } else if (layout === "unparsable-included") {
    putFile(cwd)(
      "specs.json",
      JSON.stringify({ includes: ["formal/bad.json"] })
    );
    putFile(cwd)("formal/bad.json", "{bad json\n");
  } else if (layout === "unparsable-sibling") {
    putFile(cwd)("specs.json", JSON.stringify({}));
    putFile(cwd)("formal/a.spec.json", "{bad json\n");
  } else if (layout === "symlink-included") {
    putFile(cwd)(
      "specs.json",
      JSON.stringify({ includes: ["formal/link.json"] })
    );
    putFile(cwd)("formal/real.json", JSON.stringify({}));
    fs.symlinkSync(
      path.join(cwd, "formal/real.json"),
      path.join(cwd, "formal/link.json")
    );
  } else if (layout === "symlink-sibling") {
    putFile(cwd)("specs.json", JSON.stringify({}));
    putFile(cwd)("formal/real.json", JSON.stringify({}));
    fs.symlinkSync(
      path.join(cwd, "formal/real.json"),
      path.join(cwd, "formal/a.spec.json")
    );
  }
};

const setupGitSpockRepo = (cwd: string, repoState: GitSpockState) => {
  putFile(cwd)(
    "proofseam.json",
    JSON.stringify({ version: 1, mode: "gate", witness: {} })
  );
  putFile(cwd)("src/pure.ts", CLEAN_PURE_TS);
  if (repoState === "corrupt-git") {
    putFile(cwd)(".git", "gitdir: /nonexistent/gitdir\n");
    return;
  }
  execFileSync("git", ["init", "-q"], { cwd });
  execFileSync("git", ["add", "proofseam.json", "src/pure.ts"], { cwd });
  if (repoState === "untracked-tsconfig-spec") {
    putFile(cwd)("tsconfig.spec.json", "{}\n");
  } else if (repoState === "tracked-in-dist") {
    putFile(cwd)("dist/a.spock", "model a {}\n");
    execFileSync("git", ["add", "-f", "dist/a.spock"], { cwd });
  } else if (repoState === "tracked-deleted-spock") {
    putFile(cwd)("formal/a.spock", "model a {}\n");
    execFileSync("git", ["add", "formal/a.spock"], { cwd });
    fs.unlinkSync(path.join(cwd, "formal/a.spock"));
  } else {
    putFile(cwd)("specs.json", JSON.stringify({}));
    putFile(cwd)("dist/a.spec.json", JSON.stringify({ mode: "manual" }));
    execFileSync("git", ["add", "-f", "specs.json", "dist/a.spec.json"], {
      cwd,
    });
  }
};

export const strictZeroMonoOps = { setupSpockLayout, setupGitSpockRepo };
