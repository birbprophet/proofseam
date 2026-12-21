import { execFileSync, spawnSync } from "node:child_process";
import {
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { afterAll, beforeAll, describe, expect, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const REPO_ROOT = fileURLToPath(new URL("../", import.meta.url));

const WORKFLOW = readFileSync(
  join(REPO_ROOT, ".github/workflows/ready.yml"),
  "utf8"
);

const SPECS_JSON = readFileSync(join(REPO_ROOT, "specs.json"), "utf8");

const findFrom = (text: string, needle: string, from: number): number => {
  const offset = Option.getOrElse(
    Str.indexOf(needle)(Str.slice(from)(text)),
    () => -1
  );
  return offset === -1 ? -1 : from + offset;
};

const extractScript = (step: string): string => {
  const heredoc = "node --input-type=module <<'EOF'\n";
  const start =
    findFrom(WORKFLOW, heredoc, findFrom(WORKFLOW, `- name: ${step}\n`, 0)) +
    heredoc.length;
  const end = findFrom(WORKFLOW, "\n          EOF", start);
  return Arr.join(
    Arr.map(Str.split("\n")(Str.slice(start, end)(WORKFLOW)), (l) =>
      Str.startsWith("          ")(l) ? Str.slice(10)(l) : l
    ),
    "\n"
  );
};

const extractReadyGate = (): string => {
  const marker = "          set -euo pipefail\n";
  const start = findFrom(
    WORKFLOW,
    marker,
    findFrom(WORKFLOW, "- name: Confirm all required checks passed\n", 0)
  );
  return Arr.join(
    Arr.map(Str.split("\n")(Str.slice(start)(WORKFLOW)), (l) =>
      Str.startsWith("          ")(l) ? Str.slice(10)(l) : l
    ),
    "\n"
  );
};

const SELECTOR = extractScript("Select affected shards");
const READY_GATE = extractReadyGate();

const MatrixSchema = Schema.fromJsonString(
  Schema.Struct({
    shard: Schema.Array(
      Schema.Struct({
        id: Schema.String,
        formal: Schema.optionalKey(Schema.Boolean),
        lean: Schema.optionalKey(Schema.Boolean),
        rust: Schema.optionalKey(Schema.Boolean),
        test_args: Schema.optionalKey(Schema.String),
      })
    ),
  })
);

const ALL_IDS = [
  "formal",
  "lean-rust",
  "packages",
  "witness-1",
  "witness-2",
  "witness-3",
  "verifier-1",
  "verifier-2",
  "verifier-3",
  "verifier-4",
] as const;

const WITNESS_IDS = ["witness-1", "witness-2", "witness-3"] as const;
const VERIFIER_IDS = [
  "verifier-1",
  "verifier-2",
  "verifier-3",
  "verifier-4",
] as const;

const git = (cwd: string, args: ReadonlyArray<string>): string =>
  Str.trim(
    execFileSync("git", args, {
      cwd,
      encoding: "utf8",
      stdio: ["ignore", "pipe", "pipe"],
    })
  );

const writeRel = (cwd: string, rel: string, content: string): void => {
  const full = join(cwd, rel);
  mkdirSync(dirname(full), { recursive: true });
  writeFileSync(full, content);
};

let repo = "";
let baseSha = "";

const runSelectorAt = (
  fromSha: string,
  mutate: (dir: string) => void,
  env: Record<string, string> = {}
) => {
  git(repo, ["checkout", "-q", "-B", "ci/test", fromSha]);
  git(repo, ["clean", "-fdx"]);
  mutate(repo);
  git(repo, ["add", "-A"]);
  git(repo, ["commit", "-q", "--allow-empty", "-m", "head"]);
  const outFile = join(repo, ".git", "gh-output.txt");
  writeFileSync(outFile, "");
  const r = spawnSync("node", ["--input-type=module"], {
    cwd: repo,
    input: SELECTOR,
    encoding: "utf8",
    env: {
      ...process.env,
      EVENT_NAME: "pull_request",
      BASE: fromSha,
      GITHUB_OUTPUT: outFile,
      ...env,
    },
  });
  expect(r.status, r.stderr).toBe(0);
  const lines = Arr.filter(
    Str.split("\n")(readFileSync(outFile, "utf8")),
    (l) => l.length > 0
  );
  const map = new Map<string, string>();
  for (const line of lines) {
    const idx = Option.getOrElse(Str.indexOf("=")(line), () => -1);
    map.set(Str.slice(0, idx)(line), Str.slice(idx + 1)(line));
  }
  const hasShards = map.get("has_shards") ?? "";
  const parsed = Schema.decodeSync(MatrixSchema)(map.get("matrix") ?? "");
  return {
    hasShards,
    shards: parsed.shard,
    ids: Arr.map(parsed.shard, (s) => s.id),
  };
};

const runSelector = (
  mutate: (dir: string) => void,
  env: Record<string, string> = {}
) => runSelectorAt(baseSha, mutate, env);

const selectFiles = (files: ReadonlyArray<string>) =>
  runSelector((dir) => {
    for (const rel of files) {
      writeRel(dir, rel, rel === "specs.json" ? `${SPECS_JSON}\n` : "x\n");
    }
  });

beforeAll(() => {
  repo = mkdtempSync(join(tmpdir(), "ps-ci-matrix-"));
  git(repo, ["init", "-q", "-b", "main"]);
  git(repo, ["config", "user.email", "test@example.com"]);
  git(repo, ["config", "user.name", "Test"]);
  writeRel(repo, "specs.json", SPECS_JSON);
  writeRel(repo, "docs/note.md", "base\n");
  writeRel(repo, "packages/core/src/contract/seam.ts", "base\n");
  writeRel(repo, "lean/proofseam.lean", "base\n");
  git(repo, ["add", "-A"]);
  git(repo, ["commit", "-q", "-m", "base"]);
  baseSha = git(repo, ["rev-parse", "HEAD"]);
});

afterAll(() => {
  if (repo.length > 0) rmSync(repo, { recursive: true, force: true });
});

describe("ready.yml affected-path matrix selector", () => {
  it("fails closed on non-PR events, missing base, invalid base, and empty diff", () => {
    for (const env of [
      { EVENT_NAME: "push" },
      { EVENT_NAME: "workflow_dispatch" },
      { BASE: "" },
      { BASE: "0000000000000000000000000000000000000000" },
    ]) {
      const res = runSelector(
        (dir) => writeRel(dir, "README.md", "doc\n"),
        env
      );
      expect(res.hasShards).toBe("true");
      expect(res.ids).toStrictEqual([...ALL_IDS]);
    }
    const empty = runSelector(() => undefined);
    expect(empty.hasShards).toBe("true");
    expect(empty.ids).toStrictEqual([...ALL_IDS]);
  });

  it("defines 4 verifier shards, 3 witness shards, and a Lean-free packages shard", () => {
    const res = runSelector(() => undefined);
    const byId = new Map(Arr.map(res.shards, (s) => [s.id, s] as const));
    expect(byId.get("packages")?.lean).toBeUndefined();
    for (let i = 1; i <= 3; i += 1) {
      const s = byId.get(`witness-${String(i)}`);
      expect(s?.lean).toBe(true);
      expect(s?.test_args).toBe(
        `--project integration-witness --shard=${String(i)}/3 --maxWorkers=2`
      );
    }
    for (let i = 1; i <= 4; i += 1) {
      const s = byId.get(`verifier-${String(i)}`);
      expect(s?.lean).toBe(true);
      expect(s?.test_args).toBe(
        `--project integration-verifier --shard=${String(i)}/4 --maxWorkers=1`
      );
    }
  });

  it("selects zero heavy shards for root markdown, docs, web, release/stitch workflows, non-quickstart examples, and static guard tests", () => {
    for (const file of [
      "docs/guide.md",
      "README.md",
      "AGENTS.md",
      "apps/web/src/pages.ts",
      ".github/workflows/stitch-guard.yml",
      ".github/workflows/release.yml",
      "examples/other/demo.ts",
      "tests/stitch-guard.test.ts",
      "tests/ci-matrix.test.ts",
    ]) {
      const res = selectFiles([file]);
      expect(res.hasShards, file).toBe("false");
      expect(res.ids, file).toStrictEqual([]);
    }
  });

  it("fails closed to all shards for root, workflow, contract, shared core, guard tests, nested unknown markdown, and unrecognized paths", () => {
    for (const file of [
      "package.json",
      "bun.lock",
      "vite.config.ts",
      "tsconfig.json",
      "tsconfig.website.json",
      "toolchain.manifest.json",
      ".node-version",
      ".github/workflows/ready.yml",
      ".semguard/rules/layer-isolation.dl",
      "packages/core/package.json",
      "packages/core/src/index.ts",
      "packages/core/src/mem.ts",
      "packages/core/src/contract/seam.ts",
      "packages/core/src/contract/trajectory.ts",
      "packages/core/src/contract/NOTES.md",
      "packages/core/test/contract/contract.test.ts",
      "tests/axiom1.test.ts",
      "tests/guards.test.ts",
      "tests/lean-check.ts",
      "tests/quickstart.test.ts",
      "tests/sdf-equiv.test.ts",
      "rustfmt.toml",
      "bunfig.toml",
      "alchemy.run.ts",
      "packages/other/src/index.ts",
      "packages/other/README.md",
    ]) {
      const res = selectFiles([file]);
      expect(res.hasShards, file).toBe("true");
      expect(res.ids, file).toStrictEqual([...ALL_IDS]);
    }
  });

  it("selects minimal targeted shards and unions across changed files", () => {
    const cases: ReadonlyArray<
      readonly [ReadonlyArray<string>, ReadonlyArray<string>]
    > = [
      [["packages/cli/src/index.ts"], ["packages", ...WITNESS_IDS]],
      [["packages/cli/src/cli.ts"], ["packages", ...WITNESS_IDS]],
      [["packages/core/src/realize/rust-crate.ts"], ["packages"]],
      [["packages/core/src/realize/index.ts"], ["formal", "packages"]],
      [["packages/core/test/realize/cli.test.ts"], ["packages"]],
      [["packages/core/test/realize/vectors.test.ts"], ["formal", "packages"]],
      [["tests/package-smoke.test.ts"], ["packages"]],
      [
        ["packages/core/src/witness/index.ts"],
        ["packages", ...WITNESS_IDS, ...VERIFIER_IDS],
      ],
      [
        ["packages/core/src/witness/runtime.ts"],
        ["packages", ...WITNESS_IDS, ...VERIFIER_IDS],
      ],
      [
        ["packages/core/src/witness/mem.ts"],
        ["packages", ...WITNESS_IDS, ...VERIFIER_IDS],
      ],
      [
        ["packages/core/src/witness/NOTES.md"],
        ["packages", ...WITNESS_IDS, ...VERIFIER_IDS],
      ],
      [["packages/core/test/witness/witness.test.ts"], [...WITNESS_IDS]],
      [["examples/quickstart/src/pricing.ts"], [...WITNESS_IDS]],
      [["examples/quickstart/README.md"], [...WITNESS_IDS]],
      [["packages/core/src/verifier/index.ts"], ["packages", ...VERIFIER_IDS]],
      [["packages/core/src/verifier/NOTES.md"], ["packages", ...VERIFIER_IDS]],
      [["packages/core/test/verifier/verifier.test.ts"], [...VERIFIER_IDS]],
      [["formal/seam-run.spock"], ["formal"]],
      [["formal/README.md"], ["formal"]],
      [["specs.json"], ["formal"]],
      [
        ["lean/proofseam.lean"],
        ["lean-rust", "packages", ...WITNESS_IDS, ...VERIFIER_IDS],
      ],
      [
        ["lean/lean-toolchain"],
        ["lean-rust", "packages", ...WITNESS_IDS, ...VERIFIER_IDS],
      ],
      [
        ["lean/lakefile.toml"],
        ["lean-rust", "packages", ...WITNESS_IDS, ...VERIFIER_IDS],
      ],
      [
        ["lean/README.md"],
        ["lean-rust", "packages", ...WITNESS_IDS, ...VERIFIER_IDS],
      ],
      [["rust/Cargo.toml"], ["lean-rust", "packages"]],
      [["rust/Cargo.lock"], ["lean-rust", "packages"]],
      [["rust-toolchain.toml"], ["lean-rust", "packages"]],
      [["rust/README.md"], ["lean-rust"]],
      [["deny.toml"], ["lean-rust"]],
      [["rust/proofseam-core/src/lib.rs"], ["lean-rust", "packages"]],
      [
        ["docs/a.md", "packages/cli/src/index.ts", "formal/seam-run.spock"],
        ["formal", "packages", ...WITNESS_IDS],
      ],
      [
        ["docs/a.md", "packages/core/test/verifier/mem.test.ts"],
        [...VERIFIER_IDS],
      ],
      [["docs/a.md", "packages/core/src/contract/seam.ts"], [...ALL_IDS]],
    ];
    for (const [files, expected] of cases) {
      const res = selectFiles(files);
      expect(res.hasShards, Arr.join(files, ",")).toBe("true");
      expect(res.ids, Arr.join(files, ",")).toStrictEqual([...expected]);
    }
  });

  it("derives formal triggers dynamically from specs.json and fails closed when specs.json is missing or invalid", () => {
    git(repo, ["checkout", "-q", "-B", "ci/specs-base", baseSha]);
    git(repo, ["clean", "-fdx"]);
    writeRel(
      repo,
      "specs.json",
      JSON.stringify({
        critical: ["packages/core/src/realize/custom-critical.ts"],
        specs: {
          "formal/custom.spock": {
            covers: ["packages/core/src/realize/custom-spec-cover.ts"],
            twinTestRef: {
              path: "packages/core/test/realize/custom-twin.test.ts",
              test: "custom",
            },
            synced: {
              "packages/core/src/realize/custom-synced.ts": "deadbeef",
            },
          },
        },
        mbt: {
          "packages/core/test/realize/custom-mbt.test.ts": {
            covers: ["packages/core/src/realize/custom-mbt-cover.ts"],
            breaks: [
              {
                file: "packages/core/src/realize/custom-break.ts",
                find: "a",
                replace: "b",
              },
            ],
          },
        },
      })
    );
    git(repo, ["add", "-A"]);
    git(repo, ["commit", "-q", "-m", "custom specs"]);
    const customBase = git(repo, ["rev-parse", "HEAD"]);

    for (const file of [
      "packages/core/src/realize/custom-critical.ts",
      "packages/core/src/realize/custom-spec-cover.ts",
      "packages/core/test/realize/custom-twin.test.ts",
      "packages/core/src/realize/custom-synced.ts",
      "packages/core/test/realize/custom-mbt.test.ts",
      "packages/core/src/realize/custom-mbt-cover.ts",
      "packages/core/src/realize/custom-break.ts",
    ]) {
      const res = runSelectorAt(customBase, (dir) =>
        writeRel(dir, file, "x\n")
      );
      expect(res.hasShards, file).toBe("true");
      expect(res.ids, file).toStrictEqual(["formal", "packages"]);
    }

    const missing = runSelector((dir) => {
      git(dir, ["rm", "-q", "specs.json"]);
      writeRel(dir, "docs/guide.md", "doc\n");
    });
    expect(missing.hasShards).toBe("true");
    expect(missing.ids).toStrictEqual([...ALL_IDS]);

    const corrupt = runSelector((dir) => {
      writeRel(dir, "specs.json", "{not-json");
      writeRel(dir, "docs/guide.md", "doc\n");
    });
    expect(corrupt.hasShards).toBe("true");
    expect(corrupt.ids).toStrictEqual([...ALL_IDS]);
  });

  it("fails closed to all shards when specs.json contains glob characters or symbol suffixes", () => {
    const cases: ReadonlyArray<readonly [string, unknown]> = [
      [
        "mbt glob cover",
        {
          mbt: {
            "packages/core/test/realize/g.test.ts": {
              covers: ["packages/core/src/realize/**"],
              breaks: [
                {
                  file: "packages/core/src/realize/other.ts",
                  find: "a",
                  replace: "b",
                },
              ],
            },
          },
        },
      ],
      [
        "spec glob cover",
        {
          specs: {
            "formal/a.spock": {
              covers: ["packages/core/src/realize/*.ts"],
            },
          },
        },
      ],
      [
        "spec synced symbol suffix",
        {
          specs: {
            "formal/a.spock": {
              covers: ["packages/core/src/realize/s.ts"],
              synced: {
                "packages/core/src/realize/s.ts#foo": "deadbeef",
              },
            },
          },
        },
      ],
    ];
    for (const [label, spec] of cases) {
      git(repo, ["checkout", "-q", "-B", "ci/specs-glob", baseSha]);
      git(repo, ["clean", "-fdx"]);
      writeRel(repo, "specs.json", JSON.stringify(spec));
      git(repo, ["add", "-A"]);
      git(repo, ["commit", "-q", "-m", label]);
      const customBase = git(repo, ["rev-parse", "HEAD"]);
      const res = runSelectorAt(customBase, (dir) =>
        writeRel(dir, "packages/core/src/realize/other.ts", "x\n")
      );
      expect(res.hasShards, label).toBe("true");
      expect(res.ids, label).toStrictEqual([...ALL_IDS]);
    }
  });

  it("fails closed on unknown or unhandled specs.json keys and routes *.spock and *.spec.json anywhere to formal", () => {
    const unknownKeyCases: ReadonlyArray<readonly [string, unknown]> = [
      [
        "proofs",
        {
          proofs: {
            "packages/core/test/realize/a.proof.ts": {
              kind: "every",
              covers: ["packages/core/src/realize/m.ts"],
              breaks: [
                {
                  file: "packages/core/src/realize/m.ts",
                  find: "a",
                  replace: "b",
                },
              ],
            },
          },
        },
      ],
      [
        "includes",
        {
          includes: ["packages/core/src/realize/more.json"],
        },
      ],
      [
        "kani",
        {
          kani: {
            "rust/proofseam-core/src/k.rs": {
              mode: "gate",
              covers: ["rust/proofseam-core/src/lib.rs"],
              synced: { "rust/proofseam-core/src/lib.rs": "deadbeef" },
            },
          },
        },
      ],
      [
        "spec conform",
        {
          specs: {
            "formal/a.spock": {
              covers: ["packages/core/src/realize/a.ts"],
              conform: { trace: "packages/core/test/realize/t.ndjson" },
            },
          },
        },
      ],
      [
        "mbt generated",
        {
          mbt: {
            "packages/core/test/realize/g.test.ts": {
              covers: ["packages/core/src/realize/a.ts"],
              generated: ["packages/core/src/realize/gen.ts"],
            },
          },
        },
      ],
    ];
    for (const [label, spec] of unknownKeyCases) {
      git(repo, ["checkout", "-q", "-B", "ci/specs-unknown", baseSha]);
      git(repo, ["clean", "-fdx"]);
      writeRel(repo, "specs.json", JSON.stringify(spec));
      git(repo, ["add", "-A"]);
      git(repo, ["commit", "-q", "-m", label]);
      const customBase = git(repo, ["rev-parse", "HEAD"]);
      const res = runSelectorAt(customBase, (dir) =>
        writeRel(dir, "packages/core/src/realize/other.ts", "x\n")
      );
      expect(res.hasShards, label).toBe("true");
      expect(res.ids, label).toStrictEqual([...ALL_IDS]);
    }

    const specFileCases: ReadonlyArray<
      readonly [string, ReadonlyArray<string>]
    > = [
      ["packages/core/src/realize/z.spock", ["formal", "packages"]],
      ["packages/core/src/realize/z.spec.json", ["formal", "packages"]],
      ["docs/extra.spock", ["formal"]],
      ["nested/sibling.spock", ["formal"]],
      ["nested/sibling.spec.json", ["formal"]],
    ];
    for (const [file, expected] of specFileCases) {
      const res = selectFiles([file]);
      expect(res.hasShards, file).toBe("true");
      expect(res.ids, file).toStrictEqual([...expected]);
    }
  });

  it("handles renames and deletions fail-closed", () => {
    const renamed = runSelector((dir) => {
      mkdirSync(join(dir, "docs"), { recursive: true });
      git(dir, ["mv", "packages/core/src/contract/seam.ts", "docs/seam.md"]);
    });
    expect(renamed.hasShards).toBe("true");
    expect(renamed.ids).toStrictEqual([...ALL_IDS]);

    const renamedNestedMd = runSelector((dir) => {
      mkdirSync(join(dir, "packages/core/src/verifier"), { recursive: true });
      git(dir, ["mv", "docs/note.md", "packages/core/src/verifier/note.md"]);
    });
    expect(renamedNestedMd.hasShards).toBe("true");
    expect(renamedNestedMd.ids).toStrictEqual(["packages", ...VERIFIER_IDS]);

    const deleted = runSelector((dir) => {
      git(dir, ["rm", "-q", "lean/proofseam.lean"]);
    });
    expect(deleted.hasShards).toBe("true");
    expect(deleted.ids).toStrictEqual([
      "lean-rust",
      "packages",
      ...WITNESS_IDS,
      ...VERIFIER_IDS,
    ]);
  });

  it("enforces fail-closed ready gate semantics and workflow invariants", () => {
    const cases: ReadonlyArray<readonly [string, string, string, number]> = [
      ["success", "true", "success", 0],
      ["success", "false", "skipped", 0],
      ["success", "false", "success", 0],
      ["success", "true", "skipped", 1],
      ["success", "", "skipped", 1],
      ["success", "false", "failure", 1],
      ["success", "false", "cancelled", 1],
      ["success", "true", "failure", 1],
      ["failure", "false", "skipped", 1],
      ["cancelled", "false", "skipped", 1],
      ["skipped", "true", "success", 1],
    ];
    for (const [st, has, sh, code] of cases) {
      const r = spawnSync("bash", ["-c", READY_GATE], {
        encoding: "utf8",
        env: {
          ...process.env,
          STATIC_RESULT: st,
          HAS_SHARDS: has,
          SHARDS_RESULT: sh,
        },
      });
      expect(r.status, `${st}/${has}/${sh}`).toBe(code);
    }
    expect(WORKFLOW).toContain(
      "if: needs.static.result == 'success' && needs.static.outputs.has_shards == 'true'"
    );
    expect(WORKFLOW).toContain(
      "matrix: ${{ fromJson(needs.static.outputs.matrix) }}"
    );
    expect(WORKFLOW).toContain("persist-credentials: false");
    expect(WORKFLOW).toContain("runs-on: ubuntu-latest");
  });
});
