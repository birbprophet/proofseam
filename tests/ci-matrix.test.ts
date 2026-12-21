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
  it("scopes push with a valid ancestor base and fails closed on invalid bases, non-ancestors, empty diffs, and workflow_dispatch", () => {
    const pushScopedDoc = runSelector(
      (dir) => writeRel(dir, "README.md", "doc\n"),
      { EVENT_NAME: "push", BASE: baseSha }
    );
    expect(pushScopedDoc.hasShards).toBe("false");
    expect(pushScopedDoc.ids).toStrictEqual([]);

    const pushScopedCli = runSelector(
      (dir) => writeRel(dir, "packages/cli/src/index.ts", "export {};\n"),
      { EVENT_NAME: "push", BASE: baseSha }
    );
    expect(pushScopedCli.hasShards).toBe("true");
    expect(pushScopedCli.ids).toStrictEqual(["packages", ...WITNESS_IDS]);

    git(repo, ["checkout", "-q", "-B", "ci/diverged", baseSha]);
    git(repo, ["clean", "-fdx"]);
    writeRel(repo, "docs/diverged.md", "diverged\n");
    git(repo, ["add", "-A"]);
    git(repo, ["commit", "-q", "-m", "diverged"]);
    const divergedSha = git(repo, ["rev-parse", "HEAD"]);

    const pushDiverged = runSelector(
      (dir) => writeRel(dir, "README.md", "doc\n"),
      { EVENT_NAME: "push", BASE: divergedSha }
    );
    expect(pushDiverged.hasShards).toBe("true");
    expect(pushDiverged.ids).toStrictEqual([...ALL_IDS]);

    const prDiverged = runSelector(
      (dir) => writeRel(dir, "README.md", "doc\n"),
      { EVENT_NAME: "pull_request", BASE: divergedSha }
    );
    expect(prDiverged.hasShards).toBe("false");
    expect(prDiverged.ids).toStrictEqual([]);

    git(repo, ["checkout", "-q", "--orphan", "ci/orphan"]);
    git(repo, ["clean", "-fdx"]);
    writeRel(repo, "README.md", "orphan\n");
    git(repo, ["add", "-A"]);
    git(repo, ["commit", "-q", "-m", "orphan"]);
    const orphanSha = git(repo, ["rev-parse", "HEAD"]);

    for (const env of [
      { EVENT_NAME: "push", BASE: "" },
      { EVENT_NAME: "push", BASE: "0000000000000000000000000000000000000000" },
      { EVENT_NAME: "push", BASE: "1111111111111111111111111111111111111111" },
      { EVENT_NAME: "push", BASE: "main" },
      { EVENT_NAME: "push", BASE: "--all" },
      { EVENT_NAME: "push", BASE: orphanSha },
      { EVENT_NAME: "workflow_dispatch", BASE: baseSha },
      { EVENT_NAME: "workflow_dispatch", BASE: "" },
      { EVENT_NAME: "schedule", BASE: baseSha },
      { EVENT_NAME: "pull_request", BASE: "" },
      {
        EVENT_NAME: "pull_request",
        BASE: "0000000000000000000000000000000000000000",
      },
      {
        EVENT_NAME: "pull_request",
        BASE: "1111111111111111111111111111111111111111",
      },
      { EVENT_NAME: "pull_request", BASE: "main" },
      { EVENT_NAME: "pull_request", BASE: "--all" },
    ]) {
      const res = runSelector(
        (dir) => writeRel(dir, "README.md", "doc\n"),
        env
      );
      expect(res.hasShards, `${env.EVENT_NAME}:${env.BASE}`).toBe("true");
      expect(res.ids, `${env.EVENT_NAME}:${env.BASE}`).toStrictEqual([
        ...ALL_IDS,
      ]);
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
        `--project integration-verifier --shard=${String(i)}/4 --maxWorkers=2`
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
      [["packages/core/src/realize/z.spock"], ["formal", "packages"]],
      [["docs/extra.spock"], ["formal"]],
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

    const invalidSpecs: ReadonlyArray<readonly [string, string]> = [
      [
        "unknown top-level key",
        JSON.stringify({ includes: ["packages/core/src/realize/more.json"] }),
      ],
      [
        "proofs key",
        JSON.stringify({
          proofs: {
            "packages/core/test/realize/a.proof.ts": {
              kind: "every",
              covers: ["packages/core/src/realize/m.ts"],
            },
          },
        }),
      ],
      [
        "unknown spec entry key",
        JSON.stringify({
          specs: {
            "formal/a.spock": {
              mode: "gate",
              conform: { trace: "packages/core/test/realize/t.ndjson" },
            },
          },
        }),
      ],
      [
        "unknown mbt entry key",
        JSON.stringify({
          mbt: {
            "packages/core/test/realize/g.test.ts": {
              generated: ["packages/core/src/realize/gen.ts"],
            },
          },
        }),
      ],
      [
        "glob cover",
        JSON.stringify({
          mbt: {
            "packages/core/test/realize/g.test.ts": {
              covers: ["packages/core/src/realize/**"],
              breaks: [],
            },
          },
        }),
      ],
      [
        "synced #symbol",
        JSON.stringify({
          specs: {
            "formal/a.spock": {
              synced: {
                "packages/core/src/realize/s.ts#foo": "deadbeef",
              },
            },
          },
        }),
      ],
    ];
    for (const [label, json] of invalidSpecs) {
      const res = runSelector((dir) => {
        writeRel(dir, "specs.json", json);
        writeRel(dir, "docs/guide.md", "doc\n");
      });
      expect(res.hasShards, label).toBe("true");
      expect(res.ids, label).toStrictEqual([...ALL_IDS]);
    }
  });

  it("fails closed to all shards when HEAD tracks any *.spec.json sidecar manifest", () => {
    for (const file of [
      "sidecar.spec.json",
      "formal/x.spec.json",
      "packages/core/src/realize/z.spec.json",
      "docs/extra.SPEC.JSON",
    ]) {
      const added = selectFiles([file]);
      expect(added.hasShards, `added:${file}`).toBe("true");
      expect(added.ids, `added:${file}`).toStrictEqual([...ALL_IDS]);
    }

    for (const sidecar of ["formal/x.spec.json", "docs/extra.SPEC.JSON"]) {
      git(repo, ["checkout", "-q", "-B", "ci/sidecar-base", baseSha]);
      git(repo, ["clean", "-fdx"]);
      writeRel(
        repo,
        sidecar,
        JSON.stringify({ covers: ["packages/core/src/realize/rust-crate.ts"] })
      );
      git(repo, ["add", "-A"]);
      git(repo, ["commit", "-q", "-m", "track sidecar"]);
      const sidecarBase = git(repo, ["rev-parse", "HEAD"]);

      const prDoc = runSelectorAt(sidecarBase, (dir) =>
        writeRel(dir, "docs/guide.md", "doc\n")
      );
      expect(prDoc.hasShards, `pr-doc:${sidecar}`).toBe("true");
      expect(prDoc.ids, `pr-doc:${sidecar}`).toStrictEqual([...ALL_IDS]);

      const prCovered = runSelectorAt(sidecarBase, (dir) =>
        writeRel(dir, "packages/core/src/realize/rust-crate.ts", "x\n")
      );
      expect(prCovered.hasShards, `pr-covered:${sidecar}`).toBe("true");
      expect(prCovered.ids, `pr-covered:${sidecar}`).toStrictEqual([
        ...ALL_IDS,
      ]);

      const pushDoc = runSelectorAt(
        sidecarBase,
        (dir) => writeRel(dir, "docs/guide.md", "doc\n"),
        { EVENT_NAME: "push", BASE: sidecarBase }
      );
      expect(pushDoc.hasShards, `push-doc:${sidecar}`).toBe("true");
      expect(pushDoc.ids, `push-doc:${sidecar}`).toStrictEqual([...ALL_IDS]);

      const removed = runSelectorAt(sidecarBase, (dir) => {
        git(dir, ["rm", "-q", sidecar]);
      });
      expect(removed.hasShards, `removed:${sidecar}`).toBe("true");
      expect(removed.ids, `removed:${sidecar}`).toStrictEqual(["formal"]);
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
    const cases: ReadonlyArray<
      readonly [string, string, string, string, number]
    > = [
      ["success", "success", "true", "success", 0],
      ["success", "success", "false", "skipped", 0],
      ["success", "success", "false", "success", 0],
      ["success", "success", "true", "skipped", 1],
      ["success", "success", "", "skipped", 1],
      ["success", "success", "false", "failure", 1],
      ["success", "success", "false", "cancelled", 1],
      ["success", "success", "true", "failure", 1],
      ["success", "failure", "false", "skipped", 1],
      ["success", "cancelled", "false", "skipped", 1],
      ["success", "skipped", "true", "success", 1],
      ["failure", "success", "false", "skipped", 1],
      ["cancelled", "success", "false", "skipped", 1],
      ["skipped", "success", "true", "success", 1],
    ];
    for (const [pl, st, has, sh, code] of cases) {
      const r = spawnSync("bash", ["-c", READY_GATE], {
        encoding: "utf8",
        env: {
          ...process.env,
          PLAN_RESULT: pl,
          STATIC_RESULT: st,
          HAS_SHARDS: has,
          SHARDS_RESULT: sh,
        },
      });
      expect(r.status, `${pl}/${st}/${has}/${sh}`).toBe(code);
    }
    const planStart = findFrom(WORKFLOW, "\n  plan:\n", 0);
    const staticStart = findFrom(WORKFLOW, "\n  static:\n", 0);
    const shardsStart = findFrom(WORKFLOW, "\n  shards:\n", 0);
    const readyStart = findFrom(WORKFLOW, "\n  ready:\n", 0);
    const planBlock = Str.slice(planStart, staticStart)(WORKFLOW);
    const staticBlock = Str.slice(staticStart, shardsStart)(WORKFLOW);
    const shardsBlock = Str.slice(shardsStart, readyStart)(WORKFLOW);
    const readyBlock = Str.slice(readyStart)(WORKFLOW);

    expect(planStart).toBeGreaterThan(-1);
    expect(planBlock).not.toContain("setup-vp");
    expect(planBlock).not.toContain("toolchain lint");
    expect(planBlock).not.toContain("toolchain guard");
    expect(staticBlock).not.toContain("needs:");
    expect(shardsBlock).toContain("needs: [plan]");
    expect(readyBlock).toContain("needs: [plan, static, shards]");
    expect(WORKFLOW).toContain(
      "if: needs.plan.result == 'success' && needs.plan.outputs.has_shards == 'true'"
    );
    expect(WORKFLOW).toContain(
      "matrix: ${{ fromJson(needs.plan.outputs.matrix) }}"
    );
    expect(WORKFLOW).toContain(
      "formal|formal/*|specs.json|*.spock|*.spec.json)"
    );
    expect(WORKFLOW).toContain("persist-credentials: false");
    expect(WORKFLOW).toContain("runs-on: ubuntu-latest");
  });
});
