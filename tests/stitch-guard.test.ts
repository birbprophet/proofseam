import { execFileSync, spawnSync } from "node:child_process";
import {
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { afterAll, beforeAll, describe, expect, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

const WORKFLOW = readFileSync(
  join(
    fileURLToPath(new URL("../", import.meta.url)),
    ".github/workflows/stitch-guard.yml"
  ),
  "utf8"
);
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
const FENCE = extractScript("Enforce apps/web path fence and net LOC cap");
const AGENT_LOCK = extractScript("Verify Agent-Native and SEO lock");
const git = (cwd: string, args: ReadonlyArray<string>): string =>
  Str.trim(
    execFileSync("git", args, {
      cwd,
      encoding: "utf8",
      stdio: ["ignore", "pipe", "pipe"],
    })
  );
const writeRel = (cwd: string, rel: string, content: string | Buffer) => {
  const full = join(cwd, rel);
  mkdirSync(dirname(full), { recursive: true });
  writeFileSync(full, content);
};
const lines = (n: number, p = "r") =>
  `${Arr.join(
    Arr.makeBy(n, (i) => `${p}-${String(i)}`),
    "\n"
  )}\n`;

let repo = "";
let baseSha = "";
const runFence = (
  mutate: (dir: string) => void,
  env: Record<string, string> = {}
) => {
  git(repo, ["checkout", "-q", "-B", "stitch/test", baseSha]);
  git(repo, ["clean", "-fdx"]);
  mutate(repo);
  git(repo, ["add", "-A"]);
  git(repo, ["commit", "-q", "--allow-empty", "-m", "head"]);
  const r = spawnSync("node", ["--input-type=module"], {
    cwd: repo,
    input: FENCE,
    encoding: "utf8",
    env: {
      ...process.env,
      BASE_SHA: baseSha,
      HEAD_SHA: git(repo, ["rev-parse", "HEAD"]),
      MAX_NET_ADDED_LINES: "100",
      ...env,
    },
  });
  return { status: r.status, out: `${r.stdout}${r.stderr}` };
};

const DIST_FILES = Str.split(
  "index.html llms.txt llms-full.txt robots.txt sitemap.xml openapi.json _headers .well-known/api-catalog .well-known/ai-catalog.json .well-known/ard.json .well-known/agent-skills/index.json .well-known/mcp/server-card.json .well-known/mcp.json .well-known/agent-card.json",
  " "
);
const distContent = (rel: string): string => {
  if (rel === "index.html")
    return '<link rel="canonical"><link rel="describedby" href="/llms.txt"><link rel="api-catalog"><meta name="description" content="ok"><script type="application/ld+json">{}</script>';
  if (rel === "robots.txt")
    return "Content-Signal: search=yes\nSitemap: https://www.proofseam.com/sitemap.xml\n";
  return Str.endsWith(".json")(rel) || Str.endsWith("api-catalog")(rel)
    ? "{}"
    : "ok\n";
};
const runDist = (mutate: (dir: string) => void) => {
  const dir = mkdtempSync(join(tmpdir(), "stitch-dist-"));
  try {
    for (const rel of DIST_FILES) writeRel(dir, rel, distContent(rel));
    mutate(dir);
    const r = spawnSync("node", ["--input-type=module"], {
      cwd: dir,
      input: AGENT_LOCK,
      encoding: "utf8",
      env: { ...process.env, WEB_DIST_DIR: dir },
    });
    return { status: r.status, out: `${r.stdout}${r.stderr}` };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};

describe("stitch-guard workflow", () => {
  beforeAll(() => {
    repo = mkdtempSync(join(tmpdir(), "stitch-guard-"));
    git(repo, ["init", "-q", "-b", "main"]);
    git(repo, ["config", "user.email", "t@example.com"]);
    git(repo, ["config", "user.name", "T"]);
    writeRel(repo, "apps/web/src/base.css", lines(20, "b"));
    writeRel(repo, "apps/web/src/pages.ts", lines(5, "p"));
    writeRel(
      repo,
      "packages/core/src/contract/index.ts",
      "export const x = 1;\n"
    );
    writeRel(repo, "package.json", "{}\n");
    git(repo, ["add", "."]);
    git(repo, ["commit", "-q", "-m", "base"]);
    baseSha = git(repo, ["rev-parse", "HEAD"]);
  });
  afterAll(() => {
    if (repo !== "") rmSync(repo, { recursive: true, force: true });
  });

  it("declares pinned actions, read permissions, stitch triggers, and web locks", () => {
    for (const s of [
      "permissions:\n  contents: read",
      "cancel-in-progress: true",
      "startsWith(github.head_ref, 'stitch/')",
      "contains(github.event.pull_request.labels.*.name, 'stitch')",
      "vp run web:check",
      "vp run web:build",
      "vp run web:test",
    ])
      expect(WORKFLOW).toContain(s);
    const uses = Arr.fromIterable(Str.matchAll(/uses:\s*([^\s]+)/gu)(WORKFLOW));
    expect(uses.length).toBeGreaterThanOrEqual(2);
    for (const m of uses) expect(m[1]).toMatch(/@[0-9a-f]{40}$/u);
  });

  it.each([
    ["apps/web/src/pages.ts", 15, "p", "net=10"],
    ["apps/web/stitch-loops.md", 100, "c", "net=100"],
    ["apps/web/src/base.css", 10, "b", "net=-10"],
  ])("allows %s with %i lines", (file, count, prefix, token) => {
    const res = runFence((d) => writeRel(d, file, lines(count, prefix)));
    expect(res.status).toBe(0);
    expect(res.out).toContain(token);
  });

  it.each(
    Str.split(
      "packages/core/src/contract/new.ts lean/Proofseam.lean rust/core/src/lib.rs formal/spec.tla .github/workflows/ready.yml .github/workflows/stitch-guard.yml package.json apps/web-spoof/index.ts",
      " "
    )
  )("rejects forbidden path %s", (file) => {
    const res = runFence((d) => writeRel(d, file, "x\n"));
    expect(res.status, file).toBe(1);
    expect(res.out, file).toContain("allowlist");
  });

  it.each([
    [
      "mixed",
      (d: string) => {
        writeRel(d, "apps/web/src/pages.ts", lines(6, "p"));
        writeRel(d, "package.json", '{"a":1}\n');
      },
      "allowlist",
    ],
    [
      "rename-in",
      (d: string) =>
        git(d, ["mv", "packages/core/src/contract/index.ts", "apps/web/m.ts"]),
      "allowlist",
    ],
    [
      "rename-out",
      (d: string) => git(d, ["mv", "apps/web/src/pages.ts", "packages/m.ts"]),
      "allowlist",
    ],
    [
      "loc-cap",
      (d: string) => writeRel(d, "apps/web/big.txt", lines(101, "o")),
      "exceeds cap +100",
    ],
    ["empty", () => undefined, "Empty diff"],
    [
      "symlink",
      (d: string) => symlinkSync("../../package.json", join(d, "apps/web/l")),
      "symlink",
    ],
    [
      "binary",
      (d: string) =>
        writeRel(d, "apps/web/public/b.bin", Buffer.from([0, 1, 2, 0])),
      "Binary diff",
    ],
  ])("rejects %s", (_, mutate, msg) => {
    const res = runFence(mutate);
    expect(res.status).toBe(1);
    expect(res.out).toContain(msg);
  });
  it("rejects invalid BASE_SHA", () => {
    expect(
      runFence((d) => writeRel(d, "apps/web/src/pages.ts", lines(6, "p")), {
        BASE_SHA: "bad",
      }).status
    ).toBe(1);
  });

  it("validates Agent-Native and SEO lock markers in built dist", () => {
    expect(runDist(() => undefined).status).toBe(0);
    expect(
      runDist((d) => rmSync(join(d, ".well-known/ai-catalog.json"))).status
    ).toBe(1);
    expect(
      runDist((d) =>
        writeRel(d, "index.html", '<link rel="stylesheet" href="/a.css">')
      ).status
    ).toBe(1);
  });
});
