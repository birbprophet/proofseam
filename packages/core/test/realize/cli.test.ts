import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { afterEach, assert, describe, it } from "@effect/vitest";
import {
  CrateAuditSummary,
  CrateVerifySummary,
  runCli,
} from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const REPO = fileURLToPath(new URL("../../../..", import.meta.url));
const LIB =
  "#![no_std]\n#![forbid(unsafe_code)]\npub fn add(a: u64, b: u64) -> u64 {\n    a.wrapping_add(b)\n}\n";
const TESTS =
  "#[cfg(test)]\nmod tests {\n    extern crate std;\n    use std::vec::Vec;\n    #[test]\n    fn adds() { let v: Vec<u64> = Vec::new(); assert_eq!(super::add(1, 0), 1 + v.len() as u64); }\n}\n";
const pkg = (name: string) => `[package]\nname = "${name}"\nedition = "2024"\n`;

const roots: Array<string> = [];
afterEach(() => {
  for (const root of roots.splice(0))
    fs.rmSync(root, { recursive: true, force: true });
});

const tree = (files: Record<string, string>) => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-cli-")));
  roots.push(root);
  for (const [rel, text] of Rec.toEntries(files)) {
    const full = join(root, rel);
    fs.mkdirSync(dirname(full), { recursive: true });
    fs.writeFileSync(full, text);
  }
  return root;
};

const crate = (dir: string, name: string, lib = LIB) => ({
  [`${dir}/Cargo.toml`]: pkg(name),
  [`${dir}/src/lib.rs`]: lib,
});

const run = (args: ReadonlyArray<string>) => E.exit(runCli(args));
const ok = E.fnUntraced(function* (args: ReadonlyArray<string>) {
  const ex = yield* run(args);
  if (Exit.isFailure(ex)) return assert.fail(`expected success: ${String(ex)}`);
  return ex.value;
});
const errorOf = E.fnUntraced(function* (args: ReadonlyArray<string>) {
  const ex = yield* run(args);
  if (Exit.isSuccess(ex)) return assert.fail("expected failure");
  return String(ex.cause);
});
const audit = (out: string) =>
  S.decodeSync(S.fromJsonString(CrateAuditSummary))(out);
const first = (out: string) =>
  audit(out).crates[0] ?? assert.fail("missing crate report");

describe("proofseam-realize delegated CLI", () => {
  it.effect("prints help and rejects bad usage", () =>
    E.gen(function* () {
      for (const h of [["--help"], ["-h"], ["audit", "--help"]]) {
        const r = yield* ok(h);
        assert.strictEqual(r.exitCode, 0);
        assert.isTrue(Str.includes("proofseam-realize audit")(r.output));
      }
      for (const args of [
        [],
        ["bogus"],
        ["audit", "--bogus"],
        ["audit", ".", "--json", "--markdown"],
        ["audit", "a", "b"],
        ["audit", "--cwd", tree({})],
        ["verify", "--request", "x.json"],
        ["verify", "."],
      ]) {
        const ex = yield* run(args);
        assert.isTrue(Exit.isFailure(ex), A.join(args, " "));
      }
      const err = yield* errorOf(["verify", ".", "--request", "bad.json"]);
      assert.isTrue(Str.includes("unreadable")(err));
    })
  );

  it.effect("audits cleanly, deterministically, and gates rejected trees", () =>
    E.gen(function* () {
      const root = tree({
        ...crate("c", "fixture_ok"),
        "bad/Cargo.toml": pkg("std-crate"),
        "bad/src/lib.rs":
          "pub fn bad() { let _ = std::vec::Vec::<u64>::new(); }\n",
        "proofseam.json": JSON.stringify({
          version: 1,
          realize: { crates: [{ path: "c" }] },
        }),
      });
      const args = ["audit", "c", "--cwd", root, "--json"];
      const a = yield* ok(args);
      const b = yield* ok(args);
      assert.strictEqual(a.exitCode, 0);
      assert.strictEqual(a.output, b.output);
      assert.isFalse(Str.includes(tmpdir())(a.output));
      const summary = audit(a.output);
      assert.deepStrictEqual(
        [summary.ok, summary.blocking, summary.mode, summary.crates.length],
        [true, false, "advisory", 1]
      );
      assert.deepStrictEqual(
        [
          first(a.output).crate,
          first(a.output).verdict,
          first(a.output).issues,
        ],
        ["c", "pass", []]
      );
      const cfg = yield* ok(["audit", "--cwd", root, "--json"]);
      assert.strictEqual(audit(cfg.output).crates[0]?.crate, "c");
      const gate = yield* ok([
        "audit",
        "bad",
        "--cwd",
        root,
        "--gate",
        "--markdown",
      ]);
      assert.strictEqual(gate.exitCode, 2);
      assert.isTrue(Str.includes("REJECTED")(gate.output));
    })
  );

  it.effect(
    "self-audits rust/proofseam-core and reports verify rejections",
    () =>
      E.gen(function* () {
        const self = yield* ok([
          "audit",
          "rust/proofseam-core",
          "--cwd",
          REPO,
          "--json",
        ]);
        assert.strictEqual(self.exitCode, 0);
        const c = first(self.output);
        assert.deepStrictEqual(
          [c.crate, c.crateName, c.verdict, c.workspaceRoot, c.issues],
          ["rust/proofseam-core", "proofseam-core", "pass", "rust", []]
        );
        const strict = first(
          (yield* ok([
            "audit",
            "rust/proofseam-core",
            "--cwd",
            REPO,
            "--json",
            "--exclude-cfg-test",
            "--trim-workspace",
            "--gate",
          ])).output
        );
        assert.isFalse(A.some(strict.functions, Str.includes("tests::")));
        const root = tree({
          ...crate("c", "fixture_ok", `${LIB}${TESTS}`),
          "req.json": JSON.stringify({ crateManifest: { crateRoot: "c" } }),
          "bad.json": "{",
        });
        const base = ["verify", ".", "--cwd", root, "--request", "req.json"];
        const adv = yield* ok([
          ...base,
          "--json",
          "--trim-workspace",
          "--exclude-cfg-test",
        ]);
        assert.strictEqual(adv.exitCode, 0);
        const s = yield* S.decodeEffect(S.fromJsonString(CrateVerifySummary))(
          adv.output
        );
        assert.deepStrictEqual(
          [s.command, s.ok, s.blocking, s.outcome._tag],
          ["verify", false, false, "Rejected"]
        );
        const gate = yield* ok([...base, "--gate", "--markdown"]);
        assert.strictEqual(gate.exitCode, 2);
        assert.isTrue(Str.includes("Stage: `validate`")(gate.output));
        assert.isTrue(
          Str.includes("rejected at validate")((yield* ok(base)).output)
        );
        assert.isTrue(
          Str.includes("not JSON")(
            yield* errorOf([
              "verify",
              ".",
              "--cwd",
              root,
              "--request",
              "bad.json",
            ])
          )
        );
      })
  );
});
