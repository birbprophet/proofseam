import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import {
  CrateAuditSummary,
  CrateVerifySummary,
  runCli,
} from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  NS,
  PKG,
  withTempTreeEffect as tmp,
} from "./rust-crate-exec-test-helpers.ts";

const REPO = fileURLToPath(new URL("../../../..", import.meta.url));
const LIB = `${NS}pub fn add(a: u64, b: u64) -> u64 { a.wrapping_add(b) }\n`;
const TESTS =
  "#[cfg(test)]\nmod tests {\n  extern crate std;\n  use std::vec::Vec;\n  #[test]\n  fn adds() { let v: Vec<u64> = Vec::new(); assert_eq!(super::add(1, 0), 1 + v.len() as u64); }\n}\n";
const crate = (dir: string, name: string, lib = LIB) => ({
  [`${dir}/Cargo.toml`]: PKG({ name }),
  [`${dir}/src/lib.rs`]: lib,
});
const run = (av: ReadonlyArray<string>) => E.exit(runCli(av));
const ok = E.fnUntraced(function* (av: ReadonlyArray<string>) {
  const ex = yield* run(av);
  return Exit.isFailure(ex)
    ? assert.fail(`expected success: ${String(ex)}`)
    : ex.value;
});
const err = E.fnUntraced(function* (av: ReadonlyArray<string>) {
  const ex = yield* run(av);
  return Exit.isSuccess(ex)
    ? assert.fail("expected failure")
    : String(ex.cause);
});
const aud = (out: string) =>
  S.decodeSync(S.fromJsonString(CrateAuditSummary))(out);
const c0 = (out: string) =>
  aud(out).crates[0] ?? assert.fail("missing crate report");
const eq = assert.deepStrictEqual;
const has = (sub: string, s: string) => assert.isTrue(Str.includes(sub)(s));

describe("proofseam-realize delegated CLI", () => {
  it.effect("prints help and rejects bad usage", () =>
    E.gen(function* () {
      for (const h of [["--help"], ["-h"], ["audit", "--help"]]) {
        const r = yield* ok(h);
        assert.strictEqual(r.exitCode, 0);
        has("proofseam-realize audit", r.output);
      }
      yield* tmp({
        prefix: "ps-cli-",
        fn: (empty) =>
          E.gen(function* () {
            for (const av of [
              [],
              ["bogus"],
              ["audit", "--bogus"],
              ["audit", ".", "--json", "--markdown"],
              ["audit", "a", "b"],
              ["audit", "--cwd", empty],
              ["verify", "--request", "x.json"],
              ["verify", "."],
            ])
              assert.isTrue(Exit.isFailure(yield* run(av)), A.join(av, " "));
          }),
      });
      has("unreadable", yield* err(["verify", ".", "--request", "bad.json"]));
    })
  );

  it.effect("audits cleanly, deterministically, and gates rejected trees", () =>
    tmp({
      prefix: "ps-cli-",
      files: {
        ...crate("c", "fixture_ok"),
        "bad/Cargo.toml": PKG({ name: "std-crate" }),
        "bad/src/lib.rs":
          "pub fn bad() { let _ = std::vec::Vec::<u64>::new(); }\n",
        "proofseam.json": JSON.stringify({
          version: 1,
          realize: { crates: [{ path: "c" }] },
        }),
      },
      fn: (root) =>
        E.gen(function* () {
          const av = ["audit", "c", "--cwd", root, "--json"];
          const [a, b] = [yield* ok(av), yield* ok(av)];
          eq(
            [a.exitCode, a.output === b.output, Str.includes(root)(a.output)],
            [0, true, false]
          );
          const sm = aud(a.output);
          eq(
            [sm.ok, sm.blocking, sm.mode, sm.crates.length],
            [true, false, "advisory", 1]
          );
          const f = c0(a.output);
          eq([f.crate, f.verdict, f.issues], ["c", "pass", []]);
          const def = yield* ok(["audit", "--cwd", root, "--json"]);
          assert.strictEqual(aud(def.output).crates[0]?.crate, "c");
          const gate = yield* ok([
            "audit",
            "bad",
            "--cwd",
            root,
            "--gate",
            "--markdown",
          ]);
          assert.strictEqual(gate.exitCode, 2);
          has("REJECTED", gate.output);
        }),
    })
  );

  it.effect(
    "self-audits rust/proofseam-core and reports verify rejections",
    () =>
      E.gen(function* () {
        const av = [
          "audit",
          "rust/proofseam-core",
          "--cwd",
          REPO,
          "--trim-workspace",
          "--json",
        ];
        const self = yield* ok(av);
        const c = c0(self.output);
        eq(
          [
            self.exitCode,
            c.crate,
            c.crateName,
            c.verdict,
            c.workspaceRoot,
            c.issues,
          ],
          [0, "rust/proofseam-core", "proofseam-core", "pass", "rust", []]
        );
        const st = c0(
          (yield* ok([...av, "--exclude-cfg-test", "--gate"])).output
        );
        assert.isFalse(A.some(st.functions, Str.includes("tests::")));
        yield* tmp({
          prefix: "ps-cli-",
          files: {
            ...crate("c", "fixture_ok", `${LIB}${TESTS}`),
            "req.json": JSON.stringify({ crateManifest: { crateRoot: "c" } }),
            "bad.json": "{",
          },
          fn: (root) =>
            E.gen(function* () {
              const base = [
                "verify",
                ".",
                "--cwd",
                root,
                "--request",
                "req.json",
              ];
              const adv = yield* ok([
                ...base,
                "--json",
                "--trim-workspace",
                "--exclude-cfg-test",
              ]);
              const s = yield* S.decodeEffect(
                S.fromJsonString(CrateVerifySummary)
              )(adv.output);
              eq(
                [adv.exitCode, s.command, s.ok, s.blocking, s.outcome._tag],
                [0, "verify", false, false, "Rejected"]
              );
              const gate = yield* ok([...base, "--gate", "--markdown"]);
              assert.strictEqual(gate.exitCode, 2);
              has("Stage: `validate`", gate.output);
              has("rejected at validate", (yield* ok(base)).output);
              has(
                "not JSON",
                yield* err([
                  "verify",
                  ".",
                  "--cwd",
                  root,
                  "--request",
                  "bad.json",
                ])
              );
            }),
        });
      })
  );
});
