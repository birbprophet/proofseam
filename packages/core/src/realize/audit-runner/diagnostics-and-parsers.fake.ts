import { Buffer } from "node:buffer";

import { assert } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import {
  buildDiagnosticEnvelope,
  extractFailingTests,
  truncateDiagnosticTail,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

export const testTruncateDiagnosticTail = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x562_0001,
      runs: 60,
      gen: (t) => ({
        noiseLen: t.int(200, 1200),
        headBytes: t.int(0, 80),
        tailBytes: t.int(60, 200),
        withUtf8: t.int(0, 1) === 1,
      }),
      prop: ({ noiseLen, headBytes, tailBytes, withUtf8 }) =>
        Effect.sync(() => {
          const fill = withUtf8 ? "αβγ🚀" : "x";
          const sentinel = "FINAL_BOOM_ERR";
          const input = `${Str.repeat(noiseLen)("startup:")}${fill}\n${sentinel}`;
          const res = truncateDiagnosticTail(input, { headBytes, tailBytes });
          assert.isAtMost(
            Buffer.byteLength(res.text, "utf8"),
            headBytes + tailBytes
          );
          assert.isTrue(Str.includes(sentinel)(res.text));
          assert.isFalse(Str.includes("\uFFFD")(res.text));
          assert.strictEqual(res.headBytes + res.tailBytes, res.keptBytes);
          assert.strictEqual(
            res.keptBytes + res.truncatedBytes,
            res.totalBytes
          );
          if (res.truncated) {
            assert.isTrue(
              Str.includes(
                `[... truncated ${String(res.truncatedBytes)} bytes ...]`
              )(res.text)
            );
            if (headBytes === 0) assert.strictEqual(res.headBytes, 0);
          } else {
            assert.strictEqual(res.text, input);
            assert.strictEqual(res.truncatedBytes, 0);
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed");

    const zeroBoth = truncateDiagnosticTail("abcdef", {
      headBytes: 0,
      tailBytes: 0,
    });
    assert.isTrue(zeroBoth.truncated);
    assert.strictEqual(zeroBoth.truncatedBytes, 6);
    assert.strictEqual(zeroBoth.text, "");
    assert.strictEqual(Buffer.byteLength(zeroBoth.text, "utf8"), 0);

    const negBudget = truncateDiagnosticTail("abcdef", {
      headBytes: -5,
      tailBytes: -3,
    });
    assert.isTrue(negBudget.truncated);
    assert.strictEqual(negBudget.text, "");

    for (const ch of ["é", "中", "😀"] as const) {
      const oneByte = truncateDiagnosticTail(ch, {
        headBytes: 0,
        tailBytes: 1,
      });
      assert.isAtMost(Buffer.byteLength(oneByte.text, "utf8"), 1, ch);
      assert.strictEqual(oneByte.tailBytes, 0, ch);
      assert.strictEqual(oneByte.text, "", ch);
    }

    const markerInBudget = truncateDiagnosticTail(Str.repeat(200)("z"), {
      headBytes: 10,
      tailBytes: 50,
    });
    assert.isTrue(markerInBudget.truncated);
    assert.isAtMost(Buffer.byteLength(markerInBudget.text, "utf8"), 60);
    assert.isTrue(Str.includes("truncated")(markerInBudget.text));

    const short = truncateDiagnosticTail("tiny", {
      headBytes: 10,
      tailBytes: 10,
    });
    assert.isFalse(short.truncated);
    assert.strictEqual(short.text, "tiny");
  });

export const testExtractFailingTests = () =>
  Effect.sync(() => {
    const sample = [
      "\u001b[31mFAIL\u001b[0m packages/core/src/a.test.ts",
      " × suite > rejects zero",
      " ● jest suite › handles empty",
      "test math::overflow ... FAILED",
      "failures:",
      "    math::secondary_case",
      "test result: FAILED. 3 passed; 2 failed;",
      "error[E0308]: mismatched types",
      "thread 'worker' panicked at src/lib.rs:42:9",
      "Main.lean:12:4: error: type mismatch",
      "not ok 7 - conservation invariant",
      "AssertionError: expected 1 to equal 2",
      "Tests  2 failed | 5 passed",
    ];
    const s1 = extractFailingTests(A.join(sample, "\n"), 32);
    assert.strictEqual(s1.failedCount, 2);
    assert.isFalse(s1.truncated);
    const frameworks = new Set(A.map(s1.items, (i) => i.framework));
    for (const fw of ["vitest", "jest", "cargo", "lean", "tap"] as const)
      assert.isTrue(frameworks.has(fw), fw);
    assert.isTrue(A.some(s1.items, (i) => i.name === "math::secondary_case"));
    assert.isTrue(A.some(s1.items, (i) => i.name === "error[E0308]"));

    const genericOnly = extractFailingTests(
      "AssertionError: expected 1 to equal 2",
      32
    );
    assert.strictEqual(genericOnly.items[0]?.framework, "generic");

    const leanPrefix = extractFailingTests("error: Main.lean:1:2: oops", 32);
    assert.strictEqual(leanPrefix.items.length, 1);
    assert.strictEqual(leanPrefix.items[0]?.framework, "lean");
    assert.strictEqual(leanPrefix.items[0]?.name, "Main.lean:1:2");

    const jestDedup = extractFailingTests(
      "FAIL a.test.ts\n● foo\nAssertionError: bad",
      32
    );
    assert.strictEqual(jestDedup.failedCount, 1);
    assert.strictEqual(jestDedup.totalDetected, 1);
    assert.strictEqual(jestDedup.items[0]?.framework, "jest");
    assert.strictEqual(jestDedup.items[0]?.name, "foo");

    const surrogateInput = `${Str.repeat(236)("a")}😀tail`;
    const surrogateParsed = extractFailingTests(`error: ${surrogateInput}`, 32);
    const hl = surrogateParsed.items[0]?.headline ?? "";
    assert.isFalse(/[\uD800-\uDBFF](?![\uDC00-\uDFFF])/u.test(hl), hl);

    const separateTail = buildDiagnosticEnvelope({
      stdout: Str.repeat(5000)("o"),
      stderr: `${Str.repeat(580)("e")}\nAssertionError: END`,
    });
    assert.isTrue(
      Str.includes("AssertionError: END")(separateTail.diagnostic.text)
    );
    assert.isTrue(Str.includes("AssertionError: END")(separateTail.errorTail));

    const capped = extractFailingTests(A.join(sample, "\n"), 3);
    assert.isTrue(capped.truncated);
    assert.strictEqual(capped.items.length, 3);
    assert.strictEqual(capped.totalDetected, s1.totalDetected);

    const env = buildDiagnosticEnvelope({
      stdout: `${Str.repeat(200)("boot log line\n")}Tests  1 failed | 2 passed\nFAIL a.test.ts`,
      stderr: "",
      headBytes: 20,
      tailBytes: 120,
    });
    assert.isTrue(env.diagnostic.truncated);
    assert.isTrue(Str.includes("FAIL a.test.ts")(env.errorTail));
    assert.strictEqual(env.failingTests.failedCount, 1);

    const rev = extractFailingTests(
      A.join(["not ok 1 - alpha", "not ok 2 - beta"].reverse(), "\n"),
      32
    );
    const fwd = extractFailingTests(
      A.join(["not ok 1 - alpha", "not ok 2 - beta"], "\n"),
      32
    );
    assert.deepStrictEqual(rev, fwd);
  });

export const testBuildDiagnosticEnvelope = () =>
  Effect.gen(function* () {
    const tiny = buildDiagnosticEnvelope({
      stdout: "x",
      stderr: "y",
      headBytes: 0,
      tailBytes: 1,
    });
    assert.isAtMost(Buffer.byteLength(tiny.diagnostic.text, "utf8"), 1);

    const zero = buildDiagnosticEnvelope({
      stdout: "x",
      stderr: "y",
      headBytes: 0,
      tailBytes: 0,
    });
    assert.strictEqual(zero.diagnostic.text, "");
    assert.strictEqual(Buffer.byteLength(zero.diagnostic.text, "utf8"), 0);
    assert.strictEqual(zero.errorTail, "");

    const budgets = [0, 1, 5, 16, 20, 64, 512] as const;
    const samples = [
      { stdout: "", stderr: "y" },
      { stdout: "x", stderr: "" },
      { stdout: "x", stderr: "y" },
      {
        stdout: Str.repeat(40)("stdout-line-"),
        stderr: Str.repeat(40)("stderr-ERR-"),
      },
      {
        stdout: Str.repeat(20)("🚀αβγ"),
        stderr: Str.repeat(20)("🔥日本語"),
      },
    ] as const;
    const checked = yield* exhaustive({
      axes: {
        head: [0, 4, 16, -3] as const,
        tail: budgets,
        sample: samples,
      },
      prop: ({ head, tail, sample }) =>
        Effect.sync(() => {
          const cap = Math.max(0, head) + Math.max(0, tail);
          const env = buildDiagnosticEnvelope({
            stdout: sample.stdout,
            stderr: sample.stderr,
            headBytes: head,
            tailBytes: tail,
          });
          const actualBytes = Buffer.byteLength(env.diagnostic.text, "utf8");
          assert.isAtMost(
            actualBytes,
            cap,
            `head=${String(head)} tail=${String(tail)} cap=${String(cap)} actual=${String(actualBytes)} text=${JSON.stringify(env.diagnostic.text)}`
          );
          assert.isAtMost(
            Buffer.byteLength(env.errorTail, "utf8"),
            Math.max(0, tail)
          );
        }),
    });
    assert.strictEqual(checked._tag, "Passed");
  });
