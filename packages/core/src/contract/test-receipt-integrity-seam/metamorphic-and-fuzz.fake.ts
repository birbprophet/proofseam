import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  BASE_FILE_A,
  BASE_FILE_B,
  BASE_INPUT,
  violationCodes,
} from "./fixtures.fake.ts";

it.effect(
  "fails closed on strict JSON tampering, prototype keys, bounds, and source mismatches",
  () =>
    Effect.gen(function* () {
      const validRaw = JSON.stringify(BASE_INPUT);
      const badJsonCases = [
        "{",
        `{"receiptId":"dup",${Str.slice(1)(validRaw)}`,
        `{"extra":1,${Str.slice(1)(validRaw)}`,
        `{"__proto__":{},${Str.slice(1)(validRaw)}`,
        `{"constructor":{},${Str.slice(1)(validRaw)}`,
        `{"prototype":{},${Str.slice(1)(validRaw)}`,
        JSON.stringify({
          ...BASE_INPUT,
          files: [{ ...BASE_FILE_A, passedTests: -1 }],
        }),
        JSON.stringify({
          ...BASE_INPUT,
          files: [{ ...BASE_FILE_A, passedTests: 1.5 }],
        }),
        Str.replace('"passedTests":3', '"passedTests":-0')(validRaw),
      ];
      const verdict = yield* exhaustive({
        axes: { raw: badJsonCases },
        prop: ({ raw }) =>
          Effect.sync(() => {
            const dec = C.decodeTestReceiptIntegrityInputJson(raw);
            assert.isTrue(Result.isFailure(dec), raw);
            const res = C.evaluateTestReceiptIntegritySeamJson(raw);
            assert.isFalse(res.accepted, raw);
            assert.sameMembers(violationCodes(res), ["invalid-input"], raw);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const mismatch = C.evaluateTestReceiptIntegritySeamWithSources({
        input: {
          ...BASE_INPUT,
          files: [BASE_FILE_A],
          requiredFiles: ["src/a.test.ts"],
          hygiene: [
            {
              filePath: "src/a.test.ts",
              inlineSource: "const clean = 1;\n",
            },
          ],
        },
        sources: [{ path: "src/a.test.ts", content: "globalThis.leak = 1;\n" }],
      });
      assert.isFalse(mismatch.accepted);
      assert.sameMembers(violationCodes(mismatch), ["source-content-mismatch"]);

      const unresolved = C.evaluateTestReceiptIntegritySeamWithSources({
        input: {
          ...BASE_INPUT,
          files: [BASE_FILE_A],
          requiredFiles: ["src/a.test.ts"],
          hygiene: [{ filePath: "src/a.test.ts" }],
        },
        sources: [{ path: "src/a.test.ts", content: null }],
      });
      assert.isFalse(unresolved.accepted);
      assert.sameMembers(violationCodes(unresolved), ["unresolved-source"]);

      const protoCases = [
        `{"__proto__":{},${Str.slice(1)(validRaw)}`,
        `{"constructor":{},${Str.slice(1)(validRaw)}`,
        `{"prototype":{},${Str.slice(1)(validRaw)}`,
      ];
      for (const raw of protoCases) {
        const res = C.evaluateTestReceiptIntegritySeamJson(raw);
        assert.isFalse(res.accepted, raw);
        assert.sameMembers(violationCodes(res), ["invalid-input"], raw);
        assert.include(res.violations[0]?.message ?? "", "forbidden key", raw);
      }

      const tooManyFiles = Array.from(
        { length: C.MAX_TEST_RECEIPT_FILES + 1 },
        (_, i) => ({
          ...BASE_FILE_A,
          filePath: `src/f${String(i)}.test.ts`,
        })
      );
      const tooManyRes = C.evaluateTestReceiptIntegritySeam({
        ...BASE_INPUT,
        files: tooManyFiles,
      });
      assert.isFalse(tooManyRes.accepted);
      assert.sameMembers(violationCodes(tooManyRes), ["invalid-input"]);
      assert.include(
        tooManyRes.violations[0]?.message ?? "",
        "files exceeds limit"
      );

      const tooLargeSource = Str.repeat(C.MAX_TEST_RECEIPT_SOURCE_CHARS + 1)(
        "a"
      );
      const tooLargeSourceRes = C.evaluateTestReceiptIntegritySeamWithSources({
        input: BASE_INPUT,
        sources: [{ path: "src/a.test.ts", content: tooLargeSource }],
      });
      assert.isFalse(tooLargeSourceRes.accepted);
      assert.sameMembers(violationCodes(tooLargeSourceRes), ["invalid-input"]);
      assert.include(
        tooLargeSourceRes.violations[0]?.message ?? "",
        "exceeds limit"
      );

      const tooLargeInline = C.evaluateTestReceiptIntegritySeam({
        ...BASE_INPUT,
        hygiene: [{ filePath: "src/a.test.ts", inlineSource: tooLargeSource }],
      });
      assert.isFalse(tooLargeInline.accepted);
      assert.sameMembers(violationCodes(tooLargeInline), ["invalid-input"]);

      interface NullProtoObj {
        constructor?: object;
      }
      const protoObj: NullProtoObj = {};
      Object.setPrototypeOf(protoObj, null);
      protoObj.constructor = {};
      assert.isTrue(
        Result.isFailure(C.decodeTestReceiptIntegrityInput(protoObj))
      );

      const blankRefusal = C.refuseTestReceiptIntegrity("");
      assert.isFalse(blankRefusal.accepted);
      assert.strictEqual(
        blankRefusal.violations[0]?.message,
        "Test receipt integrity input was refused"
      );

      assert.deepStrictEqual(
        C.testReceiptIntegritySourcePaths({
          ...BASE_INPUT,
          scanReceiptFiles: true,
          files: [BASE_FILE_A, BASE_FILE_B],
          hygiene: [{ filePath: "src/a.test.ts", sourcePath: "src/alt.ts" }],
        }),
        ["src/a.test.ts", "src/alt.ts", "src/b.test.ts"]
      );

      const dupSourcesRes = C.evaluateTestReceiptIntegritySeamWithSources({
        input: {
          ...BASE_INPUT,
          files: [BASE_FILE_A],
          requiredFiles: ["src/a.test.ts"],
          hygiene: [{ filePath: "src/a.test.ts" }],
        },
        sources: [
          { path: "src/a.test.ts", content: "const a = 1;\n" },
          { path: "src/a.test.ts", content: "globalThis.leak = 1;\n" },
        ],
      });
      assert.isFalse(dupSourcesRes.accepted);
      assert.sameMembers(violationCodes(dupSourcesRes), ["invalid-input"]);
      assert.include(
        dupSourcesRes.violations[0]?.message ?? "",
        "duplicate source path"
      );

      const multiDupA = C.evaluateTestReceiptIntegritySeamWithSources({
        input: {
          ...BASE_INPUT,
          files: [BASE_FILE_A],
          requiredFiles: ["src/a.test.ts"],
          hygiene: [{ filePath: "src/a.test.ts" }],
        },
        sources: [
          { path: "a", content: "const a = 1;\n" },
          { path: "a", content: "const a = 2;\n" },
          { path: "b", content: "const b = 1;\n" },
          { path: "b", content: "const b = 2;\n" },
        ],
      });
      const multiDupB = C.evaluateTestReceiptIntegritySeamWithSources({
        input: {
          ...BASE_INPUT,
          files: [BASE_FILE_A],
          requiredFiles: ["src/a.test.ts"],
          hygiene: [{ filePath: "src/a.test.ts" }],
        },
        sources: [
          { path: "b", content: "const b = 1;\n" },
          { path: "b", content: "const b = 2;\n" },
          { path: "a", content: "const a = 1;\n" },
          { path: "a", content: "const a = 2;\n" },
        ],
      });
      assert.isFalse(multiDupA.accepted);
      assert.strictEqual(multiDupA.verdictDigest, multiDupB.verdictDigest);
      assert.include(
        multiDupA.violations[0]?.message ?? "",
        "duplicate source paths: a, b"
      );

      const { hygiene: _unusedHygiene, ...baseWithoutHygiene } = BASE_INPUT;
      const scanNoSources = C.evaluateTestReceiptIntegritySeam({
        ...baseWithoutHygiene,
        scanReceiptFiles: true,
        files: [BASE_FILE_A],
        requiredFiles: ["src/a.test.ts"],
      });
      assert.isFalse(scanNoSources.accepted);
      assert.sameMembers(violationCodes(scanNoSources), ["unresolved-source"]);

      const scanAltSourceNoDisk = C.evaluateTestReceiptIntegritySeam({
        ...BASE_INPUT,
        scanReceiptFiles: true,
        files: [BASE_FILE_A],
        requiredFiles: ["src/a.test.ts"],
        hygiene: [
          {
            filePath: "src/a.test.ts",
            sourcePath: "src/b.ts",
            inlineSource: "const clean = 1;\n",
          },
        ],
      });
      assert.isFalse(scanAltSourceNoDisk.accepted);
      assert.sameMembers(violationCodes(scanAltSourceNoDisk), [
        "unresolved-source",
      ]);

      const scanAltSourceWithLeakingActual =
        C.evaluateTestReceiptIntegritySeamWithSources({
          input: {
            ...BASE_INPUT,
            scanReceiptFiles: true,
            files: [BASE_FILE_A],
            requiredFiles: ["src/a.test.ts"],
            hygiene: [
              {
                filePath: "src/a.test.ts",
                sourcePath: "src/b.ts",
              },
            ],
          },
          sources: [
            { path: "src/b.ts", content: "const clean = 1;\n" },
            { path: "src/a.test.ts", content: "globalThis.leak = 1;\n" },
          ],
        });
      assert.isFalse(scanAltSourceWithLeakingActual.accepted);
      assert.sameMembers(violationCodes(scanAltSourceWithLeakingActual), [
        "missing-module-reset-in-teardown",
        "missing-global-restore-in-teardown",
      ]);

      const incoherentStatuses: ReadonlyArray<C.TestReceiptFileEntry> = [
        {
          ...BASE_FILE_A,
          filePath: "src/s1.test.ts",
          status: "skipped",
          totalTests: 2,
          passedTests: 1,
          skippedTests: 1,
          executedAssertions: 2,
          assertionCount: 2,
        },
        {
          ...BASE_FILE_A,
          filePath: "src/s2.test.ts",
          status: "skipped",
          totalTests: 0,
          passedTests: 0,
          skippedTests: 0,
          executedAssertions: 0,
          assertionCount: 0,
        },
        {
          ...BASE_FILE_A,
          filePath: "src/t1.test.ts",
          status: "todo",
          totalTests: 1,
          passedTests: 1,
          todoTests: 0,
          executedAssertions: 1,
          assertionCount: 1,
        },
        {
          ...BASE_FILE_A,
          filePath: "src/p1.test.ts",
          status: "pending",
          totalTests: 1,
          passedTests: 1,
          pendingTests: 0,
          executedAssertions: 1,
          assertionCount: 1,
        },
        {
          ...BASE_FILE_A,
          filePath: "src/f1.test.ts",
          status: "failed",
          totalTests: 1,
          passedTests: 1,
          failedTests: 0,
          executedAssertions: 1,
          assertionCount: 1,
        },
      ];
      for (const entry of incoherentStatuses) {
        const res = C.evaluateTestReceiptIntegritySeam({
          schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
          receiptId: `incoherent-${entry.filePath}`,
          files: [entry],
          requiredFiles: [],
        });
        assert.isFalse(res.accepted, entry.filePath);
        assert.include(
          violationCodes(res),
          "inconsistent-test-counts",
          entry.filePath
        );
        assert.strictEqual(res.totals.passedTests, 0, entry.filePath);
        assert.strictEqual(res.totals.executedAssertions, 0, entry.filePath);
        assert.include(violationCodes(res), "vacuous-receipt", entry.filePath);
      }

      const mixedTotals = C.evaluateTestReceiptIntegritySeam({
        schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
        receiptId: "mixed-totals",
        parserPolicy: {
          minExecutedPassedTests: 2,
          minExecutedAssertions: 3,
          requireExecutedCountsOnPassed: true,
        },
        requiredFiles: [],
        files: [
          {
            filePath: "src/good.test.ts",
            status: "passed",
            totalTests: 2,
            passedTests: 2,
            failedTests: 0,
            skippedTests: 0,
            todoTests: 0,
            pendingTests: 0,
            executedAssertions: 3,
          },
          {
            filePath: "src/bad-sum.test.ts",
            status: "passed",
            totalTests: 99,
            passedTests: 5,
            failedTests: 0,
            skippedTests: 0,
            todoTests: 0,
            pendingTests: 0,
            executedAssertions: 10,
          },
          {
            filePath: "src/short.test.ts",
            status: "passed",
            totalTests: 1,
            passedTests: 1,
            failedTests: 0,
            skippedTests: 0,
            todoTests: 0,
            pendingTests: 0,
            executedAssertions: 5,
          },
        ],
      });
      assert.isFalse(mixedTotals.accepted);
      assert.strictEqual(mixedTotals.totals.passedTests, 2);
      assert.strictEqual(mixedTotals.totals.executedAssertions, 3);

      const dupFile1: C.TestReceiptFileEntry = {
        ...BASE_FILE_A,
        passedTests: 3,
        totalTests: 3,
        executedAssertions: 5,
        assertionCount: 5,
      };
      const dupFile2: C.TestReceiptFileEntry = {
        ...BASE_FILE_A,
        passedTests: 1,
        totalTests: 1,
        executedAssertions: 1,
        assertionCount: 1,
      };
      const dupFilesA = C.evaluateTestReceiptIntegritySeam({
        schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
        receiptId: "dup-files",
        files: [dupFile1, dupFile2],
        requiredFiles: ["src/a.test.ts"],
      });
      const dupFilesB = C.evaluateTestReceiptIntegritySeam({
        schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
        receiptId: "dup-files",
        files: [dupFile2, dupFile1],
        requiredFiles: ["src/a.test.ts"],
      });
      assert.isFalse(dupFilesA.accepted);
      assert.strictEqual(dupFilesA.verdictDigest, dupFilesB.verdictDigest);
      assert.deepStrictEqual(dupFilesA.totals, dupFilesB.totals);

      const dupHyg1: C.TestFileHygieneRecord = {
        filePath: "src/a.test.ts",
        inlineSource: "const clean = 1;\n",
      };
      const dupHyg2: C.TestFileHygieneRecord = {
        filePath: "src/a.test.ts",
        inlineSource: "globalThis.leak = 1;\n",
      };
      const dupHygA = C.evaluateTestReceiptIntegritySeam({
        schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
        receiptId: "dup-hyg",
        files: [BASE_FILE_A],
        requiredFiles: ["src/a.test.ts"],
        hygiene: [dupHyg1, dupHyg2],
      });
      const dupHygB = C.evaluateTestReceiptIntegritySeam({
        schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
        receiptId: "dup-hyg",
        files: [BASE_FILE_A],
        requiredFiles: ["src/a.test.ts"],
        hygiene: [dupHyg2, dupHyg1],
      });
      assert.isFalse(dupHygA.accepted);
      assert.strictEqual(dupHygA.verdictDigest, dupHygB.verdictDigest);
      assert.deepStrictEqual(dupHygA.totals, dupHygB.totals);
    })
);
