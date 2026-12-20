import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { assert, it } from "@effect/vitest";
import { sha256Digest } from "@proofseam/contract";
import * as W from "@proofseam/witness";
import { runCli } from "@proofseam/witness/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { witnessErrMsg } from "./helpers.ts";

const source = "theorem t : 1 = 1 := rfl\n";
it.live("keeps each source hash independent of its comparison partner", () =>
  E.gen(function* () {
    const dir = yield* E.acquireRelease(
      E.sync(() => fs.mkdtempSync(join(tmpdir(), "witness-tree-"))),
      (d) => E.sync(() => fs.rmSync(d, { recursive: true, force: true }))
    );
    const a = join(dir, "a");
    const b = join(dir, "b");
    for (const d of [a, b]) {
      fs.mkdirSync(d);
      fs.writeFileSync(join(d, "A.lean"), source);
    }
    const files = (basePath: string, headPath: string) =>
      W.diffLeanSpecs({ basePath, headPath });
    const same = yield* files(a, b);
    assert.strictEqual(same.sourceHashVersion, "proofseam:lean-source/1");
    fs.writeFileSync(join(b, "B.lean"), "");
    const extra = yield* files(a, b);
    const reverse = yield* files(b, a);
    assert.strictEqual(extra.sourceHashVersion, "proofseam:lean-source/1");
    assert.strictEqual(extra.baseHash, same.baseHash);
    assert.notStrictEqual(extra.baseHash, extra.headHash);
    assert.strictEqual(extra.baseHash, reverse.headHash);
    assert.strictEqual(extra.headHash, reverse.baseHash);
    fs.writeFileSync(join(b, "B.lean"), "theorem extra : True := trivial\n");
    const nonEmpty = yield* files(a, b);
    assert.strictEqual(nonEmpty.sourceHashVersion, "proofseam:lean-source/1");
    assert.strictEqual(nonEmpty.baseHash, same.baseHash);
    assert.notStrictEqual(nonEmpty.headHash, same.headHash);
    assert.notStrictEqual(nonEmpty.headHash, extra.headHash);
    const cliJson = yield* runCli([a, b, "--json"]);
    assert.strictEqual(cliJson.exitCode, 0);
    const decodedCli = yield* S.decodeEffect(S.fromJsonString(W.WitnessReport))(
      cliJson.output
    );
    assert.strictEqual(decodedCli.sourceHashVersion, "proofseam:lean-source/1");
    assert.strictEqual(decodedCli.baseHash, nonEmpty.baseHash);
    assert.strictEqual(decodedCli.headHash, nonEmpty.headHash);
    const single = yield* W.diffLeanSpecs({
      baseSource: source,
      headSource: source,
    });
    assert.strictEqual(single.baseHash, sha256Digest(source));
    assert.isUndefined(single.sourceHashVersion);
    const legacy = {
      verdict: single.verdict,
      blocking: single.blocking,
      mode: single.mode,
      toolchain: single.toolchain,
      baseHash: single.baseHash,
      headHash: single.headHash,
      durationMs: single.durationMs,
      findings: single.findings,
      unmentionedSymbols: single.unmentionedSymbols,
    };
    const decLegacy = yield* S.decodeEffect(W.WitnessReport)(legacy);
    assert.isUndefined(decLegacy.sourceHashVersion);
    const decV1 = yield* S.decodeEffect(W.WitnessReport)({
      ...legacy,
      sourceHashVersion: "proofseam:lean-source/1",
    });
    assert.strictEqual(decV1.sourceHashVersion, "proofseam:lean-source/1");
    const badVer = yield* E.exit(
      S.decodeUnknownEffect(W.WitnessReport)({
        ...legacy,
        sourceHashVersion: "proofseam:lean-source/2",
      })
    );
    assert.strictEqual(badVer._tag, "Failure");
  }).pipe(E.scoped)
);
it.live("filters existing entries without changing their direction", () =>
  E.gen(function* () {
    const dir = yield* E.acquireRelease(
      E.sync(() => fs.mkdtempSync(join(tmpdir(), "witness-immut-"))),
      (d) => E.sync(() => fs.rmSync(d, { recursive: true, force: true }))
    );
    const baseSrc = `${source}theorem gone : 2 = 2 := rfl\n`;
    const headSrc = `${source}theorem extra : True := trivial\n`;
    const basePath = join(dir, "base.lean");
    const headPath = join(dir, "head.lean");
    fs.writeFileSync(basePath, baseSrc);
    fs.writeFileSync(headPath, headSrc);
    const req = { baseSource: baseSrc, headSource: headSrc };
    const [unfiltered, added, removed, missing] = yield* E.all(
      [
        W.verifyStatementImmutability(req),
        W.verifyStatementImmutability({ ...req, theorems: ["extra"] }),
        W.verifyStatementImmutability({ ...req, theorems: ["gone"] }),
        E.exit(
          W.verifyStatementImmutability({ ...req, theorems: ["missing"] })
        ),
      ],
      { concurrency: 2 }
    );
    const entryOf = (r: W.StatementImmutabilityReport, name: string) =>
      A.filter(r.entries, (e) => e.name === name)[0];
    assert.isFalse(unfiltered.immutable);
    assert.strictEqual(entryOf(unfiltered, "t")?.status, "unchanged");
    assert.strictEqual(entryOf(unfiltered, "extra")?.status, "added");
    assert.strictEqual(entryOf(unfiltered, "gone")?.status, "removed");
    assert.isTrue(added.immutable);
    assert.strictEqual(added.checkedCount, 1);
    assert.deepStrictEqual(added.entries[0], entryOf(unfiltered, "extra"));
    assert.strictEqual(added.entries[0]?.status, "added");
    assert.strictEqual(added.violations.length, 0);
    assert.isFalse(removed.immutable);
    assert.strictEqual(removed.checkedCount, 1);
    assert.deepStrictEqual(removed.entries[0], entryOf(unfiltered, "gone"));
    assert.strictEqual(removed.violations[0]?.status, "removed");
    assert.strictEqual(missing._tag, "Failure");
    assert.include(
      witnessErrMsg(missing),
      "Theorem absent from both base and head: missing"
    );
    const [cliAll, cliAdded, cliRemoved, cliMissing, cliEmpty] = yield* E.all(
      [
        runCli([basePath, headPath, "--immutability", "--gate", "--json"]),
        runCli([
          basePath,
          headPath,
          "--immutability",
          "--theorem",
          "extra",
          "--gate",
          "--json",
        ]),
        runCli([
          basePath,
          headPath,
          "--immutability",
          "--theorem",
          "gone",
          "--gate",
          "--json",
        ]),
        E.exit(
          runCli([
            basePath,
            headPath,
            "--immutability",
            "--theorem",
            "missing",
            "--gate",
            "--json",
          ])
        ),
        E.exit(
          runCli([
            basePath,
            headPath,
            "--immutability",
            "--theorem",
            ",",
            "--gate",
          ])
        ),
      ],
      { concurrency: 2 }
    );
    assert.strictEqual(cliAll.exitCode, 2);
    assert.deepStrictEqual(cliAll.immutReport?.entries, unfiltered.entries);
    assert.strictEqual(cliAdded.exitCode, 0);
    assert.isTrue(cliAdded.immutReport?.immutable);
    assert.deepStrictEqual(cliAdded.immutReport.entries, added.entries);
    assert.strictEqual(cliRemoved.exitCode, 2);
    assert.isFalse(cliRemoved.immutReport?.immutable);
    assert.deepStrictEqual(cliRemoved.immutReport.entries, removed.entries);
    assert.strictEqual(cliMissing._tag, "Failure");
    assert.include(
      witnessErrMsg(cliMissing),
      "Theorem absent from both base and head: missing"
    );
    assert.strictEqual(cliEmpty._tag, "Failure");
    assert.isTrue(Str.includes("Invalid --theorem")(witnessErrMsg(cliEmpty)));
  }).pipe(E.scoped)
);
it.live("shows gate usage without requiring source files", () =>
  E.gen(function* () {
    for (const args of [["--help"], ["analyze", "-h"], ["explain", "--help"]]) {
      const help = yield* runCli(args);
      assert.strictEqual(help.exitCode, 0);
      assert.include(help.output, "--gate");
    }
  })
);
