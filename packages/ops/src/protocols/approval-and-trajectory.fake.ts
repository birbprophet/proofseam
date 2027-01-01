import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { readAtBase } from "../merge-base.ts";
import { invalidExpectations } from "../specs-anchor-spock.ts";
import type { Relock } from "../workflow-lock.ts";
import { LOCK_PATH, LOCK_SOURCES } from "../workflow-observer.ts";
import { readUtf8, repo, trace, value } from "./fixtures.fake.ts";

export const runApprovalReplay = () =>
  Effect.gen(function* () {
    const root = fs.mkdtempSync(join(tmpdir(), "approval-"));
    const git = (...args: ReadonlyArray<string>) =>
      Str.trim(
        execFileSync(
          "git",
          [
            "-c",
            "user.name=trace",
            "-c",
            "user.email=trace@example.org",
            ...args,
          ],
          { cwd: root, encoding: "utf8" }
        )
      );
    const source = value(
      C.decodeContractLockManifestJson(readUtf8(join(repo, LOCK_PATH)))
    );
    const locks = Arr.map([0, 1, 2, 3, 4, 5], (id) => {
      const governanceFiles = Arr.take(source.governanceFiles ?? [], 5 - id);
      const manifest = { ...source, governanceFiles };
      return {
        ...manifest,
        manifestDigest: C.computeContractLockDigest(manifest),
      };
    });
    const lock = (id: number) => locks[id] ?? assert.fail();
    const write = (path: string, text: string) => {
      fs.mkdirSync(dirname(join(root, path)), { recursive: true });
      fs.writeFileSync(join(root, path), text);
    };
    try {
      git("init", "-q");
      const bases = Arr.map([0, 1, 2, 3], (id) => {
        if (id > 0) write(LOCK_PATH, id === 1 ? "{" : JSON.stringify(lock(id)));
        git("add", "-A");
        git("commit", "-qm", String(id), "--allow-empty");
        return git("rev-parse", "HEAD");
      });
      write(LOCK_PATH, JSON.stringify(lock(2)));
      git("commit", "-qam", "head");
      const main = "refs/remotes/origin/main";
      const read = (before?: string) =>
        readAtBase({ root, before, file: LOCK_PATH });
      assert.isTrue(Result.isFailure(read()));
      git("update-ref", main, "HEAD");
      assert.strictEqual(value(read()), JSON.stringify(lock(3)));
      assert.strictEqual(value(read("HEAD")), JSON.stringify(lock(3)));
      assert.strictEqual(value(read(bases[2])), JSON.stringify(lock(2)));
      assert.strictEqual(value(read(bases[1])), "{");
      assert.isTrue(Result.isFailure(read("absent-ref")));
      const fork = (id: number) =>
        git(
          "commit-tree",
          "HEAD^^{tree}",
          "-p",
          bases[id] ?? assert.fail(),
          "-m",
          "main"
        );
      git("update-ref", main, fork(0));
      const missing = read();
      assert.isTrue(Result.isFailure(missing));
      if (Result.isFailure(missing))
        assert.include(missing.failure, "Update the branch from main");
      git("update-ref", main, fork(2));
      assert.strictEqual(value(read()), JSON.stringify(lock(2)));
      const comparisons = Arr.map(bases, (commit, id) => {
        git("update-ref", main, commit);
        const base = value(read());
        assert.strictEqual(
          base,
          [undefined, "{", JSON.stringify(lock(2)), JSON.stringify(lock(3))][id]
        );
        return { base };
      });
      write(LOCK_PATH, "");
      git("commit", "-qam", "empty lock");
      git("update-ref", main, "HEAD");
      write(LOCK_PATH, JSON.stringify(lock(4)));
      git("commit", "-qam", "clean head");
      const emptyBase = value(read());
      assert.strictEqual(emptyBase, "");
      const { enforceLock } = yield* Effect.promise(
        () => import("../workflow-lock.ts")
      );
      const fixtures = new Map<string, string>();
      const diskRoot = (head: C.ContractLockManifest, clean: boolean) => {
        const key = head.manifestDigest + String(clean);
        const existing = fixtures.get(key);
        if (existing !== undefined) return existing;
        const id = String(fixtures.size);
        const dir = join(root, id);
        const put = (path: string, text: string) => write(join(id, path), text);
        put(LOCK_PATH, JSON.stringify(head));
        for (const path of [
          ...Rec.values(LOCK_SOURCES),
          ...Arr.map(source.governanceFiles ?? [], (g) => g.path),
        ])
          put(
            path,
            !clean && path === LOCK_SOURCES.workflow
              ? "{}"
              : readUtf8(join(repo, path))
          );
        fixtures.set(key, dir);
        return dir;
      };
      const emptyVerdict = yield* Effect.result(
        enforceLock({ root: diskRoot(lock(4), true), base: emptyBase })
      );
      if (Result.isSuccess(emptyVerdict))
        assert.fail("accepted empty base lock");
      else assert.include(emptyVerdict.failure.message, "[invalid-manifest]");
      const verify = Effect.fnUntraced(function* (input: {
        base: string | undefined;
        head: C.ContractLockManifest;
        approved?: Relock;
        clean: boolean;
        exact: boolean;
        ordinary: boolean;
      }) {
        const { base, head, approved, clean, exact, ordinary } = input;
        const result = yield* Effect.result(
          enforceLock({
            root: diskRoot(head, clean),
            base,
            ...(approved === undefined ? {} : { approved }),
          })
        );
        const label = JSON.stringify({
          base: Str.slice(-76)(base ?? ""),
          head: head.manifestDigest,
          approved,
          clean,
          exact,
          ordinary,
        });
        assert.strictEqual(
          Result.isSuccess(result),
          clean && (ordinary || exact),
          label
        );
        if (Result.isSuccess(result))
          assert.strictEqual(result.success.relocked, exact, label);
      });
      const digest = (id: number) =>
        id === 0 ? "absent" : lock(id).manifestDigest;
      for (const { state: s } of trace("contract-lock-approval")) {
        const b = Number(s["base"]);
        const h = Number(s["head"]);
        const { base } = comparisons[b] ?? assert.fail();
        yield* verify({
          base,
          head: lock(h),
          clean: s["disk"] === true,
          approved: {
            base: digest(Number(s["approved_base"])),
            head: digest(Number(s["approved_head"])),
          },
          exact: b >= 2 && s["approved_base"] === b && s["approved_head"] === h,
          ordinary: b === 0,
        });
      }
      for (const id of [2, 3])
        yield* verify({
          base: JSON.stringify(lock(id)),
          head: source,
          clean: true,
          exact: false,
          ordinary: true,
        });
      const prior = {
        ...source,
        governanceFiles: Arr.map(source.governanceFiles ?? [], (entry) => {
          if (entry.path === "SECURITY.md")
            return {
              ...entry,
              sha256:
                "c68e69f81c7c98c8523c265a4285256cdc176957f4bdb0a8e55c64eaaab3f8e6",
            };
          if (entry.path === "skills/proofseam/SKILL.md")
            return {
              ...entry,
              sha256:
                "7f732f4d2205b378532879d43b34108c0a7487fc00e136ca0eea2d32c4594ef7",
            };
          return entry;
        }),
      };
      const priorText = JSON.stringify({
        ...prior,
        manifestDigest: C.computeContractLockDigest(prior),
      });
      const currentText = JSON.stringify(lock(2));
      for (const clean of [true, false]) {
        for (const sameBase of [true, false]) {
          for (const head of [source, lock(5), lock(4)]) {
            yield* verify({
              base: sameBase ? priorText : currentText,
              head,
              clean,
              exact: sameBase && head === source,
              ordinary: !sameBase && head === source,
            });
          }
          for (const h of [4, 5]) {
            for (const sameHead of [true, false]) {
              yield* verify({
                base: sameBase ? currentText : JSON.stringify(lock(3)),
                head: lock(h),
                clean,
                approved: {
                  base: digest(2),
                  head: digest(sameHead ? h : 9 - h),
                },
                exact: sameBase && sameHead,
                ordinary: false,
              });
            }
          }
        }
      }
    } finally {
      fs.rmSync(root, { recursive: true, force: true });
    }
  }).pipe(Effect.provide(NodeServices.layer));

export const runTrajectoryReplay = () =>
  Effect.sync(() => {
    const rounds: Array<{
      round: number;
      probeId: string;
      candidatesBefore: number;
      candidatesAfter: number;
      chosenOutcomeJson: string;
      compilerDiagnostics: ReadonlyArray<string>;
    }> = [];
    let initial = 0;
    let before = 0;
    const decode = S.decodeUnknownResult(C.CegisTrajectoryRecord);
    const snapshot = (
      count: number,
      steps: typeof rounds,
      outcome: string
    ) => ({
      schemaVersion: "trajectory/1",
      trajectoryId: "t",
      runId: "r",
      moduleName: "M",
      promptHash: "h",
      initialCandidates: count,
      rounds: steps,
      outcome,
      sealedSpecHash: outcome === "sealed" ? "s" : null,
      vacuousFiltered: 0,
      tcbLoc: 0,
      recordedAtIso: "2026-12-10T05:00:00Z",
    });
    const probe = (
      round: number,
      candidatesBefore: number,
      candidatesAfter: number
    ) => ({
      round,
      probeId: "p1",
      candidatesBefore,
      candidatesAfter,
      chosenOutcomeJson: "{}",
      compilerDiagnostics: [],
    });
    const check = (record: ReturnType<typeof snapshot>, expected: boolean) =>
      assert.strictEqual(
        Result.isSuccess(decode(record)),
        expected,
        JSON.stringify(record)
      );
    for (const { action, state } of trace("seam-run")) {
      const after = Number(state["candidates"]);
      if (action === "State::init") continue;
      if (action === "State::start") initial = after;
      if (action === "State::narrow")
        rounds.push(probe(rounds.length + 1, before, after));
      const record = snapshot(
        initial,
        rounds,
        action === "State::seal" ? "sealed" : "rejected"
      );
      check(record, true);
      check({ ...record, outcome: "sealed", sealedSpecHash: null }, false);
      assert.strictEqual(rounds.length, state["rounds"]);
      before = after;
    }
    const visit = (start: number, path: typeof rounds, count: number) => {
      check(snapshot(start, path, "sealed"), count === 1);
      check(snapshot(start, path, "exhausted"), count > 1);
      const rejected = snapshot(start, path, "rejected");
      check(rejected, true);
      check({ ...rejected, sealedSpecHash: "s" }, false);
      for (const [index, original] of path.entries()) {
        const limit = path[index - 1]?.candidatesAfter ?? start;
        for (const wrong of [
          { ...original, round: original.round + 0.5 },
          { ...original, candidatesBefore: original.candidatesBefore - 0.5 },
          { ...original, candidatesAfter: original.candidatesAfter + 0.5 },
          { ...original, round: original.round - 1 },
          { ...original, round: original.round + 1 },
          { ...original, candidatesBefore: limit + 1 },
          { ...original, candidatesBefore: original.candidatesAfter },
          { ...original, candidatesAfter: 0 },
          { ...original, candidatesAfter: original.candidatesBefore },
        ]) {
          const changed = path.with(index, wrong);
          for (const outcome of [
            "rejected",
            count === 1 ? "sealed" : "exhausted",
          ])
            check(snapshot(start, changed, outcome), false);
        }
      }
      const n = path.length + 1;
      const invalid = (bad: ReturnType<typeof probe>) => {
        for (const outcome of ["rejected", "sealed", "exhausted"])
          check(snapshot(start, [...path, bad], outcome), false);
      };
      for (const after of [1, 2])
        invalid(probe(n, Math.max(count + 1, after + 1), after));
      for (let prior = 2; prior <= count; prior += 1) {
        for (const wrong of [0, prior, prior + 1])
          invalid(probe(n, prior, wrong));
        for (let after = 1; after < prior; after += 1) {
          for (const wrong of [-1, n - 1, n + 1])
            invalid(probe(wrong, prior, after));
          invalid(probe(n, count + 1, after));
          const valid = probe(n, prior, after);
          if (n > 3) invalid(valid);
          else visit(start, [...path, valid], after);
        }
      }
    };
    check(snapshot(1.5, [], "exhausted"), false);
    check(snapshot(0, [], "rejected"), false);
    for (let start = 1; start <= 5; start += 1) visit(start, [], start);
  });

export const runSpockExpectations = () =>
  Effect.sync(() => {
    const dir = join(repo, "formal");
    for (const file of fs.readdirSync(dir, {
      recursive: true,
      encoding: "utf8",
    }))
      if (Str.endsWith(".spock")(file))
        assert.deepStrictEqual(
          invalidExpectations(readUtf8(join(dir, file))),
          [],
          file
        );
    assert.deepStrictEqual(
      invalidExpectations("struct Helper { flag: Bool, }"),
      []
    );
    for (const source of [
      "",
      "model m {",
      "model m { expect = ok;",
      "model m {}",
      "model m {expect=  ;}",
      "model m { expect = ok; expect = ok; }",
      "model m { expect = ok; expect = invariant(State::safe); }",
    ])
      assert.isNotEmpty(invalidExpectations(source), source);
    const fault = "invariant(State::safe)";
    for (const base of ["ok", fault])
      for (const child of ["", "ok", fault]) {
        const declaration = child === "" ? "" : `expect = ${child};`;
        const source = `model base { expect = ${base}; } model child { ..base; ${declaration} }`;
        const valid = child === fault || (child === "ok" && base === "ok");
        assert.deepStrictEqual(
          invalidExpectations(source),
          valid ? [] : ["child"],
          source
        );
      }
  });
