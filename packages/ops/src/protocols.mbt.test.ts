import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { readAtBase } from "./merge-base.ts";
import { invalidExpectations, spock } from "./specs-anchor-spock.ts";
import type { Relock } from "./workflow-lock.ts";
import { LOCK_PATH, LOCK_SOURCES } from "./workflow-observer.ts";

const repo = resolve(import.meta.dirname, "../../..");
const decodeStep = S.decodeSync(
  S.fromJsonString(
    S.Struct({
      action: S.String,
      args: S.optionalKey(S.Array(S.Union([S.Int, S.Boolean]))),
      state: S.Record(S.String, S.Union([S.Int, S.Boolean])),
    })
  )
);
const trace = (name: string) =>
  Arr.map(
    Str.split("\n")(
      Str.trim(fs.readFileSync(join(repo, "formal", name + ".jsonl"), "utf8"))
    ),
    (line) => decodeStep(line)
  );
const value = <A, E>(r: Result.Result<A, E>) =>
  Result.isSuccess(r) ? r.success : assert.fail(String(r.failure));

it.effect(
  "replays approval across Git bases and disk changes",
  () =>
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
        C.decodeContractLockManifestJson(
          fs.readFileSync(join(repo, LOCK_PATH), "utf8")
        )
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
          if (id > 0)
            write(LOCK_PATH, id === 1 ? "{" : JSON.stringify(lock(id)));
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
            [undefined, "{", JSON.stringify(lock(2)), JSON.stringify(lock(3))][
              id
            ]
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
          () => import("./workflow-lock.ts")
        );
        const fixtures = new Map<string, string>();
        const diskRoot = (head: C.ContractLockManifest, clean: boolean) => {
          const key = head.manifestDigest + String(clean);
          const existing = fixtures.get(key);
          if (existing !== undefined) return existing;
          const id = String(fixtures.size);
          const dir = join(root, id);
          const put = (path: string, text: string) =>
            write(join(id, path), text);
          put(LOCK_PATH, JSON.stringify(head));
          for (const path of [
            ...Rec.values(LOCK_SOURCES),
            ...Arr.map(source.governanceFiles ?? [], (g) => g.path),
          ])
            put(
              path,
              !clean && path === LOCK_SOURCES.workflow
                ? "{}"
                : fs.readFileSync(join(repo, path), "utf8")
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
            exact:
              b >= 2 && s["approved_base"] === b && s["approved_head"] === h,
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
        const historical = {
          schemaVersion: source.schemaVersion,
          workflows: source.workflows,
          invariants: source.invariants,
        };
        const prior = {
          ...historical,
          invariants: Arr.map(source.invariants, (item) => {
            if (item.id === "job:rust")
              return {
                ...item,
                oracleDigest:
                  "sha256:fe345e4e7f7a07f2d0372ff6d67a6df1ea7a8a4b2f2e611b55b8e54579e090cb",
              };
            if (item.id === "step:rust/Check Rust")
              return {
                ...item,
                oracleDigest:
                  "sha256:386b8b6e36cbe0f545486cb49c444196554735f5a74b5ae5064ee760d77b17d1",
              };
            return item;
          }),
        };
        const priorText = JSON.stringify({
          ...prior,
          manifestDigest: C.computeContractLockDigest(prior),
        });
        const approvedHead = {
          ...historical,
          manifestDigest: C.computeContractLockDigest(historical),
        };
        const currentText = JSON.stringify(lock(2));
        for (const clean of [true, false]) {
          for (const sameBase of [true, false]) {
            for (const head of [approvedHead, lock(5), lock(4), source]) {
              yield* verify({
                base: sameBase ? priorText : currentText,
                head,
                clean,
                exact: sameBase && head === approvedHead,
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
    }).pipe(Effect.provide(NodeServices.layer)),
  20000
);

it.effect("replays narrowing and sealing against trajectory", () =>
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
  })
);

const grant = {
  client: "client",
  externalId: "order",
  pool: "budget",
  amount: 1,
};
const scenario: C.AdversarialSeamScenario = {
  schemaVersion: "adversarial-seam/1",
  seamId: "replay",
  faults: ["crash"],
  pools: [{ pool: "budget", cap: 1 }],
  ttlMs: 10,
  nonceWindow: 1,
  clockSkewsMs: [0],
  maxCrashes: 2,
  maxStepsPerAttempt: 2,
  maxStates: 100,
  requests: [
    {
      atMs: 1,
      request: { _tag: "govern", proposalId: "stop", mode: "halted", epoch: 1 },
    },
    {
      atMs: 2,
      request: { _tag: "govern", proposalId: "go", mode: "active", epoch: 2 },
    },
    { atMs: 3, request: { _tag: "spend", ...grant } },
    { atMs: 4, request: { _tag: "spend", ...grant } },
  ],
};
const adapter = (
  primary: string,
  secondary: string,
  recovered: Array<boolean>,
  observed: Array<boolean>
): C.AdversarialSeam => ({
  initial: {},
  step: ({ durable, request, local, nowMs }) => {
    const fault = nowMs === 4 ? secondary : primary;
    if (request._tag === "govern")
      return Effect.succeed({
        _tag: "done",
        durable: { ...durable, epoch: request.epoch },
        outcome: "accepted",
      });
    if (fault === "persist" && local === null)
      return Effect.succeed({
        _tag: "advance",
        durable: { ...durable, paid: true },
        local: true,
      });
    if (fault === "progress" || (fault === "late" && Number(local) < 2))
      return Effect.succeed({
        _tag: "advance",
        durable,
        local: Number(local) + 1,
      });
    if (local === null || fault === "timeout")
      return Effect.succeed({ _tag: "advance", durable, local: true });
    if (fault === "duplicate")
      return Effect.succeed({ _tag: "done", durable, outcome: "duplicate" });
    return Effect.succeed({
      _tag: "done",
      durable: fault === "never" ? durable : { ...durable, paid: true },
      outcome: "accepted",
    });
  },
  recover: (durable) => {
    recovered.push(durable["paid"] === true);
    if (primary === "phantom")
      return Effect.succeed([{ durable: { ...durable, paid: true } }]);
    return Effect.succeed(
      primary === "unfinished"
        ? [{ durable: { ...durable, paid: durable["paid"] !== true } }]
        : [{ durable }]
    );
  },
  observe: (durable) => {
    const epoch = Number(durable["epoch"] ?? 0);
    const paid = durable["paid"] === true;
    observed.push(paid);
    return Effect.succeed({
      pools: [{ pool: "budget", spent: paid ? 1 : 0 }],
      grants: paid ? [grant] : [],
      events: [],
      subjects: [],
      governance: {
        epoch,
        mode: epoch === 1 ? "halted" : "active",
        proposalId: [null, "stop", "go"][epoch] ?? null,
      },
    });
  },
});

const move = (
  action: C.SeamWitnessStep["action"],
  attempt: number
): C.SeamWitnessStep => ({
  action,
  attempt,
  nowMs: attempt + 1,
});
const crash: C.SeamWitnessStep = {
  action: "crash",
  attempt: null,
  nowMs: null,
};
const replay = (
  witness: ReadonlyArray<C.SeamWitnessStep>,
  fault = "normal",
  secondary = fault
) =>
  Effect.gen(function* () {
    const recovered: Array<boolean> = [];
    const observed: Array<boolean> = [];
    const findings = yield* C.replaySeamWitness({
      seam: adapter(fault, secondary, recovered, observed),
      scenario,
      witness,
    });
    return { findings, recovered, observed };
  });

it.effect("replays crash recovery and rejects incomplete witnesses", () =>
  Effect.gen(function* () {
    const path = trace("seam-resume-recovery");
    for (const written of [false, true]) {
      const steps = Arr.map(path, (row) => {
        if (row.state["interrupted"] !== true) return row;
        return {
          ...row,
          ...(row.action === "State::crash" ? { args: [written] } : {}),
          state: {
            ...row.state,
            wrote: written,
            record: written || Number(row.state["replies"]) > 0,
          },
        };
      });
      execFileSync(
        spock,
        [
          "trace",
          join(repo, "formal/seam-resume-recovery.spock"),
          "-",
          "--model",
          "recovery",
          "--max-hidden",
          "0",
          "--require-all-fields",
        ],
        {
          input:
            Arr.join(
              Arr.map(steps, (row) => JSON.stringify(row)),
              "\n"
            ) + "\n",
          timeout: 6000,
        }
      );
      const witness: Array<C.SeamWitnessStep> = [];
      let replies = 0;
      let completed = false;
      for (const { action, state, args } of steps) {
        if (action === "State::halt") witness.push(move("start", 0));
        if (action === "State::resume") witness.push(move("start", 1));
        if (action === "State::spend") witness.push(move("start", 2));
        if (action === "State::crash") {
          assert.isTrue(state["recovering"]);
          witness.push(
            args?.[0] === true ? move("crash-before-reply", 2) : crash
          );
        }
        if (action === "State::recover") {
          const result = yield* replay(witness);
          assert.deepStrictEqual(result.findings, []);
          assert.strictEqual(result.recovered[0], written);
          assert.strictEqual(result.observed.at(-1), state["record"]);
          assert.isFalse(state["recovering"]);
          assert.isTrue(state["eligible"]);
        }
        if (action === "State::reply") {
          witness.push(move("step", 2));
          replies += 1;
        }
        if (action === "State::finish") {
          const result = yield* replay(witness);
          assert.deepStrictEqual(result.findings, []);
          assert.strictEqual(result.observed.at(-1), state["record"]);
          assert.isFalse(state["running"]);
          assert.isFalse(state["recovering"]);
          assert.isFalse(state["timed_out"]);
          assert.isTrue(state["success"]);
          completed = true;
        }
        assert.strictEqual(state["replies"], replies);
      }
      assert.isTrue(completed);
      assert.strictEqual(replies, 1);
      const duplicate = yield* replay([
        ...witness,
        move("start", 3),
        move("step", 3),
      ]);
      assert.deepStrictEqual(
        Arr.map(duplicate.findings, (f) => [f.code, f.actual]),
        [["duplicate-acceptance", "2 accepted replies"]]
      );
    }
    for (const timing of ["persist", "normal", "never"]) {
      for (const ending of ["reply", "lost", "crash"] as const) {
        const last =
          ending === "lost" ? move("crash-before-reply", 2) : move("step", 2);
        const result = yield* replay(
          [move("start", 2), ending === "crash" ? crash : last],
          timing
        );
        const paid =
          timing === "persist" || (timing === "normal" && ending !== "crash");
        const missing = ending === "reply" && !paid;
        assert.deepStrictEqual(
          Arr.map(result.findings, (f) => f.code),
          missing ? ["lost-write"] : [],
          JSON.stringify({ timing, ending })
        );
        assert.strictEqual(result.observed.at(-1), paid);
      }
    }
    const halt = move("start", 0);
    const resume = move("start", 1);
    const endings = ["reply", "lost", "written", "unwritten"] as const;
    type Ending = (typeof endings)[number];
    const attempt = (id: number, end: Ending) => {
      const begin = move("start", id);
      if (end === "written" || end === "unwritten") return [begin, crash];
      return [begin, move(end === "lost" ? "crash-before-reply" : "step", id)];
    };
    for (const halted of [false, true]) {
      for (const resumed of [false, true]) {
        const prefix = [
          ...(halted ? [halt] : []),
          ...(resumed ? [resume] : []),
        ];
        const blocked = halted && !resumed;
        for (const last of ["step", "crash-before-reply"] as const) {
          const concurrent = yield* replay([
            ...prefix,
            move("start", 2),
            move("start", 3),
            move("step", 2),
            move(last, 3),
          ]);
          const codes = Arr.map(concurrent.findings, (f) => f.code);
          assert.strictEqual(
            Arr.contains(codes, "duplicate-acceptance"),
            last === "step"
          );
          assert.strictEqual(
            Arr.contains(codes, "spend-while-halted"),
            blocked
          );
          assert.strictEqual(
            codes.length,
            Number(blocked) + Number(last === "step")
          );
        }
        for (const end of endings) {
          const witness = [...prefix, ...attempt(2, end)];
          const writes = end !== "unwritten";
          const fault = end === "written" ? "persist" : "normal";
          const first = yield* replay(witness, fault);
          const forbidden = blocked && writes;
          assert.deepStrictEqual(
            Arr.map(first.findings, (f) => f.code),
            forbidden ? ["spend-while-halted"] : [],
            JSON.stringify({ halted, resumed, end })
          );
          assert.strictEqual(first.observed.at(-1), writes);
          if (forbidden) continue;
          for (const next of endings) {
            const pair = [...witness, ...attempt(3, next)];
            const second = yield* replay(
              pair,
              fault,
              next === "written" ? "persist" : "normal"
            );
            const duplicate = end === "reply" && next === "reply";
            if (duplicate) {
              const repeated = yield* replay(pair, fault, "duplicate");
              assert.deepStrictEqual(repeated.findings, []);
              assert.isTrue(repeated.observed.at(-1));
            }
            const illegal = blocked && next !== "unwritten";
            const expected: Array<string> = [];
            if (duplicate) expected.push("duplicate-acceptance");
            if (illegal) expected.push("spend-while-halted");
            assert.deepStrictEqual(
              Arr.map(second.findings, (f) => f.code),
              expected,
              JSON.stringify({ halted, resumed, end, next })
            );
            assert.strictEqual(
              second.observed.at(-1),
              writes || next !== "unwritten"
            );
          }
        }
        for (const fault of ["progress", "late"]) {
          for (const prior of [undefined, ...endings]) {
            if (blocked && prior !== undefined && prior !== "unwritten")
              continue;
            const id = prior === undefined ? 2 : 3;
            const setup = prior === undefined ? [] : attempt(2, prior);
            const steps = [
              ...prefix,
              ...setup,
              move("start", id),
              move("step", id),
              move("step", id),
            ];
            const earlier = prior === "written" ? "persist" : "normal";
            if (fault === "late") {
              const lost = yield* replay(
                steps.with(-1, move("crash-before-reply", id)),
                prior === undefined ? fault : earlier,
                fault
              );
              assert.include(
                Arr.map(lost.findings, (f) => f.code),
                "step-budget-exceeded"
              );
              assert.strictEqual(
                lost.observed.at(-1),
                prior !== undefined && prior !== "unwritten"
              );
            }
            const over = yield* replay(
              steps,
              prior === undefined ? fault : earlier,
              fault
            );
            assert.deepStrictEqual(
              Arr.map(over.findings, (f) => [f.code, f.actual]),
              [["step-budget-exceeded", "still running"]],
              JSON.stringify({ halted, resumed, fault, prior })
            );
          }
        }
      }
    }
    const start = move("start", 2);
    const step = move("step", 2);
    for (const [fault, steps, expected] of [
      ["normal", [move("start", 0), start, step], "spend-while-halted"],
      ["phantom", [start, crash], "phantom-write"],
      ["timeout", [start, step], "step-budget-exceeded"],
      ["progress", [start, step, step], "step-budget-exceeded"],
      ["unfinished", [start, crash], "recovery-not-idempotent"],
      [
        "unfinished",
        [start, move("crash-before-reply", 2)],
        "recovery-not-idempotent",
      ],
    ] as const) {
      const { findings } = yield* replay(steps, fault);
      assert.deepStrictEqual(
        Arr.map(findings, (f) => f.code),
        [expected],
        fault
      );
      if (fault === "progress")
        assert.strictEqual(findings[0]?.actual, "still running");
    }
  })
);

it.effect("checks explicit Spock expectations across inheritance", () =>
  Effect.sync(() => {
    const dir = join(repo, "formal");
    for (const file of fs.readdirSync(dir, {
      recursive: true,
      encoding: "utf8",
    }))
      if (Str.endsWith(".spock")(file))
        assert.deepStrictEqual(
          invalidExpectations(fs.readFileSync(join(dir, file), "utf8")),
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
  })
);
