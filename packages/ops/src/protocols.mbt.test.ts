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
import { enforceLock } from "./workflow-lock.ts";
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
      const lock = (id: number) => {
        const governanceFiles = Arr.take(source.governanceFiles ?? [], 5 - id);
        const manifest = { ...source, governanceFiles };
        return {
          ...manifest,
          manifestDigest: C.computeContractLockDigest(manifest),
        };
      };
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
        git("commit", "-qm", "head", "--allow-empty");
        const main = "refs/remotes/origin/main";
        const read = (before?: string) =>
          readAtBase({ root, before, file: LOCK_PATH });
        assert.isTrue(Result.isFailure(read()));
        git("update-ref", main, "HEAD");
        assert.strictEqual(value(read()), JSON.stringify(lock(3)));
        assert.strictEqual(value(read("HEAD")), JSON.stringify(lock(3)));
        assert.strictEqual(value(read(bases[2])), JSON.stringify(lock(2)));
        assert.isTrue(Result.isFailure(read("absent-ref")));
        const fork = (id: number) =>
          git(
            "commit-tree",
            "HEAD^{tree}",
            "-p",
            bases[id] ?? assert.fail(),
            "-m",
            "main"
          );
        git("update-ref", main, fork(0));
        assert.isUndefined(value(read()));
        git("update-ref", main, fork(2));
        assert.strictEqual(value(read()), JSON.stringify(lock(2)));
        for (const path of [
          ...Rec.values(LOCK_SOURCES),
          ...Arr.map(source.governanceFiles ?? [], (g) => g.path),
        ])
          write(path, fs.readFileSync(join(repo, path), "utf8"));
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
        const digest = (id: number) =>
          id === 0 ? "absent" : lock(id).manifestDigest;
        for (const { state: s } of trace("contract-lock-approval")) {
          const b = Number(s["base"]);
          const h = Number(s["head"]);
          const { base } = comparisons[b] ?? assert.fail();
          write(LOCK_PATH, JSON.stringify(lock(h)));
          write(
            LOCK_SOURCES.workflow,
            s["disk"] === true
              ? fs.readFileSync(join(repo, LOCK_SOURCES.workflow), "utf8")
              : "{}"
          );
          const approved = {
            base: digest(Number(s["approved_base"])),
            head: digest(Number(s["approved_head"])),
          };
          const result = yield* Effect.result(
            enforceLock({ root, base, approved })
          );
          const exact =
            b >= 2 && s["approved_base"] === b && s["approved_head"] === h;
          assert.strictEqual(
            Result.isSuccess(result),
            s["disk"] === true && (b === 0 || exact),
            JSON.stringify({ s, result })
          );
          if (Result.isSuccess(result))
            assert.strictEqual(result.success.relocked, exact);
        }
        write(
          LOCK_SOURCES.workflow,
          fs.readFileSync(join(repo, LOCK_SOURCES.workflow), "utf8")
        );
        write(LOCK_PATH, JSON.stringify(source));
        for (const id of [2, 3]) {
          const verdict = yield* enforceLock({
            root,
            base: JSON.stringify(lock(id)),
          });
          assert.isFalse(verdict.relocked);
        }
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
        const base = JSON.stringify({
          ...prior,
          manifestDigest: C.computeContractLockDigest(prior),
        });
        assert.isTrue(
          Result.isFailure(yield* Effect.result(enforceLock({ root, base })))
        );
        write(
          LOCK_PATH,
          JSON.stringify({
            ...historical,
            manifestDigest: C.computeContractLockDigest(historical),
          })
        );
        assert.isTrue((yield* enforceLock({ root, base })).relocked);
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
      check(snapshot(start, path, "rejected"), true);
      if (count < 2) return;
      const n = path.length + 1;
      for (const bad of [
        probe(n - 1, count, 1),
        probe(-1, count, 1),
        probe(n, count + 1, 1),
        probe(n, count, count),
        probe(n, count, count + 1),
        probe(n, count, 0),
      ])
        check(snapshot(start, [...path, bad], "rejected"), false);
      for (let prior = 2; prior <= count; prior += 1)
        for (let after = 1; after < prior; after += 1) {
          const next = [...path, probe(n, prior, after)];
          if (n > 3) check(snapshot(start, next, "rejected"), false);
          else visit(start, next, after);
        }
    };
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
  maxCrashes: 1,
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
  fault: string,
  recovered: Array<boolean>,
  observed: Array<boolean>
): C.AdversarialSeam => ({
  initial: {},
  step: ({ durable, request, local }) => {
    if (request._tag === "govern")
      return Effect.succeed({
        _tag: "done",
        durable: { ...durable, epoch: request.epoch },
        outcome: "accepted",
      });
    if (fault === "progress")
      return Effect.succeed({
        _tag: "advance",
        durable,
        local: Number(local) + 1,
      });
    if (local === null || fault === "timeout")
      return Effect.succeed({ _tag: "advance", durable, local: true });
    return Effect.succeed({
      _tag: "done",
      durable: { ...durable, paid: true },
      outcome: "accepted",
    });
  },
  recover: (durable) => {
    recovered.push(durable["paid"] === true);
    if (fault === "phantom")
      return Effect.succeed([{ durable: { ...durable, paid: true } }]);
    return Effect.succeed(
      fault === "unfinished"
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
const replay = (witness: ReadonlyArray<C.SeamWitnessStep>, fault = "normal") =>
  Effect.gen(function* () {
    const recovered: Array<boolean> = [];
    const observed: Array<boolean> = [];
    const findings = yield* C.replaySeamWitness({
      seam: adapter(fault, recovered, observed),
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
