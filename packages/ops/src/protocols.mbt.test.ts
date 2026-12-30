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
import { invalidExpectations } from "./specs-anchor-spock.ts";
import { enforceLock } from "./workflow-lock.ts";
import { LOCK_PATH, LOCK_SOURCES } from "./workflow-observer.ts";

const repo = resolve(import.meta.dirname, "../../..");
const decodeStep = S.decodeSync(
  S.fromJsonString(
    S.Struct({
      action: S.String,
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
        for (const path of [
          ...Rec.values(LOCK_SOURCES),
          ...Arr.map(source.governanceFiles ?? [], (g) => g.path),
        ])
          write(path, fs.readFileSync(join(repo, path), "utf8"));
        for (const { state: s } of trace("contract-lock-approval")) {
          const b = Number(s["base"]);
          const h = Number(s["head"]);
          git(
            "update-ref",
            "refs/remotes/origin/main",
            bases[b] ?? assert.fail()
          );
          const base = value(
            readAtBase({ root, before: undefined, file: LOCK_PATH })
          );
          assert.strictEqual(
            base,
            [undefined, "{", JSON.stringify(lock(2)), JSON.stringify(lock(3))][
              b
            ]
          );
          write(LOCK_PATH, JSON.stringify(lock(h)));
          write(
            LOCK_SOURCES.workflow,
            s["disk"] === true
              ? fs.readFileSync(join(repo, LOCK_SOURCES.workflow), "utf8")
              : "{}"
          );
          const approved = {
            base: lock(Number(s["approved_base"])).manifestDigest,
            head: lock(Number(s["approved_head"])).manifestDigest,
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
    for (const { action, state } of trace("seam-run")) {
      const after = Number(state["candidates"]);
      if (action === "State::init") continue;
      if (action === "State::start") initial = after;
      if (action === "State::narrow")
        rounds.push({
          round: rounds.length + 1,
          probeId: "p1",
          candidatesBefore: before,
          candidatesAfter: after,
          chosenOutcomeJson: "{}",
          compilerDiagnostics: [],
        });
      const sealed = action === "State::seal";
      const record = {
        schemaVersion: "trajectory/1",
        trajectoryId: "t",
        runId: "r",
        moduleName: "M",
        promptHash: "h",
        initialCandidates: initial,
        rounds,
        outcome: sealed ? "sealed" : "rejected",
        sealedSpecHash: sealed ? "s" : null,
        vacuousFiltered: 0,
        tcbLoc: 0,
        recordedAtIso: "2026-12-10T05:00:00Z",
      };
      const decode = S.decodeUnknownResult(C.CegisTrajectoryRecord);
      assert.isTrue(Result.isSuccess(decode(record)));
      assert.isFalse(
        Result.isSuccess(
          decode({ ...record, outcome: "sealed", sealedSpecHash: null })
        )
      );
      assert.strictEqual(rounds.length, state["rounds"]);
      before = after;
    }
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
  ],
};
const adapter = (fault: string): C.AdversarialSeam => ({
  initial: {},
  step: ({ durable, request, local }) => {
    if (request._tag === "govern")
      return Effect.succeed({
        _tag: "done",
        durable: { ...durable, epoch: request.epoch },
        outcome: "accepted",
      });
    if (local === null || fault === "timeout")
      return Effect.succeed({ _tag: "advance", durable, local: true });
    return Effect.succeed({
      _tag: "done",
      durable: { ...durable, paid: true },
      outcome: "accepted",
    });
  },
  recover: (durable) =>
    Effect.succeed(
      fault === "unfinished"
        ? [{ durable: { ...durable, paid: durable["paid"] !== true } }]
        : [{ durable }]
    ),
  observe: (durable) => {
    const epoch = Number(durable["epoch"] ?? 0);
    const paid = durable["paid"] === true;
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

it.effect("replays crash recovery and rejects incomplete witnesses", () =>
  Effect.gen(function* () {
    const witness: Array<C.SeamWitnessStep> = [];
    for (const { action } of trace("seam-resume-recovery")) {
      if (action === "State::crash")
        witness.push({ action: "crash", attempt: null, nowMs: null });
      if (action === "State::reply")
        witness.push({ action: "step", attempt: 2, nowMs: 3 });
      const attempt = Arr.findFirstIndex(
        ["State::halt", "State::resume", "State::spend"],
        (x) => x === action
      );
      if (attempt._tag === "Some")
        witness.push({
          action: "start",
          attempt: attempt.value,
          nowMs: attempt.value + 1,
        });
    }
    for (const [fault, expected] of [
      ["normal", null],
      ["timeout", "step-budget-exceeded"],
      ["unfinished", "recovery-not-idempotent"],
    ] as const) {
      const findings = yield* C.replaySeamWitness({
        seam: adapter(fault),
        scenario,
        witness,
      });
      const codes = Arr.map(findings, (x) => x.code);
      if (expected === null) assert.deepStrictEqual(codes, []);
      else assert.include(codes, expected);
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
