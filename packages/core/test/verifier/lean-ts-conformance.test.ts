import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, describe, it } from "@effect/vitest";
import { checkTape, encodeTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as R from "@proofseam/core/realize";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as SI from "@proofseam/core/verifier/statement-inspect";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as VA from "@proofseam/core/verifier/verdict-axioms";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const texts = S.Array(S.String);
const indices = S.Array(S.Int);
const Vector = S.Union([
  S.Tuple([
    S.Literal("quorumkcheck"),
    texts,
    texts,
    texts,
    S.Array(C.QuorumCheckerVerdict),
    S.String,
    S.Boolean,
  ]),
  S.Tuple([S.Literal("replay"), S.Int, S.NullOr(S.Int), S.String, S.Boolean]),
  S.Tuple([
    S.Literal("verdictlattice"),
    texts,
    texts,
    S.Boolean,
    texts,
    S.String,
    S.Boolean,
    S.Boolean,
    texts,
  ]),
  S.Tuple([
    S.Literal("specaudit"),
    S.Array(indices),
    indices,
    S.Array(S.Boolean),
    S.Boolean,
    indices,
    indices,
    S.Boolean,
  ]),
]);
type Vector = typeof Vector.Type;
const decode = S.decodeUnknownSync(S.fromJsonString(Vector));

const payload =
  '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}\n{"in":1,"str":{"pre":0,"str":"sample"}}\n{"il":1,"succ":0}\n{"ie":0,"sort":0}\n{"ie":1,"sort":1}\n{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}\n';
const artifact = { payload, expectedDigest: C.sha256Digest(payload) };

const quorum = ([, ids, families, voters, votes, expected, accepted]: Extract<
  Vector,
  readonly ["quorumkcheck", ...unknown[]]
>) => {
  const required = Arr.zipWith(ids, families, (kernelId, kernelFamily) => ({
    kernelId,
    kernelFamily,
    toolchain: "lean",
  }));
  const reports = Arr.zipWith(voters, votes, (kernelId, verdict) => ({
    kernelId,
    verdict,
    digest: artifact.expectedDigest,
    axioms: [],
  }));
  const actual = Q.evaluateNanodaQuorum({ artifact, required, reports });
  assert.strictEqual(actual, expected);
  assert.strictEqual(actual === "Proven", accepted);
};

const usePosixEcho = process.platform !== "win32";
const ECHO_ENTRY = usePosixEcho ? "echo.sh" : "echo.mjs";
const ECHO_KIND = usePosixEcho ? "rust" : "typescript";
const ECHO_SOURCE = usePosixEcho
  ? '#!/bin/sh\nin=$(cat)\nprintf "%s\\n" "$in"\nif [ "$in" = "null" ]; then exit 3; fi\n'
  : 'import {readFileSync} from "node:fs"; const input=readFileSync(0,"utf8"); process.stdout.write(input); if(input.trim()==="null") process.exitCode=3;';

const replay = (
  cwd: string,
  [, expected, input, tag, retained]: Extract<
    Vector,
    readonly ["replay", ...unknown[]]
  >
) =>
  Effect.gen(function* () {
    const witness = yield* Effect.fromResult(
      C.makeWitnessEnvelope({
        kind: "counterexample",
        seamId: "sample",
        property: "identity",
        input,
        expected,
      })
    );
    const actual = yield* R.replayCounterexample({
      witness,
      realization: { kind: ECHO_KIND, cwd, entry: ECHO_ENTRY },
    });
    assert.strictEqual(actual._tag, tag);
    assert.strictEqual(actual.code === "IMPL_VIOLATION", retained);
    if (actual._tag === "replay_error")
      assert.strictEqual(
        actual.diagnostic.message,
        "Realization exited with code 3"
      );
    else
      assert.deepStrictEqual(
        [actual.diagnostic.expected, actual.diagnostic.observed],
        [expected, input]
      );
  });

const verdict = (key: readonly string[]): C.ObligationVerdict => {
  const [rank, arg, loc] = key;
  switch (rank ?? "") {
    case "0":
      return { kind: "proven-certified" };
    case "1":
      return {
        kind: "proven-modulo",
        assumptions: S.decodeUnknownSync(S.NonEmptyArray(S.String))(
          key.slice(1)
        ),
      };
    case "2":
      return {
        kind: "undecided",
        reason: S.decodeUnknownSync(C.UndecidedReason)(arg),
      };
    case "3":
      return {
        kind: "outside-profile",
        diagnostic: {
          construct: Arr.getUnsafe(key, 1),
          file: Str.split(":")(loc ?? "")[0],
          line: 1,
          column: 1,
          profileRow: "sample",
        },
      };
    case "4":
      return { kind: "refuted" };
    default:
      throw new Error("Invalid verdict key");
  }
};

const bucket = (v: C.ObligationVerdict, provenance: C.SolverProvenance) =>
  C.obligationBucket({ name: "sample", verdict: v, provenance });
const order = Order.mapInput(
  Order.Array(Order.String),
  (v: C.ObligationVerdict) => {
    if (C.gatePasses(v, true))
      return v.kind === "proven-modulo" ? ["1", ...v.assumptions] : ["0"];
    if (!C.gatePasses(v, false)) return ["4"];
    if (
      v.kind === "outside-profile" &&
      bucket(v, "kernel-certified") === "not-applicable"
    )
      return ["3", v.diagnostic.construct, v.diagnostic.file];
    return ["2", C.renderVerdict(v)];
  }
);

const lattice = ([
  ,
  left,
  right,
  le,
  joined,
  rendered,
  strict,
  loose,
  buckets,
]: Extract<Vector, readonly ["verdictlattice", ...unknown[]]>) => {
  const a = verdict(left);
  const b = verdict(right);
  assert.strictEqual(Order.isLessThanOrEqualTo(order)(a, b), le);
  const v = Order.max(order)(a, b);
  assert.deepStrictEqual(v, verdict(joined));
  assert.strictEqual(C.renderVerdict(v), rendered);
  assert.strictEqual(C.gatePasses(v, true), strict);
  assert.strictEqual(C.gatePasses(v, false), loose);
  assert.deepStrictEqual(
    [
      bucket(v, "kernel-certified"),
      bucket(v, "mbt-only"),
      bucket(v, "z3-only"),
    ],
    buckets
  );
};

const vacuity = (
  ps: readonly boolean[],
  truth: boolean,
  refs: readonly number[]
) => {
  const mutation = (
    kind: VG.MutationClass,
    target: string,
    survived: boolean
  ): VG.MutationResult => ({
    spec: {
      kind,
      target,
      sourceHash: artifact.expectedDigest,
      mutantHash: C.sha256Digest(target),
    },
    outcome: survived ? "survived" : "killed",
  });
  const results = [
    mutation("swapConstant", "conclusion", truth),
    mutation("negateConclusion", "premises", Arr.some(ps, Boolean)),
    ...Arr.map([0, 1], (i) =>
      mutation("dropHypothesis", String(i), !refs.includes(i))
    ),
  ];
  const ledger = { results, required: Arr.map(results, (r) => r.spec) };
  return VG.evaluateVacuityGate({
    ...ledger,
    digest: VG.computeMutationLedgerDigest(ledger),
  });
};

const audit = ([, edges, leaves, ps, truth, refs, expected, flagged]: Extract<
  Vector,
  readonly ["specaudit", ...unknown[]]
>) =>
  Effect.gen(function* () {
    const nodes = new Map<string, SI.StatementClosureEntry>();
    for (const [i, deps] of edges.entries()) {
      const name = String(i);
      nodes.set(name, {
        name,
        module: "Sample",
        kind: leaves.includes(i) ? "axiom" : "def",
        references: Arr.map(deps, (n) => String(n)),
        levelParams: [],
        elaboratedType: "Prop",
        rawType: "Prop",
        elaboratedValue: null,
        rawValue: null,
        axioms: [],
      });
    }
    const closure = yield* Effect.fromResult(
      SI.statementClosure({
        directRefs: [String(edges.length - 1)],
        byName: nodes,
      })
    );
    const entries = Arr.map(
      Arr.filter(closure, (e) => e.kind === "axiom"),
      (e) => ({ target: "Sample", kind: "axiom" as const, name: e.name })
    );
    const ledger = yield* Effect.fromResult(
      VA.buildVerdictAxiomsLedger({ targets: ["Sample"], entries })
    );
    assert.deepStrictEqual(
      Arr.map(ledger.entries, (e) => Number(e.name)),
      expected
    );
    assert.strictEqual(vacuity(ps, truth, refs), flagged ? "vacuous" : "sound");
  });

const compare = (cwd: string, v: Vector) =>
  Effect.gen(function* () {
    switch (v[0]) {
      case "quorumkcheck":
        return quorum(v);
      case "replay":
        return yield* replay(cwd, v);
      case "verdictlattice":
        return lattice(v);
      case "specaudit":
        return yield* audit(v);
    }
  });

describe("Lean differential conformance", () => {
  it.live("replays every generated tape", () =>
    Effect.acquireUseRelease(
      Effect.sync(() => {
        const cwd = fs.mkdtempSync(
          path.join(os.tmpdir(), "proofseam-conformance-")
        );
        fs.writeFileSync(path.join(cwd, ECHO_ENTRY), ECHO_SOURCE, {
          mode: 0o755,
        });
        return cwd;
      }),
      (cwd) =>
        Effect.gen(function* () {
          const raw = fs.readFileSync(
            new URL("./lean-ts-conformance.jsonl", import.meta.url),
            "utf8"
          );
          const vectors = Arr.map(Str.split("\n")(Str.trim(raw)), (line) =>
            decode(line)
          );
          assert.strictEqual(vectors.length, 411);
          const replayIndices: Array<number> = [];
          for (const [index, vec] of vectors.entries()) {
            if (vec[0] === "replay") {
              replayIndices.push(index);
              continue;
            }
            const result = yield* checkTape({
              token: encodeTape([index]),
              gen: (t) => Arr.getUnsafe(vectors, t.int(0, vectors.length - 1)),
              prop: (v) => compare(cwd, v),
            });
            assert.strictEqual(result._tag, "Passed", JSON.stringify(result));
          }
          yield* Effect.forEach(
            replayIndices,
            (index) =>
              Effect.gen(function* () {
                const result = yield* checkTape({
                  token: encodeTape([index]),
                  gen: (t) =>
                    Arr.getUnsafe(vectors, t.int(0, vectors.length - 1)),
                  prop: (v) => compare(cwd, v),
                });
                assert.strictEqual(
                  result._tag,
                  "Passed",
                  JSON.stringify(result)
                );
              }),
            { concurrency: 8, discard: true }
          );
        }),
      (cwd) =>
        Effect.sync(() => fs.rmSync(cwd, { recursive: true, force: true }))
    )
  );
});
