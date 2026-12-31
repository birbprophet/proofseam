import { Buffer } from "node:buffer";
import { createHmac } from "node:crypto";

import { assert, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  type Receipt,
  referenceDigest,
  referencePremiseTag,
} from "./receipt-reference.fake.ts";

const candidateId = S.decodeSync(C.CandidateId);

const flipFirstHex = (tag: string): string => {
  const prefix = "hmac-sha256:";
  const body = Str.slice(prefix.length)(tag);
  const first = body[0] === "0" ? "1" : "0";
  return `${prefix}${first}${Str.slice(1)(body)}`;
};

type Alternatives<T> = {
  readonly [K in keyof T]-?: ReadonlyArray<unknown>;
};

const alter = <T extends object>(base: T, table: Alternatives<T>) =>
  Arr.flatMap(Rec.toEntries<string, ReadonlyArray<unknown>>(table), ([k, vs]) =>
    Arr.map(vs, (v) => ({ ...base, [k]: v }))
  );

const without = <T extends object>(base: T, keys: ReadonlyArray<keyof T>) =>
  Arr.map(keys, (key) => {
    const { [key]: _, ...rest } = base;
    return rest;
  });

const failureOf = <A, E>(r: Result.Result<A, E>): E | undefined =>
  Result.isFailure(r) ? r.failure : undefined;

const signBoth = (
  receipt: C.VerificationReceipt,
  secret: string | Uint8Array
) => {
  const direct = C.signReceiptHmac(receipt, secret);
  assert.deepStrictEqual(C.signReceiptHmac(secret)(receipt), direct);
  return direct;
};

const verifyBoth = (receipt: unknown, secret: string | Uint8Array) => {
  const direct = C.verifyReceiptHmac(receipt, secret);
  assert.deepStrictEqual(C.verifyReceiptHmac(secret)(receipt), direct);
  return direct;
};

describe("@proofseam/core/contract CEGIS trajectory/1 MBT", () => {
  it.effect(
    "accepts exactly the legal seam-run traces as trajectory/1",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const decodeTrajectory = S.decodeResult(
          S.fromJsonString(C.CegisTrajectoryRecord)
        );
        const reached = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0x7a_ce01,
          runs: 2000,
          gen: (t) => {
            const rare = () => t.int(0, 11) === 0;
            const faults = new Set<string>();
            const fault = (name: string, bad: boolean) => {
              if (bad) faults.add(name);
            };
            const initial = t.int(0, 20);
            fault("no candidates", initial === 0);
            let left = initial;
            const rounds = Arr.map(Arr.take([0, 1, 2, 3], t.int(0, 4)), (i) => {
              const before = rare() ? t.int(0, 21) : left;
              const next = rare() ? 1 : t.int(1, Math.max(1, left - 1));
              const after = rare() ? left * t.int(0, 1) : next;
              const round = rare() ? i + 2 : i + 1;
              fault("round order", round !== i + 1);
              fault("round cap", i >= 3);
              fault("emptied", after === 0);
              fault("not narrowed", after > 0 && after >= before);
              fault("regrown", before > left);
              left = after;
              return {
                round,
                probeId: "p1",
                chosenOutcomeJson: "0",
                candidatesBefore: before,
                candidatesAfter: after,
                compilerDiagnostics: [],
              };
            });
            const ends = left === 1 ? "sealed" : "exhausted";
            const outcome =
              t.pick([ends, "rejected", "sealed", "exhausted"]) ?? ends;
            const sealed = (outcome === "sealed") !== rare();
            const early =
              left === 2 ? "sealed with 2 left" : `${outcome} early`;
            fault(early, outcome !== "rejected" && outcome !== ends);
            fault(
              sealed ? "stray hash" : "missing hash",
              sealed !== (outcome === "sealed")
            );
            const [year, month] = [t.int(2020, 2030), t.int(1, 12)];
            const day = t.int(27, 31);
            fault(
              "no such day",
              day > new Date(Date.UTC(year, month, 0)).getUTCDate()
            );
            const zone = rare() ? "+00:00" : "Z";
            fault("not UTC", zone !== "Z");
            if (faults.size === 0) {
              reached.add(`legal ${outcome}`);
              reached.add(`legal in ${rounds.length}`);
              reached.add(`legal from ${initial}`);
            } else if (faults.size === 1)
              for (const f of faults) reached.add(f);
            const date = `${year}-${Str.padStart(2, "0")(String(month))}-${day}`;
            const record = JSON.stringify({
              schemaVersion: "trajectory/1",
              trajectoryId: `t${String(initial)}`,
              runId: "r1",
              moduleName: "A",
              promptHash: "h",
              initialCandidates: initial,
              rounds,
              outcome,
              sealedSpecHash: sealed ? "s1" : null,
              vacuousFiltered: 0,
              tcbLoc: 640,
              recordedAtIso: `${date}T05:00:00${zone}`,
            });
            return { record, legal: faults.size === 0 };
          },
          prop: ({ record, legal }) =>
            Effect.sync(() => {
              const decoded = decodeTrajectory(record);
              assert.strictEqual(Result.isSuccess(decoded), legal);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 2000);
        assert.sameMembers(
          [...reached],
          [
            ...Arr.makeBy(20, (i) => `legal from ${i + 1}`),
            "legal sealed",
            "legal exhausted",
            "legal rejected",
            "legal in 0",
            "legal in 1",
            "legal in 2",
            "legal in 3",
            "no candidates",
            "round order",
            "round cap",
            "emptied",
            "not narrowed",
            "regrown",
            "sealed early",
            "sealed with 2 left",
            "exhausted early",
            "stray hash",
            "missing hash",
            "no such day",
            "not UTC",
          ]
        );
      }),
    30_000
  );

  it.effect(
    "keeps every original trajectory and vacuity example",
    () =>
      Effect.gen(function* () {
        const pending = new Set(
          Arr.flatMap(Arr.range(2, 20), (initial) =>
            Arr.map(Arr.range(1, 20), (total) => ({ initial, total }))
          )
        );
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x7a_ce02,
          runs: pending.size,
          gen: (t) => ({ drawn: t.pick([...pending]), killed: t.int(0, 10) }),
          prop: ({ drawn, killed }) =>
            Effect.sync(() => {
              assert.isDefined(drawn);
              const { initial, total } = drawn;
              const clampedKilled = Math.min(killed, total);
              const vac = {
                candidateId: candidateId(`c${String(initial)}`),
                preAndPostSat: true,
                preAndNotPostSat: true,
                mutantsTotal: total,
                mutantsKilled: clampedKilled,
              };
              assert.isTrue(S.is(C.VacuityReport)(vac));
              assert.isFalse(
                S.is(C.VacuityReport)({ ...vac, mutantsKilled: total + 1 })
              );
              const tr = JSON.stringify({
                schemaVersion: "trajectory/1",
                trajectoryId: `t${String(initial)}`,
                runId: "r1",
                moduleName: "A",
                promptHash: "h",
                initialCandidates: initial,
                rounds: [
                  {
                    round: 1,
                    probeId: "p1",
                    chosenOutcomeJson: "0",
                    candidatesBefore: initial,
                    candidatesAfter: 1,
                    compilerDiagnostics: [],
                  },
                ],
                outcome: "sealed",
                sealedSpecHash: "s1",
                vacuousFiltered: 0,
                tcbLoc: 640,
                recordedAtIso: "2026-12-10T05:00:00Z",
              });
              const decodeTr = (raw: string) =>
                Result.isSuccess(
                  S.decodeResult(S.fromJsonString(C.CegisTrajectoryRecord))(raw)
                );
              assert.isTrue(decodeTr(tr));
              assert.isFalse(
                decodeTr(
                  Str.replace(
                    "2026-12-10T05:00:00Z",
                    "2026-02-30T00:00:00Z"
                  )(tr)
                )
              );
              assert.isFalse(decodeTr(Str.replace('"s1"', "null")(tr)));
              assert.isFalse(
                decodeTr(
                  Str.replace('"candidatesAfter":1', '"candidatesAfter":2')(tr)
                )
              );
              for (const mutantsKilled of Arr.range(0, total))
                assert.isTrue(S.is(C.VacuityReport)({ ...vac, mutantsKilled }));
              pending.delete(drawn);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 380);
        assert.strictEqual(pending.size, 0);
      }),
    30_000
  );
});

describe("VerificationReceipt provenance and HMAC MBT", () => {
  it.effect(
    "binds every receipt field, ignores claim and vacuity order, and fails closed on HMAC verification",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x484d_4143,
          runs: 120,
          gen: (t) => {
            const id = String(t.int(1, 50_000));
            const hash = (label: string) => C.sha256Digest(`${label}-${id}`);
            const tools: Required<C.ToolBinaryDigests> = {
              "proofseam-kcheck": hash("kcheck"),
              nanoda: hash("nanoda"),
              "con-leche": hash("con-leche"),
              lean: hash("lean"),
            };
            const provenance: Required<C.ReceiptProvenance> = {
              gitSha: Str.slice(7)(hash("git")),
              gitDirty: t.int(0, 1) === 1,
              cliFlags: ["--verify", `--run=${id}`],
              unitDigest: hash("unit"),
              toolBinaryDigests: tools,
              vcSetDigest: hash("vc"),
              solverVersion: `solver-${id}`,
            };
            const claim = (
              name: string,
              status: C.SurfaceStatus,
              evidence: string
            ): C.SurfaceClaim => ({ name, status, evidence });
            const premises = Arr.makeBy(t.int(1, 3), (i) => ({
              binder: `h${String(i)}`,
              statement: `${id} < ${String(i)}`,
              digest: hash(`premise-${String(i)}`),
            }));
            const loose: Omit<Required<Receipt>, "rung" | "policy"> = {
              moduleName: `Mod${id}`,
              specHash: hash("spec"),
              backend: t.int(0, 1) === 0 ? "lean4" : "independent-kernel",
              toolchain: `tc-${id}`,
              tcbLoc: t.int(1, 500),
              deBruijnBudgetLoc: 2_200,
              theoremCount: 4,
              claims: [
                {
                  ...claim(
                    "a",
                    "assumed",
                    `${id}; ${referencePremiseTag(premises)}`
                  ),
                  premises,
                },
                claim("a", "proven", `1${id}`),
                claim("a", "proven", `2${id}`),
                claim("b", "proven", id),
              ],
              mode: t.int(0, 1) === 0 ? "strict" : "diagnostic",
              vacuity: [
                { name: "a", hypothesisCount: 0, status: "unconditioned" },
                {
                  name: "b",
                  hypothesisCount: t.int(1, 9),
                  status: "witnessed",
                  witnessTheorem: `w${id}`,
                },
                { name: "c", hypothesisCount: 1, status: "unwitnessed" },
              ],
              forbiddenDecls: [`Seam.a${id}`, `Seam.b${id}`],
              reusedOleans: {
                modules: 2,
                sha256: C.sha256Digest(`oleans-${id}`),
                metaRoots: [
                  { root: "Dep", sha256: C.sha256Digest(`dep-${id}`) },
                ],
              },
              provenance,
            };
            const sealed: Omit<Required<Receipt>, "policy"> = {
              ...loose,
              mode: "strict",
              rung: t.int(0, 1) === 0 ? "Differential" : "Kernel-Proven",
              theoremCount: 3,
              claims: Arr.map(["a", "b", "c"], (n) => claim(n, "proven", id)),
            };
            return { loose, sealed, provenance, tools, turn: t.int(1, 2), id };
          },
          prop: ({ loose, sealed, provenance, tools, turn, id }) =>
            Effect.sync(() => {
              const other = C.sha256Digest(`other-${id}`);
              const secret = `ext-secret-${id}`;
              const accepts = (canonical: Receipt) => {
                const shuffled: Receipt = {
                  ...canonical,
                  claims: Arr.rotate(canonical.claims, turn),
                  ...(canonical.vacuity === undefined
                    ? {}
                    : { vacuity: Arr.rotate(canonical.vacuity, turn) }),
                };
                const digest = referenceDigest(canonical);
                assert.strictEqual(C.receiptDigest(canonical), digest);
                assert.strictEqual(C.receiptDigest(shuffled), digest);
                const mac = createHmac("sha256", secret).update(digest);
                const hmacSha256 = `hmac-sha256:${mac.digest("hex")}`;
                assert.isTrue(S.is(C.HmacSha256Tag)(hmacSha256));
                const signed = { ...shuffled, hmacSha256 };
                assert.strictEqual(C.receiptDigest(signed), digest);
                for (const receipt of [shuffled, signed])
                  assert.deepStrictEqual(
                    signBoth(receipt, secret),
                    Result.succeed(signed)
                  );
                const tagged = { ...canonical, hmacSha256 };
                for (const receipt of [signed, tagged])
                  for (const key of [secret, Buffer.from(secret, "utf8")])
                    assert.isTrue(Result.isSuccess(verifyBoth(receipt, key)));
                return tagged;
              };
              const refuses = (
                receipt: unknown,
                reason: C.ReceiptHmacError,
                key: string | Uint8Array = secret
              ) =>
                assert.strictEqual(failureOf(verifyBoth(receipt, key)), reason);

              refuses(loose, "invalid-receipt");
              const [listed, ...others] = loose.claims;
              assert.isDefined(listed);
              const conditioned = {
                ...loose,
                vacuity: Arr.map(loose.vacuity, (v) =>
                  v.name === listed.name
                    ? {
                        ...v,
                        hypothesisCount: listed.premises?.length ?? 0,
                        status: "unwitnessed" as const,
                      }
                    : v
                ),
              };
              const signedConditioned = accepts(conditioned);
              const unlisted = {
                ...listed,
                premises: [],
                evidence: `${id}; premises=0`,
              };
              const compatible = { ...loose, claims: [unlisted, ...others] };
              refuses(
                { ...signedConditioned, claims: compatible.claims },
                "hmac-mismatch"
              );
              refuses({ ...signedConditioned, vacuity: [] }, "invalid-receipt");
              const { vcSetDigest, solverVersion, ...legacy } = provenance;
              const {
                mode,
                vacuity,
                forbiddenDecls,
                reusedOleans,
                provenance: _,
                ...bare
              } = compatible;
              accepts(bare);
              accepts({ ...bare, mode });
              accepts({ ...bare, vacuity });
              accepts({ ...bare, forbiddenDecls });
              accepts({ ...bare, reusedOleans });
              for (const p of [
                legacy,
                { ...legacy, toolBinaryDigests: {} },
                { ...legacy, vcSetDigest },
                { ...legacy, solverVersion },
                { ...legacy, solverVersion: vcSetDigest },
              ])
                accepts({ ...bare, provenance: p });

              const toolCases = [
                ...alter(
                  tools,
                  Rec.map(tools, () => [other])
                ),
                ...without(tools, Rec.keys(tools)),
              ];
              const provenanceCases = [
                ...alter<C.ReceiptProvenance>(provenance, {
                  gitSha: [Str.slice(7)(other)],
                  gitDirty: [!provenance.gitDirty],
                  cliFlags: [[], Arr.reverse(provenance.cliFlags)],
                  unitDigest: [other],
                  toolBinaryDigests: toolCases,
                  vcSetDigest: [other],
                  solverVersion: ["other"],
                }),
                ...without(provenance, ["vcSetDigest", "solverVersion"]),
              ];
              const [first, ...claims] = compatible.claims;
              const [open, witnessed, ...rest] = compatible.vacuity;
              assert.isDefined(first);
              assert.isDefined(open);
              assert.isDefined(witnessed);
              const signedLoose = accepts(compatible);
              const altered = [
                ...alter<Omit<Receipt, "rung" | "policy">>(signedLoose, {
                  moduleName: ["Other"],
                  specHash: [other],
                  backend: [
                    compatible.backend === "lean4"
                      ? "independent-kernel"
                      : "lean4",
                  ],
                  toolchain: ["other"],
                  tcbLoc: [compatible.tcbLoc + 1],
                  deBruijnBudgetLoc: [compatible.deBruijnBudgetLoc + 1],
                  theoremCount: [compatible.theoremCount + 1],
                  claims: [
                    claims,
                    ...Arr.map(
                      alter<C.SurfaceClaim>(first, {
                        name: ["z"],
                        status: ["proven"],
                        evidence: [`other; ${first.evidence}`],
                        premises: [],
                      }),
                      (c) => [
                        c.premises?.length === 0
                          ? { ...c, evidence: "other; premises=0" }
                          : c,
                        ...claims,
                      ]
                    ),
                  ],
                  mode: [mode === "strict" ? "diagnostic" : "strict"],
                  vacuity: [
                    [],
                    [open, ...rest],
                    ...Arr.map(
                      [
                        ...alter<C.TheoremVacuityOutcome>(witnessed, {
                          name: ["z"],
                          hypothesisCount: [witnessed.hypothesisCount + 1],
                          status: ["vacuous"],
                          witnessTheorem: ["other"],
                        }),
                        ...without(witnessed, ["witnessTheorem"]),
                      ],
                      (v) => [open, v, ...rest]
                    ),
                  ],
                  forbiddenDecls: [[`Seam.a${id}`]],
                  reusedOleans: [
                    { ...reusedOleans, modules: 3 },
                    { ...reusedOleans, sha256: other },
                    { ...reusedOleans, metaRoots: [] },
                    {
                      ...reusedOleans,
                      metaRoots: [{ root: "Dep", sha256: other }],
                    },
                  ],
                  provenance: provenanceCases,
                }),
                ...without(signedLoose, [
                  "mode",
                  "vacuity",
                  "forbiddenDecls",
                  "reusedOleans",
                  "provenance",
                ]),
              ];
              for (const receipt of altered) refuses(receipt, "hmac-mismatch");
              const policyAt = (axiom: string) =>
                C.makeVerificationPolicy({
                  maxTcbLoc: compatible.deBruijnBudgetLoc,
                  leanDeps: [],
                  sandboxMode: "strict",
                  allowAxioms: [axiom],
                  vacuityMode: "refute-vacuous",
                });
              const governed = accepts({ ...compatible, policy: policyAt(id) });
              for (const receipt of [
                { ...governed, policy: policyAt(`${id}-other`) },
                ...without(governed, ["policy"]),
              ])
                refuses(receipt, "hmac-mismatch");
              const signedSealed = accepts(sealed);
              for (const receipt of [
                { ...signedSealed, rung: "SMT-Bounded" },
                ...without(signedSealed, ["rung"]),
              ])
                refuses(receipt, "hmac-mismatch");

              refuses(compatible, "missing-hmac");
              refuses(signedLoose, "hmac-mismatch", `${secret}-other`);
              const hmacSha256 = flipFirstHex(signedLoose.hmacSha256);
              refuses({ ...signedLoose, hmacSha256 }, "hmac-mismatch");
              for (const invalid of [
                { extra: 1 },
                { hmacSha256: vcSetDigest },
                { provenance: { ...provenance, vcSetDigest: "not-a-digest" } },
                { provenance: { ...provenance, solverVersion: "" } },
              ])
                refuses({ ...signedLoose, ...invalid }, "invalid-receipt");
              for (const key of [
                "",
                "   ",
                "\0",
                `${secret}\ud800`,
                new Uint8Array(0),
                new Uint8Array(32),
              ]) {
                assert.strictEqual(
                  failureOf(signBoth(compatible, key)),
                  "empty-hmac-key"
                );
                refuses(signedLoose, "empty-hmac-key", key);
              }
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 120);
      }),
    30_000
  );

  it.effect(
    "maps every gate verdict to its fail-closed exit code",
    () =>
      Effect.gen(function* () {
        const expected = {
          PASS_SEALED: 0,
          INFRA_ERROR: 1,
          IMPL_VIOLATION: 2,
          BOUNDARY_CHANGE: 3,
          VACUOUS_CHECK: 2,
          TRANSLATION_MISMATCH: 4,
        } as const;
        const verdict = yield* exhaustive({
          axes: {
            code: Rec.keys(expected),
          },
          prop: ({ code }) =>
            Effect.sync(() => {
              const actual = C.GATE_EXIT_CODES[code];
              assert.strictEqual(actual, expected[code], code);
              assert.strictEqual(actual === 0, code === "PASS_SEALED", code);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );
});
