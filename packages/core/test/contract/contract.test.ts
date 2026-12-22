import { Buffer } from "node:buffer";
import { createHmac } from "node:crypto";

import { assert, describe, it } from "@effect/vitest";
import { checkTape, makeTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arbitrary from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const intIn = (min: number, max: number) =>
  Arbitrary.schema(S.Int.check(S.isBetween({ minimum: min, maximum: max })));

const flipFirstHex = (tag: string): string => {
  const prefix = "hmac-sha256:";
  const body = Str.slice(prefix.length)(tag);
  const first = body[0] === "0" ? "1" : "0";
  return `${prefix}${first}${Str.slice(1)(body)}`;
};

type Receipt = Omit<C.VerificationReceipt, "hmacSha256">;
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

const present = (name: string, value: unknown) =>
  value === undefined ? [] : [[name, value]];

const TOOLS = ["proofseam-kcheck", "nanoda", "con-leche", "lean"] as const;

const provenanceParts = (p: C.ReceiptProvenance) => [
  "provenance",
  p.gitSha,
  p.gitDirty,
  p.cliFlags,
  p.unitDigest,
  Arr.flatMap(TOOLS, (name) => present(name, p.toolBinaryDigests[name])),
  ...present("vcSetDigest", p.vcSetDigest),
  ...present("solverVersion", p.solverVersion),
];

const vacuityPart = (v: C.TheoremVacuityOutcome) => [
  v.name,
  v.hypothesisCount,
  v.status,
  v.witnessTheorem ?? "",
];

const referenceDigest = (r: Receipt): string =>
  C.sha256Digest(
    JSON.stringify([
      "proofseam:verification-receipt/1",
      r.moduleName,
      r.specHash,
      r.backend,
      r.toolchain,
      r.tcbLoc,
      r.deBruijnBudgetLoc,
      r.theoremCount,
      Arr.map(r.claims, (c) => [c.name, c.status, c.evidence]),
      ...present("rung", r.rung),
      ...present("mode", r.mode),
      ...present("vacuity", r.vacuity && Arr.map(r.vacuity, vacuityPart)),
      ...(r.provenance ? [provenanceParts(r.provenance)] : []),
    ])
  );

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
  it.prop(
    "accepts exactly the legal seam-run traces as trajectory/1",
    [intIn(0, 2 ** 32 - 1)],
    ([seed]) => {
      const t = makeTape({ seed });
      const rare = () => t.int(0, 11) === 0;
      const [total, killed] = [t.int(0, 9), t.int(0, 9)];
      const initial = t.int(0, 7);
      let [left, legal] = [initial, initial > 0];
      const rounds = Arr.map(Arr.take([0, 1, 2, 3], t.int(0, 4)), (i) => {
        const before = rare() ? t.int(0, 7) : left;
        const next = Math.max(1, left - t.int(1, 3));
        const after = rare() ? left * t.int(0, 1) : next;
        const round = rare() ? i + 2 : i + 1;
        legal &&= round === i + 1 && i < 3;
        legal &&= 0 < after && after < before && before <= left;
        left = after;
        return { round, before, after };
      });
      const ends = left === 1 ? "sealed" : "exhausted";
      const outcome = t.pick([ends, "rejected", "sealed", "exhausted"]);
      const sealed = (outcome === "sealed") !== rare();
      legal &&= outcome === "rejected" || outcome === ends;
      legal &&= sealed === (outcome === "sealed");
      const [year, month] = [t.int(2020, 2030), t.int(1, 12)];
      const day = t.int(27, 31);
      const last = new Date(Date.UTC(year, month, 0)).getUTCDate();
      const zone = rare() ? "+00:00" : "Z";
      legal &&= day <= last && zone === "Z";
      const date = `${year}-${Str.padStart(2, "0")(String(month))}-${day}`;
      const vac = {
        candidateId: S.decodeSync(C.CandidateId)(`c${String(initial)}`),
        preAndPostSat: true,
        preAndNotPostSat: true,
        mutantsTotal: total,
        mutantsKilled: killed,
      };
      assert.strictEqual(S.is(C.VacuityReport)(vac), killed <= total);
      const tr = JSON.stringify({
        schemaVersion: "trajectory/1",
        trajectoryId: `t${String(initial)}`,
        runId: "r1",
        moduleName: "A",
        promptHash: "h",
        initialCandidates: initial,
        rounds: Arr.map(rounds, ({ round, before, after }) => ({
          round,
          probeId: "p1",
          chosenOutcomeJson: "0",
          candidatesBefore: before,
          candidatesAfter: after,
          compilerDiagnostics: [],
        })),
        outcome,
        sealedSpecHash: sealed ? "s1" : null,
        vacuousFiltered: 0,
        tcbLoc: 640,
        recordedAtIso: `${date}T05:00:00${zone}`,
      });
      const codec = S.fromJsonString(C.CegisTrajectoryRecord);
      assert.strictEqual(Result.isSuccess(S.decodeResult(codec)(tr)), legal);
    },
    { arbitrary: { runs: 2000, seed: 0x7a_ce01 } }
  );
});

describe("VerificationReceipt provenance and HMAC MBT", () => {
  it.effect(
    "binds every receipt field, ignores claim and vacuity order, and fails closed on HMAC verification",
    () =>
      Effect.gen(function* () {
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
            const loose: Omit<Required<Receipt>, "rung"> = {
              moduleName: `Mod${id}`,
              specHash: hash("spec"),
              backend: t.int(0, 1) === 0 ? "lean4" : "independent-kernel",
              toolchain: `tc-${id}`,
              tcbLoc: t.int(1, 500),
              deBruijnBudgetLoc: 2_200,
              theoremCount: 4,
              claims: [
                claim("a", "assumed", id),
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
              provenance,
            };
            const sealed: Required<Receipt> = {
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

              const { vcSetDigest, solverVersion, ...legacy } = provenance;
              const { mode, vacuity, provenance: _, ...bare } = loose;
              accepts(bare);
              accepts({ ...bare, mode });
              accepts({ ...bare, vacuity });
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
              const [first, ...claims] = loose.claims;
              const [open, witnessed, ...rest] = loose.vacuity;
              assert.isDefined(first);
              assert.isDefined(open);
              assert.isDefined(witnessed);
              const signedLoose = accepts(loose);
              const altered = [
                ...alter<Omit<Receipt, "rung">>(signedLoose, {
                  moduleName: ["Other"],
                  specHash: [other],
                  backend: [
                    loose.backend === "lean4" ? "independent-kernel" : "lean4",
                  ],
                  toolchain: ["other"],
                  tcbLoc: [loose.tcbLoc + 1],
                  deBruijnBudgetLoc: [loose.deBruijnBudgetLoc + 1],
                  theoremCount: [loose.theoremCount + 1],
                  claims: [
                    claims,
                    ...Arr.map(
                      alter<C.SurfaceClaim>(first, {
                        name: ["z"],
                        status: ["proven"],
                        evidence: ["other"],
                      }),
                      (c) => [c, ...claims]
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
                  provenance: provenanceCases,
                }),
                ...without(signedLoose, ["mode", "vacuity", "provenance"]),
              ];
              for (const receipt of altered) refuses(receipt, "hmac-mismatch");
              const signedSealed = accepts(sealed);
              for (const receipt of [
                { ...signedSealed, rung: "SMT-Bounded" },
                ...without(signedSealed, ["rung"]),
              ])
                refuses(receipt, "hmac-mismatch");

              refuses(loose, "missing-hmac");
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
                  failureOf(signBoth(loose, key)),
                  "empty-hmac-key"
                );
                refuses(signedLoose, "empty-hmac-key", key);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
      })
  );
});
