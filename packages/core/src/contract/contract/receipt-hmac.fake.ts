import { Buffer } from "node:buffer";
import { createHmac } from "node:crypto";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import type { Tape } from "../../tape-replay.fake.ts";
import { makeVerificationPolicy } from "../policy.ts";
import {
  type Receipt,
  referenceDigest,
  referencePremiseTag,
} from "../receipt-reference.fake.ts";
import {
  HmacSha256Tag,
  receiptDigest,
  type ReceiptHmacError,
  type ReceiptProvenance,
  signReceiptHmac,
  type SurfaceClaim,
  type SurfaceStatus,
  type TheoremVacuityOutcome,
  type ToolBinaryDigests,
  type VerificationReceipt,
  verifyReceiptHmac,
} from "../receipt.ts";
import { sha256Digest } from "../text.ts";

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
  receipt: VerificationReceipt,
  secret: string | Uint8Array
) => {
  const direct = signReceiptHmac(receipt, secret);
  assert.deepStrictEqual(signReceiptHmac(secret)(receipt), direct);
  return direct;
};

const verifyBoth = (receipt: unknown, secret: string | Uint8Array) => {
  const direct = verifyReceiptHmac(receipt, secret);
  assert.deepStrictEqual(verifyReceiptHmac(secret)(receipt), direct);
  return direct;
};

export const genReceiptHmacCase = (t: Tape) => {
  const id = String(t.int(1, 50_000));
  const hash = (label: string) => sha256Digest(`${label}-${id}`);
  const tools: Required<ToolBinaryDigests> = {
    "proofseam-kcheck": hash("kcheck"),
    nanoda: hash("nanoda"),
    "con-leche": hash("con-leche"),
    lean: hash("lean"),
  };
  const provenance: Required<ReceiptProvenance> = {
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
    status: SurfaceStatus,
    evidence: string
  ): SurfaceClaim => ({ name, status, evidence });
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
        ...claim("a", "assumed", `${id}; ${referencePremiseTag(premises)}`),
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
      sha256: sha256Digest(`oleans-${id}`),
      metaRoots: [{ root: "Dep", sha256: sha256Digest(`dep-${id}`) }],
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
};

export const assertReceiptHmacCase = ({
  loose,
  sealed,
  provenance,
  tools,
  turn,
  id,
}: ReturnType<typeof genReceiptHmacCase>): void => {
  const other = sha256Digest(`other-${id}`);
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
    assert.strictEqual(receiptDigest(canonical), digest);
    assert.strictEqual(receiptDigest(shuffled), digest);
    const mac = createHmac("sha256", secret).update(digest);
    const hmacSha256 = `hmac-sha256:${mac.digest("hex")}`;
    assert.isTrue(S.is(HmacSha256Tag)(hmacSha256));
    const signed = { ...shuffled, hmacSha256 };
    assert.strictEqual(receiptDigest(signed), digest);
    for (const receipt of [shuffled, signed])
      assert.deepStrictEqual(signBoth(receipt, secret), Result.succeed(signed));
    const tagged = { ...canonical, hmacSha256 };
    for (const receipt of [signed, tagged])
      for (const key of [secret, Buffer.from(new TextEncoder().encode(secret))])
        assert.isTrue(Result.isSuccess(verifyBoth(receipt, key)));
    return tagged;
  };
  const refuses = (
    receipt: unknown,
    reason: ReceiptHmacError,
    key: string | Uint8Array = secret
  ) => assert.strictEqual(failureOf(verifyBoth(receipt, key)), reason);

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
  refuses({ ...signedConditioned, claims: compatible.claims }, "hmac-mismatch");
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
    ...alter<ReceiptProvenance>(provenance, {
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
        compatible.backend === "lean4" ? "independent-kernel" : "lean4",
      ],
      toolchain: ["other"],
      tcbLoc: [compatible.tcbLoc + 1],
      deBruijnBudgetLoc: [compatible.deBruijnBudgetLoc + 1],
      theoremCount: [compatible.theoremCount + 1],
      claims: [
        claims,
        ...Arr.map(
          alter<SurfaceClaim>(first, {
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
            ...alter<TheoremVacuityOutcome>(witnessed, {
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
    makeVerificationPolicy({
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
    assert.strictEqual(failureOf(signBoth(compatible, key)), "empty-hmac-key");
    refuses(signedLoose, "empty-hmac-key", key);
  }
};
