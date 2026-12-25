import { createHmac } from "node:crypto";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as IK from "@proofseam/core/verifier/independent-kernel";
import * as Arr from "effect/Array";
import * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { referenceDigest } from "../contract/receipt-reference.ts";

const SECRET = "independent-kernel-secret";
const EXPORT = `{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"t"}}
{"il":1,"succ":0}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"thm":{"all":[1],"levelParams":[],"name":1,"type":1,"value":0}}
`;

const tagOf = (receipt: C.VerificationReceipt, secret: string) =>
  `hmac-sha256:${createHmac("sha256", secret).update(referenceDigest(receipt)).digest("hex")}`;

const base: C.VerificationReceipt = {
  moduleName: "Mod",
  specHash: C.sha256Digest("spec"),
  backend: "lean4",
  toolchain: "tc",
  tcbLoc: 10,
  deBruijnBudgetLoc: 2_200,
  theoremCount: 1,
  claims: [{ name: "t", status: "proven", evidence: "kernel" }],
  mode: "strict",
};
const PARENTS = {
  valid: { ...base, hmacSha256: tagOf(base, SECRET) },
  missing: base,
  foreignKey: { ...base, hmacSha256: tagOf(base, `${SECRET}-x`) },
  tampered: { ...base, tcbLoc: 11, hmacSha256: tagOf(base, SECRET) },
  malformed: { ...base, hmacSha256: "hmac-sha256:00" },
} as const satisfies Record<string, C.VerificationReceipt>;
const PARENT_KEYS = [
  "valid",
  "missing",
  "foreignKey",
  "tampered",
  "malformed",
] as const satisfies ReadonlyArray<keyof typeof PARENTS>;
const KEYS = {
  none: undefined,
  text: SECRET,
  bytes: new TextEncoder().encode(SECRET),
  empty: "",
  blank: " \t",
} as const;
const KEY_MODES = ["none", "text", "bytes", "empty", "blank"] as const;
const KEYED_REFUSAL = {
  valid: undefined,
  missing: "missing-hmac",
  foreignKey: "hmac-mismatch",
  tampered: "hmac-mismatch",
  malformed: "invalid-receipt",
} as const;

class HostError extends S.TaggedError<
  HostError,
  { readonly brand: unique symbol }
>()("HostError", { code: S.String, message: S.String }) {}
interface Report {
  readonly receipt: C.VerificationReceipt;
}
interface Request {
  readonly moduleName: string;
}
interface Backend {
  readonly audit: (req: Request) => Effect.Effect<Report, HostError>;
  readonly verify: (
    req: Request
  ) => Effect.Effect<C.VerificationReceipt, HostError>;
}
class TestBackend extends Context.Service<TestBackend, Backend>()(
  "@proofseam/core/test/verifier/independent-kernel-receipt.mbt.test/TestBackend"
) {}

const layerFor = (parent: C.VerificationReceipt) =>
  IK.createIndependentKernelVerifierLayer<
    { readonly timeoutMs?: number },
    Request,
    C.VerificationReceipt,
    Report,
    HostError,
    TestBackend,
    Backend
  >({
    service: TestBackend,
    toolchain: "tc",
    defaultThreads: 1,
    makeError: (_, code, message) => HostError.make({ code, message }),
    retagError: (e) => e,
    withReceipt: (report, receipt) => ({ ...report, receipt }),
    makeService: (audit, verify) => ({ audit, verify }),
    prepare: () =>
      Effect.succeed((_req, _strict, onStage) =>
        onStage({
          report: { receipt: parent },
          leanBin: process.execPath,
          run: () => Effect.succeed({ out: EXPORT, err: "" }),
          runRaw: () =>
            Effect.succeed({ _tag: "spawn-error", detail: "unused" }),
        })
      ),
  });
const checker = (kernelId: string) => ({
  kind: "wasm" as const,
  kernelId,
  kernelFamily: kernelId,
  replay: () => Effect.succeed("accept" as const),
});

it.effect(
  "derives the quorum receipt from an authenticated parent and never copies its tag",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          kind: PARENT_KEYS,
          mode: KEY_MODES,
          strict: [false, true] as const,
        },
        prop: ({ kind, mode, strict }) =>
          Effect.gen(function* () {
            const label = `${kind} ${mode}`;
            const secret = KEYS[mode];
            const parent = PARENTS[kind];
            const program = Effect.flatMap(TestBackend, (backend) =>
              strict
                ? backend.verify({ moduleName: "Mod" })
                : Effect.map(
                    backend.audit({ moduleName: "Mod" }),
                    (r) => r.receipt
                  )
            );
            const out = yield* program.pipe(
              Effect.provide(
                layerFor(parent)({
                  checkers: [checker("a"), checker("b")],
                  leanExportCommand: process.execPath,
                  ...(secret === undefined ? {} : { receiptHmacKey: secret }),
                })
              ),
              Effect.result
            );
            if (mode === "empty" || mode === "blank") {
              assert.isTrue(Result.isFailure(out), label);
              if (Result.isFailure(out))
                assert.strictEqual(out.failure.code, "invalid-input", label);
              return;
            }
            const refusal = mode === "none" ? undefined : KEYED_REFUSAL[kind];
            if (refusal !== undefined) {
              assert.isTrue(Result.isFailure(out), label);
              if (Result.isFailure(out)) {
                assert.strictEqual(out.failure.code, "spoofing", label);
                assert.include(out.failure.message, refusal, label);
              }
              return;
            }
            assert.isTrue(Result.isSuccess(out), JSON.stringify(out));
            if (Result.isFailure(out)) return;
            const { hmacSha256, ...payload } = out.success;
            const evidence = Arr.map(payload.claims, (c) => c.evidence);
            assert.lengthOf(evidence, 1);
            assert.isTrue(
              Str.startsWith("kernel; quorum=proven(a,b);")(evidence[0] ?? "")
            );
            const { hmacSha256: _, ...unsigned } = parent;
            const expected: C.VerificationReceipt = {
              ...unsigned,
              claims: [],
              backend: "independent-kernel",
              deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
              mode: strict ? "strict" : "diagnostic",
            };
            assert.deepStrictEqual({ ...payload, claims: [] }, expected);
            assert.strictEqual(
              hmacSha256,
              mode === "none" ? undefined : tagOf(payload, SECRET),
              label
            );
            assert.strictEqual("hmacSha256" in out.success, mode !== "none");
          }),
      });
      assert.strictEqual(verdict.runs, 50);
    }).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

const POLICY_BUDGETS = [10, 1_500, 2_200] as const;

it.effect(
  "rebinds the parent policy to the budget the quorum enforced",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { budget: POLICY_BUDGETS, sandbox: ["strict", "auto"] as const },
        prop: ({ budget, sandbox }) =>
          Effect.gen(function* () {
            const policy = C.makeVerificationPolicy({
              ...C.DEFAULT_VERIFICATION_POLICY,
              sandboxMode: sandbox,
            });
            const receipt = yield* Effect.flatMap(TestBackend, (backend) =>
              backend.verify({ moduleName: "Mod" })
            ).pipe(
              Effect.provide(
                layerFor({ ...base, policy })({
                  checkers: [checker("a"), checker("b")],
                  leanExportCommand: process.execPath,
                  deBruijnBudgetLoc: budget,
                })
              )
            );
            assert.strictEqual(receipt.deBruijnBudgetLoc, budget);
            assert.deepStrictEqual(
              receipt.policy,
              C.makeVerificationPolicy({ ...policy, maxTcbLoc: budget })
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
