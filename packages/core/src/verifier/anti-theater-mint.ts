import { Buffer } from "node:buffer";
import { createHmac, randomBytes, timingSafeEqual } from "node:crypto";
import { lstatSync, readdirSync } from "node:fs";
import { join, resolve } from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  decodeStrictUtf8,
  readUnlinkedBytes,
  unlinkedPath,
} from "../strict-utf8.ts";
import {
  type AntiTheaterCandidate,
  assembleAntiTheaterCandidate,
} from "./anti-theater-evidence.ts";
import {
  assayGatePassed,
  ModuleAssayReport,
  runModuleDefinitionHoleGate,
  selectModuleEmitterTargets,
} from "./assay-gate.ts";
import { runReplayedLeanAudit } from "./index.ts";
import { choiceTargetError } from "./lean-audit.ts";
import { makeLeanDriverCache } from "./sandbox.ts";
import {
  CONST_RE,
  fail,
  type LeanDriverCache,
  mkErr,
  toErr,
  type VerifierError,
  type VerifyRequest,
} from "./types.ts";

const MintBody = {
  schemaVersion: S.Literal("anti-theater-mint/1"),
  moduleName: C.WellFormedString,
  target: C.WellFormedString,
  theorem: C.WellFormedString,
  entry: C.WellFormedString,
  seed: S.Int,
  specHash: C.Sha256Digest,
  policyDigest: C.Sha256Digest,
  nodes: S.Array(C.WellFormedString),
  assay: ModuleAssayReport,
  receipt: C.AntiTheaterReceipt,
};
const MintPayload = S.Struct(MintBody);
export const MintedAntiTheaterReceipt = S.Struct({
  ...MintBody,
  seal: C.HmacSha256Tag,
});
export type MintedAntiTheaterReceipt = typeof MintedAntiTheaterReceipt.Type;

const MINT_DRIVERS = makeLeanDriverCache();
const MINT_KEY = randomBytes(32);
const encodePayload = S.encodeSync(S.fromJsonString(MintPayload));
const decodeJson = S.decodeUnknownSync(S.fromJsonString(S.Json));
const decodeMint = S.decodeUnknownResult(MintedAntiTheaterReceipt);

const sealOf = (body: typeof MintPayload.Type): C.HmacSha256Tag =>
  `hmac-sha256:${createHmac("sha256", MINT_KEY)
    .update(C.canonicalJson(decodeJson(encodePayload(body))))
    .digest("hex")}`;

export interface AntiTheaterMintInput {
  readonly projectDir: string;
  readonly moduleName: string;
  readonly specHash: VerifyRequest["specHash"];
  readonly target: string;
  readonly theorem: string;
  readonly entry: string;
  readonly seed: number;
  readonly artifactPath: string;
  readonly samples?: number | undefined;
  readonly timeoutMs?: number | undefined;
  readonly driverCache?: LeanDriverCache | undefined;
}

export interface AntiTheaterMintResult {
  readonly verdict: C.AntiTheaterVerdict;
  readonly candidate: AntiTheaterCandidate;
  readonly emitters: ReadonlyArray<string>;
  readonly minted: MintedAntiTheaterReceipt | undefined;
}

const withHostServices = <A, E>(
  effect: Effect.Effect<A, E, NodeServices.NodeServices>
): Effect.Effect<A, E> =>
  Effect.scoped(
    Effect.gen(function* () {
      const host = yield* Layer.build(NodeServices.layer);
      return yield* Effect.provideContext(effect, host);
    })
  );

const readArtifactBytes = (path: string): Uint8Array => {
  const absolute = unlinkedPath(path);
  if (!lstatSync(absolute).isDirectory()) return readUnlinkedBytes(absolute);
  const parts = Arr.sort(readdirSync(absolute), Order.String);
  if (
    parts.length === 0 ||
    Arr.some(parts, (name) => !/^part-\d+\.(?:jsonl|ndjson)$/u.test(name))
  )
    fail({ msg: `Invalid artifact directory: ${path}` });
  return Buffer.concat(
    Arr.map(parts, (name) => readUnlinkedBytes(join(absolute, name)))
  );
};

export const readArtifactDigest = (path: string): C.Sha256Digest => {
  const bytes = readArtifactBytes(path);
  if (
    bytes.length === 0 ||
    Result.isFailure(Result.try(() => decodeStrictUtf8(bytes)))
  )
    fail({ msg: `Artifact is empty or not UTF-8: ${path}` });
  return C.sha256Digest(bytes);
};

export const mintAntiTheaterReceipt = (
  input: AntiTheaterMintInput
): Effect.Effect<AntiTheaterMintResult, VerifierError> =>
  withHostServices(
    Effect.gen(function* () {
      const { moduleName, target, theorem, entry, seed, specHash } = input;
      if (specHash === "unpinned")
        return yield* mkErr({
          m: moduleName,
          msg: "Minting requires a pinned spec hash",
          code: "invalid-input",
        });
      const projectDir = resolve(input.projectDir);
      const digest = yield* Effect.try({
        try: () => {
          for (const name of [target, theorem, entry])
            if (!CONST_RE.test(name))
              fail({ msg: `Invalid declaration name: ${name}` });
          return readArtifactDigest(resolve(input.artifactPath));
        },
        catch: toErr(moduleName),
      });
      const config = {
        projectDir,
        workspaceDir: projectDir,
        sandboxMode: "strict",
        timeoutMs: input.timeoutMs,
        driverCache: input.driverCache ?? MINT_DRIVERS,
      } as const;
      const request = {
        moduleName,
        specHash,
        sourcePath: `${Str.replaceAll(".", "/")(moduleName)}.lean`,
      };
      const [{ audit, replay }, assayResult] = yield* Effect.all(
        [
          runReplayedLeanAudit({
            config,
            request,
          }),
          Effect.result(
            runModuleDefinitionHoleGate({
              config,
              request,
              targets: [target],
              samples: input.samples,
              emission: { entry, seed, artifactDigest: digest },
            })
          ),
        ],
        { concurrency: 2 }
      );
      const choiceError = choiceTargetError({
        audit,
        moduleName,
        targets: [target, entry],
      });
      if (choiceError !== undefined) return yield* choiceError;
      const assay = yield* Effect.fromResult(assayResult);
      const candidate = assembleAntiTheaterCandidate({
        audit,
        replay,
        assay,
        target,
        theorem,
        entry,
      });
      const verdict = C.acceptAntiTheaterReceipt(candidate.receipt);
      const { policy } = audit.receipt;
      if (policy === undefined)
        return yield* mkErr({
          m: moduleName,
          msg: "Kernel audit records no verification policy",
          code: "process-failed",
        });
      const emitters = selectModuleEmitterTargets({ audit, moduleName });
      if (!verdict.accepted)
        return { verdict, candidate, emitters, minted: undefined };
      const body: typeof MintPayload.Type = {
        schemaVersion: "anti-theater-mint/1",
        moduleName,
        target,
        theorem,
        entry,
        seed,
        specHash,
        policyDigest: policy.policyDigest,
        nodes: candidate.nodes,
        assay,
        receipt: candidate.receipt,
      };
      return {
        verdict,
        candidate,
        emitters,
        minted: { ...body, seal: sealOf(body) },
      };
    })
  );

export const verifyMintedAntiTheaterReceipt = (
  value: unknown
): Result.Result<MintedAntiTheaterReceipt, string> => {
  const decoded = decodeMint(value, { onExcessProperty: "error" });
  if (Result.isFailure(decoded))
    return Result.fail(`malformed mint: ${decoded.failure.message}`);
  const { seal, ...body } = decoded.success;
  if (!timingSafeEqual(Buffer.from(seal), Buffer.from(sealOf(body))))
    return Result.fail("seal was not minted by this verifier process");
  const verdict = C.acceptAntiTheaterReceipt(body.receipt);
  if (!verdict.accepted)
    return Result.fail(
      Arr.join(
        Arr.map(verdict.refusals, (r) => `${r.check}: ${r.reason}`),
        "; "
      )
    );
  return assayGatePassed(body.assay.reports)
    ? Result.succeed(decoded.success)
    : Result.fail("Assay reports do not pass");
};
