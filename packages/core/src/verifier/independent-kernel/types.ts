import type * as Context from "effect/Context";
import type * as Effect from "effect/Effect";
import type * as FS from "effect/FileSystem";
import type * as CPS from "effect/process/ChildProcessSpawner";
import type * as Scope from "effect/Scope";

import type * as C from "../../contract/index.ts";
import * as Q from "../nanoda-quorum.ts";

export const PERMITTED = new Set<string>(
  Q.NANODA_STRICT_AXIOM_CONFIG.permitted_axioms
);

type Report = typeof Q.NanodaReport.Type;

export type IndependentKernelBinaryKind =
  | "proofseam-kcheck"
  | "nanoda"
  | "con-leche"
  | "con-ron";

interface CheckerMeta {
  readonly kernelId: string;
  readonly kernelFamily: string;
  readonly toolchain?: string | undefined;
  readonly nominalLoc?: number | undefined;
}

export interface IndependentKernelBinaryChecker extends CheckerMeta {
  readonly kind: IndependentKernelBinaryKind;
  readonly command: string;
  readonly requireCompare?: boolean | undefined;
  readonly jobs?: number | undefined;
}

export interface IndependentKernelWasmChecker extends CheckerMeta {
  readonly kind: "wasm";
  readonly replay: (
    artifact: Q.LeanExportArtifact
  ) => Effect.Effect<C.QuorumCheckerVerdict, Q.CheckerUnavailable>;
}

export interface IndependentKernelRunnerInput<Req> {
  readonly request: Req;
  readonly artifact: Q.LeanExportArtifact;
  readonly compareArtifact?: Q.LeanExportArtifact | undefined;
  readonly exportPath: string;
  readonly comparePath?: string | undefined;
  readonly timeoutMs: number;
}

export interface IndependentKernelCustomChecker<Req, Err> extends CheckerMeta {
  readonly kind: "runner";
  readonly run: (
    input: IndependentKernelRunnerInput<Req>
  ) => Effect.Effect<Report, Err>;
}

export type IndependentKernelChecker<Req, Err> =
  | IndependentKernelBinaryChecker
  | IndependentKernelWasmChecker
  | IndependentKernelCustomChecker<Req, Err>;

export interface SleanPreFilterConfig {
  readonly command: string;
  readonly timeoutMs?: number | undefined;
}

export interface IndependentKernelOptions<Req, Err> {
  readonly checkers: ReadonlyArray<IndependentKernelChecker<Req, Err>>;
  readonly preFilter?: SleanPreFilterConfig | undefined;
  readonly leanExportCommand?: string | undefined;
  readonly exportDeclarations?: ReadonlyArray<string> | undefined;
  readonly compareArtifact?: Q.LeanExportArtifact | undefined;
  readonly compareExportPath?: string | undefined;
  readonly deBruijnBudgetLoc?: number | undefined;
  readonly checkerTimeoutMs?: number | undefined;
  readonly requireCompare?: boolean | undefined;
  readonly receiptHmacKey?: string | Uint8Array | undefined;
}

export type QuorumProcResult =
  | {
      readonly _tag: "exited";
      readonly code: number;
      readonly out: string;
      readonly err: string;
    }
  | { readonly _tag: "timeout" }
  | { readonly _tag: "mem-cap"; readonly detail: string }
  | { readonly _tag: "spawn-error"; readonly detail: string };

export type QuorumErrorCode =
  | "invalid-input"
  | "unexpected-axiom"
  | "spoofing"
  | "budget-exceeded"
  | "process-failed"
  | "timeout";

export interface QuorumStage<R, Err> {
  readonly report: R;
  readonly leanBin: string;
  readonly run: (
    lbl: string,
    cmd: string,
    args: ReadonlyArray<string>
  ) => Effect.Effect<{ readonly out: string; readonly err: string }, Err>;
  readonly runRaw: (
    d: string,
    cmd: string,
    args: ReadonlyArray<string>,
    env: Readonly<Record<string, string>>,
    ms: number
  ) => Effect.Effect<QuorumProcResult>;
}

export interface BaseCfg {
  readonly expectedAxioms?: ReadonlyArray<string> | undefined;
  readonly timeoutMs?: number | undefined;
}

export interface QuorumHost<
  Cfg extends BaseCfg,
  Req extends { readonly moduleName: string },
  R extends C.VerificationReceipt,
  Rep extends { readonly receipt: R },
  Err,
  Id,
  Svc,
> {
  readonly service: Context.Service<Id, Svc>;
  readonly toolchain: string;
  readonly defaultThreads: number;
  readonly makeError: (m: string, code: QuorumErrorCode, msg: string) => Err;
  readonly retagError: (err: Err) => Err;
  readonly withReceipt: (report: Rep, receipt: C.VerificationReceipt) => Rep;
  readonly makeService: (
    audit: (req: Req) => Effect.Effect<Rep, Err>,
    verify: (req: Req) => Effect.Effect<R, Err>
  ) => Svc;
  readonly prepare: (
    cfg: Cfg
  ) => Effect.Effect<
    (
      req: Req,
      strict: boolean,
      onStage: (s: QuorumStage<Rep, Err>) => Effect.Effect<Rep, Err>
    ) => Effect.Effect<Rep, Err>,
    never,
    CPS.ChildProcessSpawner | FS.FileSystem | Scope.Scope
  >;
}

export interface ExecOut {
  readonly report: Report;
  readonly compareMatched: boolean;
  readonly detail: string;
}

export const canCompare = (ch: { readonly kind: string }) =>
  ch.kind === "con-leche" || ch.kind === "con-ron";
