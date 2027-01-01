import * as Arr from "effect/Array";

import { canonicalJson } from "./receipt.ts";
import {
  type DisjointAccountPair,
  type FormalRefinementTransition,
  type ProofPreconditionObligation,
  type RefinementPreconditionFinding,
  type RefinementPreconditionKind,
  type RefinementPreconditionSource,
  type RefinementPreconditionViolationCode,
  refinementSchemaOps,
  type RefinementTargetKind,
} from "./refinement-precondition-schema.ts";
import { digestOf, type Sha256Digest as H, kit } from "./text.ts";

const { sortStrings, canonicalPairs } = refinementSchemaOps;

export interface DischargeShape {
  readonly obligationId: string;
  readonly kind: RefinementPreconditionKind;
  readonly status: string;
  readonly unconditional: boolean;
  readonly checkedAtEntrypoint: boolean;
  readonly dischargedChecks: ReadonlyArray<string>;
  readonly verifiedAccounts?: ReadonlyArray<string> | undefined;
  readonly verifiedDisjointPairs?:
    | ReadonlyArray<DisjointAccountPair>
    | undefined;
  readonly verifiedPdaSeeds?: ReadonlyArray<string> | undefined;
  readonly verifiedProgramId?: string | undefined;
  readonly guardSymbol?: string | undefined;
  readonly sourcePath?: string | undefined;
  readonly evidenceDigest?: H | undefined;
}

export interface EntrypointShape {
  readonly entrypoint: string;
  readonly transition: string;
  readonly target: RefinementTargetKind;
  readonly sourcePath?: string | undefined;
  readonly symbol?: string | undefined;
  readonly discharges: ReadonlyArray<DischargeShape>;
}

const canonicalObligationExtras = (ob: ProofPreconditionObligation) => ({
  ...(ob.accounts === undefined ? {} : { accounts: sortStrings(ob.accounts) }),
  ...(ob.disjointPairs === undefined
    ? {}
    : { disjointPairs: canonicalPairs(ob.disjointPairs) }),
  ...(ob.pdaSeeds === undefined ? {} : { pdaSeeds: [...ob.pdaSeeds] }),
  ...(ob.programId === undefined ? {} : { programId: ob.programId }),
  ...(ob.statementDigest === undefined
    ? {}
    : { statementDigest: ob.statementDigest }),
});

const canonicalDischargeExtras = (d: DischargeShape) => ({
  ...(d.verifiedAccounts === undefined
    ? {}
    : { verifiedAccounts: sortStrings(d.verifiedAccounts) }),
  ...(d.verifiedDisjointPairs === undefined
    ? {}
    : { verifiedDisjointPairs: canonicalPairs(d.verifiedDisjointPairs) }),
  ...(d.verifiedPdaSeeds === undefined
    ? {}
    : { verifiedPdaSeeds: [...d.verifiedPdaSeeds] }),
  ...(d.verifiedProgramId === undefined
    ? {}
    : { verifiedProgramId: d.verifiedProgramId }),
  ...(d.guardSymbol === undefined ? {} : { guardSymbol: d.guardSymbol }),
  ...(d.sourcePath === undefined ? {} : { sourcePath: d.sourcePath }),
  ...(d.evidenceDigest === undefined
    ? {}
    : { evidenceDigest: d.evidenceDigest }),
});

const canonicalTransition = (
  t: FormalRefinementTransition,
  canonOb: (ob: ProofPreconditionObligation) => { readonly id: string }
) => ({
  transition: t.transition,
  theorem: t.theorem,
  ...(t.moduleName === undefined ? {} : { moduleName: t.moduleName }),
  ...(t.statementHash === undefined ? {} : { statementHash: t.statementHash }),
  preconditions: kit.sortBy(Arr.map(t.preconditions, canonOb), (o) =>
    canonicalJson([o.id, canonicalJson(o)])
  ),
});

const computeInputDigest = (args: {
  readonly schemaVersion: string;
  readonly seamId: string;
  readonly transitions: ReadonlyArray<FormalRefinementTransition>;
  readonly entrypoints: ReadonlyArray<EntrypointShape>;
  readonly canonOb: (ob: ProofPreconditionObligation) => {
    readonly id: string;
  };
  readonly canonEp: (ep: EntrypointShape) => { readonly entrypoint: string };
}): H =>
  digestOf("refinement-precondition-input/1", [
    canonicalJson({
      schemaVersion: args.schemaVersion,
      seamId: args.seamId,
      transitions: kit.sortBy(
        Arr.map(args.transitions, (t) => canonicalTransition(t, args.canonOb)),
        (t) => canonicalJson([t.transition, canonicalJson(t)])
      ),
      entrypoints: kit.sortBy(
        Arr.map(args.entrypoints, args.canonEp),
        (ep) => canonicalJson([ep.entrypoint, canonicalJson(ep)])
      ),
    }),
  ]);

const computeSourcesDigest = (
  sources: ReadonlyArray<RefinementPreconditionSource>,
  digestContent: (content: string) => H
): H =>
  digestOf(
    "refinement-precondition-sources/1",
    Arr.map(
      kit.sortBy(sources, (s) =>
        canonicalJson([
          s.path,
          s.content === null ? null : digestContent(s.content),
        ])
      ),
      (s) => [s.path, s.content === null ? null : digestContent(s.content)]
    )
  );

const collectSourcePaths = (
  entrypoints: ReadonlyArray<EntrypointShape>
): ReadonlyArray<string> =>
  sortStrings(
    Arr.dedupe(
      Arr.flatMap(entrypoints, (ep) => [
        ...(ep.sourcePath === undefined ? [] : [ep.sourcePath]),
        ...Arr.flatMap(ep.discharges, (d) =>
          d.sourcePath === undefined ? [] : [d.sourcePath]
        ),
      ])
    )
  );

const pushSrcFail = (args: {
  readonly violations: Array<RefinementPreconditionFinding>;
  readonly ep: EntrypointShape;
  readonly code: RefinementPreconditionViolationCode;
  readonly obligationId: string;
  readonly message: string;
  readonly kind?: RefinementPreconditionKind;
}): void => {
  args.violations.push({
    code: args.code,
    transition: args.ep.transition,
    entrypoint: args.ep.entrypoint,
    obligationId: args.obligationId,
    ...(args.kind === undefined ? {} : { kind: args.kind }),
    message: args.message,
  });
};

const makeSourceVerifier = (
  sources: ReadonlyArray<RefinementPreconditionSource>,
  contains: (
    content: string,
    symbol: string,
    target: RefinementTargetKind
  ) => boolean,
  violations: Array<RefinementPreconditionFinding>
) => {
  const sourceMap = new Map(
    Arr.map(sources, (s) => [s.path, s.content] as const)
  );
  return {
    epPath: (ep: EntrypointShape, sourcePath: string) => {
      const content = sourceMap.get(sourcePath) ?? null;
      if (content === null)
        pushSrcFail({
          violations,
          ep,
          code: "unresolved-source",
          obligationId: "<entrypoint>",
          message: `Entrypoint source ${sourcePath} is missing or unreadable`,
        });
      else if (
        ep.symbol !== undefined &&
        !contains(content, ep.symbol, ep.target)
      )
        pushSrcFail({
          violations,
          ep,
          code: "unwired-guard-symbol",
          obligationId: "<entrypoint>",
          message: `Entrypoint symbol ${ep.symbol} is not present in ${sourcePath}`,
        });
    },
    epNoPath: (ep: EntrypointShape, symbol: string) =>
      pushSrcFail({
        violations,
        ep,
        code: "unresolved-source",
        obligationId: "<entrypoint>",
        message: `Entrypoint symbol ${symbol} has no sourcePath to verify`,
      }),
    dPath: (ep: EntrypointShape, d: DischargeShape, sourcePath: string) => {
      const content = sourceMap.get(sourcePath) ?? null;
      if (content === null) {
        pushSrcFail({
          violations,
          ep,
          code: "unresolved-source",
          obligationId: d.obligationId,
          kind: d.kind,
          message: `Discharge source ${sourcePath} is missing or unreadable`,
        });
        return;
      }
      if (
        d.guardSymbol !== undefined &&
        !contains(content, d.guardSymbol, ep.target)
      )
        pushSrcFail({
          violations,
          ep,
          code: "unwired-guard-symbol",
          obligationId: d.obligationId,
          kind: d.kind,
          message: `Guard symbol ${d.guardSymbol} is not present in ${sourcePath}`,
        });
    },
    dNoPath: (ep: EntrypointShape, d: DischargeShape, guardSymbol: string) =>
      pushSrcFail({
        violations,
        ep,
        code: "unresolved-source",
        obligationId: d.obligationId,
        kind: d.kind,
        message: `Guard symbol ${guardSymbol} has no sourcePath to verify`,
      }),
    dFallback: (
      ep: EntrypointShape,
      d: DischargeShape,
      sp: string,
      guardSymbol: string
    ) => {
      const content = sourceMap.get(sp) ?? null;
      if (content !== null && !contains(content, guardSymbol, ep.target))
        pushSrcFail({
          violations,
          ep,
          code: "unwired-guard-symbol",
          obligationId: d.obligationId,
          kind: d.kind,
          message: `Guard symbol ${guardSymbol} is not present in ${sp}`,
        });
    },
  };
};

const sortTransitions = (
  transitions: ReadonlyArray<FormalRefinementTransition>,
  canonOb: (ob: ProofPreconditionObligation) => { readonly id: string }
) =>
  kit.sortBy(transitions, (t) =>
    canonicalJson([
      t.transition,
      canonicalJson(canonicalTransition(t, canonOb)),
    ])
  );

const sortObligations = (
  obs: ReadonlyArray<ProofPreconditionObligation>,
  canonOb: (ob: ProofPreconditionObligation) => { readonly id: string }
) =>
  kit.sortBy(obs, (ob) => canonicalJson([ob.id, canonicalJson(canonOb(ob))]));

const sortEntrypoints = <T extends EntrypointShape>(
  eps: ReadonlyArray<T>,
  canonEp: (ep: T) => { readonly entrypoint: string }
) =>
  kit.sortBy(eps, (ep) =>
    canonicalJson([ep.entrypoint, canonicalJson(canonEp(ep))])
  );

export const refinementSourceOps = {
  sortTransitions,
  sortObligations,
  sortEntrypoints,
  canonicalObligationExtras,
  canonicalDischargeExtras,
  canonicalTransition,
  computeInputDigest,
  computeSourcesDigest,
  collectSourcePaths,
  makeSourceVerifier,
};
