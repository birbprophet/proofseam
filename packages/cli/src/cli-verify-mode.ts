import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";
import type { VerifyDepInput } from "./verify-deps.ts";

export interface VerifyModeFlags {
  readonly source: O.Option<string>;
  readonly sandbox: O.Option<string>;
  readonly baseReceipt: O.Option<string>;
  readonly baseStatements: O.Option<string>;
  readonly closureDigest: O.Option<string>;
  readonly patchDigest: O.Option<string>;
  readonly antiTheater: O.Option<string>;
  readonly show: boolean;
  readonly allowEmpty: boolean;
  readonly theorem: ReadonlyArray<string>;
  readonly forbidDecl: ReadonlyArray<string>;
  readonly deps: VerifyDepInput;
  readonly assay: ReadonlyArray<string>;
  readonly checkEmitters: boolean;
  readonly assaySamples: O.Option<string>;
}

export type VerifyMode =
  | { readonly _tag: "Standard" }
  | { readonly _tag: "Show"; readonly theorems: ReadonlyArray<string> }
  | {
      readonly _tag: "Assay";
      readonly assayTargets: ReadonlyArray<string>;
      readonly checkEmitters: boolean;
      readonly samples: number | undefined;
    }
  | {
      readonly _tag: "ImmutabilityDiff";
      readonly baseReceiptPath: string;
      readonly baseStatementsPath: string | undefined;
      readonly closureDigest: string | undefined;
      readonly patchDigest: string | undefined;
    }
  | { readonly _tag: "AntiTheater"; readonly bindingPath: string };

export const finishVerifyMode = (input: {
  readonly show: boolean;
  readonly assayRequested: boolean;
  readonly assayTargets: ReadonlyArray<string>;
  readonly checkEmitters: boolean;
  readonly samples: number | undefined;
  readonly theorems: ReadonlyArray<string>;
  readonly baseReceiptPath: string | undefined;
  readonly baseStatementsPath: string | undefined;
  readonly closureDigest: string | undefined;
  readonly patchDigest: string | undefined;
}): VerifyMode => {
  if (input.show) return { _tag: "Show", theorems: input.theorems };
  if (input.assayRequested)
    return {
      _tag: "Assay",
      assayTargets: input.assayTargets,
      checkEmitters: input.checkEmitters,
      samples: input.samples,
    };
  return input.baseReceiptPath === undefined
    ? { _tag: "Standard" }
    : {
        _tag: "ImmutabilityDiff",
        baseReceiptPath: input.baseReceiptPath,
        baseStatementsPath: input.baseStatementsPath,
        closureDigest: input.closureDigest,
        patchDigest: input.patchDigest,
      };
};

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });

export const parseNameList = ({
  flag,
  raw,
}: {
  readonly flag: string;
  readonly raw: ReadonlyArray<string>;
}) =>
  E.try({
    try: () => {
      const out: Array<string> = [];
      for (const item of raw)
        for (const p of T.split(",")(item)) {
          const n = T.trim(p);
          if (n === "") throw cf("usage", `Empty name in ${flag}`);
          out.push(n);
        }
      return out;
    },
    catch: (e) =>
      S.is(Sh.ProofseamCliError)(e) ? e : cf("usage", `Invalid ${flag}`),
  });

export const parseAssaySamples = (raw: string | undefined) =>
  E.try({
    try: () => {
      if (raw === undefined) return undefined;
      if (!/^\d+$/u.test(raw))
        throw cf("usage", `Invalid --assay-samples: ${raw}`);
      const n = Number(raw);
      if (!Number.isSafeInteger(n) || n < 1 || n > 100_000)
        throw cf("usage", `Out-of-range --assay-samples: ${raw}`);
      return n;
    },
    catch: (e) =>
      S.is(Sh.ProofseamCliError)(e)
        ? e
        : cf("usage", "Invalid --assay-samples"),
  });

const mintConflict = (cfg: VerifyModeFlags): string | undefined => {
  const { deps } = cfg;
  const taken: ReadonlyArray<readonly [string, boolean]> = [
    ["--show", cfg.show],
    ["--allow-empty", cfg.allowEmpty],
    ["--assay", cfg.assay.length > 0],
    ["--check-emitters", cfg.checkEmitters],
    ["--assay-samples", O.isSome(cfg.assaySamples)],
    ["--base-receipt", O.isSome(cfg.baseReceipt)],
    ["--source", O.isSome(cfg.source)],
    ["--sandbox", O.isSome(cfg.sandbox)],
    ["--forbid-decl", cfg.forbidDecl.length > 0],
    ["--lean-path", deps.leanPath.length > 0],
    ["--lean-dep", deps.leanDep.length > 0],
    ["--lean-meta-dep", deps.leanMetaDep.length > 0],
    ["--olean-dir", O.isSome(deps.oleanDir)],
    ["--reuse-oleans", deps.reuseOleans],
    ["--max-tcb-loc", O.isSome(deps.maxTcbLoc)],
  ];
  return A.findFirst(taken, ([, used]) => used).pipe(
    O.map(([flag]) => flag),
    O.getOrUndefined
  );
};

export const parseVerifyMode = (
  cfg: VerifyModeFlags
): E.Effect<VerifyMode, Sh.ProofseamCliError> =>
  E.gen(function* () {
    const g = O.getOrUndefined;
    if (cfg.show && cfg.allowEmpty)
      return yield* cf("usage", "--allow-empty cannot be combined with --show");
    if (!cfg.show && cfg.theorem.length > 0)
      return yield* cf("usage", "--theorem requires --show");
    const assayTargets = yield* parseNameList({
      flag: "--assay",
      raw: cfg.assay,
    });
    const samples = yield* parseAssaySamples(g(cfg.assaySamples));
    const assayRequested = assayTargets.length > 0 || cfg.checkEmitters;
    if (cfg.show && (assayRequested || samples !== undefined))
      return yield* cf(
        "usage",
        "--show cannot be combined with --assay, --check-emitters, or --assay-samples"
      );
    if (samples !== undefined && !assayRequested)
      return yield* cf(
        "usage",
        "--assay-samples requires --assay or --check-emitters"
      );
    const baseReceiptPath = g(cfg.baseReceipt);
    const baseStatementsPath = g(cfg.baseStatements);
    const closureDigest = g(cfg.closureDigest);
    const patchDigest = g(cfg.patchDigest);
    if (
      cfg.show &&
      (baseReceiptPath !== undefined ||
        baseStatementsPath !== undefined ||
        closureDigest !== undefined ||
        patchDigest !== undefined)
    )
      return yield* cf(
        "usage",
        "--show cannot be combined with --base-receipt, --base-statements, --closure-digest, or --patch-digest"
      );
    if (assayRequested && baseReceiptPath !== undefined)
      return yield* cf(
        "usage",
        "--base-receipt cannot be combined with --assay or --check-emitters"
      );
    if (
      baseReceiptPath === undefined &&
      (baseStatementsPath !== undefined ||
        closureDigest !== undefined ||
        patchDigest !== undefined)
    )
      return yield* cf(
        "usage",
        "--base-statements, --closure-digest, and --patch-digest require --base-receipt"
      );
    const bindingPath = g(cfg.antiTheater);
    if (bindingPath !== undefined) {
      const conflict = mintConflict(cfg);
      return conflict === undefined
        ? { _tag: "AntiTheater", bindingPath }
        : yield* cf(
            "usage",
            `--anti-theater cannot be combined with ${conflict}`
          );
    }
    const theorems = cfg.show
      ? yield* parseNameList({ flag: "--theorem", raw: cfg.theorem })
      : [];
    return finishVerifyMode({
      show: cfg.show,
      assayRequested,
      assayTargets,
      checkEmitters: cfg.checkEmitters,
      samples,
      theorems,
      baseReceiptPath,
      baseStatementsPath,
      closureDigest,
      patchDigest,
    });
  });
