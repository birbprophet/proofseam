import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { matchesSourceGlob, SourceGlobs } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  GovernedModule,
  Sha256Digest as H,
  kit,
  Nat,
  WellFormedString as NE,
  Pos,
  strict,
  WellFormedText as Txt,
} from "./text.ts";

export const ZERO_MAGIC_CONSTANT_SCHEMA_VERSION =
  "zero-magic-constant/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B } = S;

const GLOB = /[*?[\]{}!#]/u;
const IDENT_ROOT_RE = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;

const isNormalizedRepoFile = (p: string): boolean =>
  !Str.startsWith("/")(p) &&
  !Str.includes("\\")(p) &&
  !Str.includes("\0")(p) &&
  !/^[A-Za-z]:/u.test(p) &&
  !GLOB.test(p) &&
  Arr.every(
    Str.split("/")(p),
    (part) => part !== "" && part !== "." && part !== ".."
  );

const RepoFile = NE.check(
  S.makeFilter(
    (p: string) =>
      isNormalizedRepoFile(p) || "path must be a normalized repo file"
  )
);

const IdentRoot = NE.check(
  S.makeFilter(
    (name: string) =>
      IDENT_ROOT_RE.test(name) || "root must be a valid identifier"
  )
);

export const ZeroMagicConstantLanguage = Lit([
  "typescript",
  "javascript",
  "rust",
]);
export type ZeroMagicConstantLanguage = typeof ZeroMagicConstantLanguage.Type;

export const TrivialMathIdentity = Lit(["0", "1", "2", "-1"]);
export type TrivialMathIdentity = typeof TrivialMathIdentity.Type;

export const DEFAULT_TRIVIAL_IDENTITIES: ReadonlyArray<TrivialMathIdentity> = [
  "0",
  "1",
  "2",
  "-1",
];

export const DEFAULT_GOVERNED_CONFIG_ROOTS: ReadonlyArray<string> = [
  "cfg",
  "config",
  "feeConfig",
  "fee_config",
  "governed",
  "governedConfig",
  "governed_config",
  "marketConfig",
  "market_config",
  "params",
  "policy",
  "poolConfig",
  "pool_config",
  "protocolConfig",
  "protocol_config",
  "riskConfig",
  "riskParams",
  "risk_config",
  "risk_params",
  "vaultConfig",
  "vault_config",
];

export const DEFAULT_LIVE_STATE_ROOTS: ReadonlyArray<string> = [
  "Clock",
  "Rent",
  "account",
  "chainState",
  "chain_state",
  "clock",
  "liveState",
  "live_state",
  "market",
  "mint",
  "oracle",
  "pool",
  "rent",
  "reserve",
  "state",
  "sysvar",
  "vault",
];

export const DEFAULT_LIVE_STATE_CALLS: ReadonlyArray<string> = [
  "Clock::get",
  "EpochSchedule::get",
  "Mint::unpack",
  "Rent::get",
  "fetchMint",
  "getMinimumBalanceForRentExemption",
  "getMint",
  "minimum_balance",
  "rent.minimum_balance",
];

export const DEFAULT_LIVE_STATE_MODULES: ReadonlyArray<string> = [
  "@solana-program/token",
  "@solana/kit",
  "@solana/spl-token",
  "@solana/web3.js",
  "anchor_lang",
  "anchor_spl",
  "pinocchio",
  "solana_program",
  "solana_sdk",
  "spl_token",
  "spl_token_2022",
];

export const ZeroMagicConstantViolationCode = Lit([
  "invalid-input",
  "analyzer-unavailable",
  "empty-math-scope",
  "unsupported-target",
  "unparseable-source",
  "hardcoded-magic-constant",
  "obfuscated-constant-expression",
  "aliased-magic-constant",
  "untrusted-config-source",
]);
export type ZeroMagicConstantViolationCode =
  typeof ZeroMagicConstantViolationCode.Type;

export const ZeroMagicConstantCategory = Lit([
  "fee-or-bps",
  "rent-or-lamports",
  "decimals-or-scale",
  "reserve-or-multiplier",
  "utilization-or-threshold",
  "cap-or-limit",
  "general-numeric",
  "syntax-or-target",
]);
export type ZeroMagicConstantCategory = typeof ZeroMagicConstantCategory.Type;

export const ZeroMagicConstantSpan = St({
  start: Nat,
  end: Nat,
  line: Pos,
  column: Pos,
  endLine: Pos,
  endColumn: Pos,
}).check(
  S.makeFilter((span) =>
    span.end >= span.start &&
    (span.endLine > span.line ||
      (span.endLine === span.line && span.endColumn >= span.column))
      ? undefined
      : "span end must not precede span start"
  )
);
export type ZeroMagicConstantSpan = typeof ZeroMagicConstantSpan.Type;

export const ZeroMagicConstantFinding = St({
  code: ZeroMagicConstantViolationCode,
  file: NE,
  span: Opt(ZeroMagicConstantSpan),
  line: Opt(Pos),
  column: Opt(Pos),
  expression: Opt(NE),
  category: Opt(ZeroMagicConstantCategory),
  message: NE,
});
export type ZeroMagicConstantFinding = typeof ZeroMagicConstantFinding.Type;

export const ZeroMagicConstantPolicy = St({
  mathPaths: SourceGlobs,
  governedConfigRoots: Opt(A(IdentRoot)),
  governedConfigModules: Opt(A(GovernedModule)),
  liveStateRoots: Opt(A(IdentRoot)),
  liveStateCalls: Opt(A(NE)),
  allowedTrivialIdentities: Opt(A(TrivialMathIdentity)),
});
export type ZeroMagicConstantPolicy = typeof ZeroMagicConstantPolicy.Type;

export const ZeroMagicConstantSource = St({
  path: RepoFile,
  source: Txt,
  language: Opt(ZeroMagicConstantLanguage),
});
export type ZeroMagicConstantSource = typeof ZeroMagicConstantSource.Type;

export const ZeroMagicConstantGateInput = St({
  schemaVersion: L(ZERO_MAGIC_CONSTANT_SCHEMA_VERSION),
  policy: ZeroMagicConstantPolicy,
  files: A(ZeroMagicConstantSource),
}).check(
  S.makeFilter(
    (input) =>
      kit.uniqueBy(input.files, (file) => file.path) ||
      "source files must have unique paths"
  )
);
export type ZeroMagicConstantGateInput = typeof ZeroMagicConstantGateInput.Type;

export const ZeroMagicConstantVerdict = St({
  schemaVersion: L(ZERO_MAGIC_CONSTANT_SCHEMA_VERSION),
  accepted: B,
  checkedFiles: A(NE),
  skippedFiles: A(NE),
  violations: A(ZeroMagicConstantFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((verdict) =>
    verdict.accepted === (verdict.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type ZeroMagicConstantVerdict = typeof ZeroMagicConstantVerdict.Type;

export interface ResolvedZeroMagicConstantPolicy {
  readonly mathPaths: ReadonlyArray<string>;
  readonly governedConfigRoots: ReadonlySet<string>;
  readonly governedConfigModules: ReadonlySet<string>;
  readonly liveStateRoots: ReadonlySet<string>;
  readonly liveStateCalls: ReadonlySet<string>;
  readonly liveStateModules: ReadonlySet<string>;
  readonly allowedTrivialIdentities: ReadonlySet<TrivialMathIdentity>;
}

export const resolveZeroMagicConstantPolicy = (
  policy: ZeroMagicConstantPolicy
): ResolvedZeroMagicConstantPolicy => ({
  mathPaths: policy.mathPaths,
  governedConfigRoots: new Set(
    policy.governedConfigRoots ?? DEFAULT_GOVERNED_CONFIG_ROOTS
  ),
  governedConfigModules: new Set(policy.governedConfigModules ?? []),
  liveStateRoots: new Set(policy.liveStateRoots ?? DEFAULT_LIVE_STATE_ROOTS),
  liveStateCalls: new Set(policy.liveStateCalls ?? DEFAULT_LIVE_STATE_CALLS),
  liveStateModules: new Set(DEFAULT_LIVE_STATE_MODULES),
  allowedTrivialIdentities: new Set(
    policy.allowedTrivialIdentities ?? DEFAULT_TRIVIAL_IDENTITIES
  ),
});

export const idleMathPaths = (input: {
  readonly mathPaths: ReadonlyArray<string>;
  readonly files: ReadonlyArray<string>;
}): ReadonlyArray<string> =>
  Arr.filter(
    input.mathPaths,
    (glob) =>
      !Arr.some(input.files, (file) => matchesSourceGlob({ glob, file }))
  );

export const isMathPathMatch = (input: {
  readonly mathPaths: ReadonlyArray<string>;
  readonly file: string;
}): boolean =>
  Arr.some(input.mathPaths, (glob) =>
    matchesSourceGlob({ glob, file: input.file })
  );

const TS_EXTS = new Set([".ts", ".tsx", ".mts", ".cts"]);
const JS_EXTS = new Set([".js", ".jsx", ".mjs", ".cjs"]);

const fileExtension = (file: string): string => {
  const base = Str.split("/")(file).at(-1) ?? "";
  const dot = Str.lastIndexOf(".")(base);
  return Option.isNone(dot) || dot.value <= 0
    ? ""
    : Str.toLowerCase(Str.slice(dot.value)(base));
};

export const classifyZeroMagicConstantTarget = (input: {
  readonly file: string;
  readonly language?: ZeroMagicConstantLanguage | undefined;
}): ZeroMagicConstantLanguage | undefined => {
  const ext = fileExtension(input.file);
  let inferred: ZeroMagicConstantLanguage | undefined;
  if (TS_EXTS.has(ext)) inferred = "typescript";
  else if (JS_EXTS.has(ext)) inferred = "javascript";
  else if (ext === ".rs") inferred = "rust";
  if (inferred === undefined) return undefined;
  if (input.language !== undefined && input.language !== inferred)
    return undefined;
  return inferred;
};

const findingSortKey = (f: ZeroMagicConstantFinding): string =>
  canonicalJson([
    f.file,
    f.span?.line ?? f.line ?? 0,
    f.span?.column ?? f.column ?? 0,
    f.span?.start ?? 0,
    f.span?.end ?? 0,
    f.code,
    f.expression ?? "",
    f.category ?? "",
    f.message,
  ]);

const findingDigestTuple = (
  f: ZeroMagicConstantFinding
): ReadonlyArray<S.Json> => [
  f.code,
  f.file,
  f.span === undefined
    ? null
    : [
        f.span.start,
        f.span.end,
        f.span.line,
        f.span.column,
        f.span.endLine,
        f.span.endColumn,
      ],
  f.line ?? null,
  f.column ?? null,
  f.expression ?? null,
  f.category ?? null,
  f.message,
];

const sortedUnique = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe(xs), Order.String);

export const buildZeroMagicConstantVerdict = (input: {
  readonly checkedFiles: ReadonlyArray<string>;
  readonly skippedFiles: ReadonlyArray<string>;
  readonly violations: ReadonlyArray<ZeroMagicConstantFinding>;
}): ZeroMagicConstantVerdict => {
  const checkedFiles = sortedUnique(input.checkedFiles);
  const skippedFiles = sortedUnique(input.skippedFiles);
  const byKey = new Map<string, ZeroMagicConstantFinding>();
  for (const finding of input.violations) {
    const key = findingSortKey(finding);
    if (!byKey.has(key)) byKey.set(key, finding);
  }
  const violations = Arr.map(
    kit.sortBy([...byKey], ([key]) => key),
    ([, finding]) => finding
  );
  const accepted = violations.length === 0;
  return {
    schemaVersion: ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
    accepted,
    checkedFiles,
    skippedFiles,
    violations,
    verdictDigest: digestOf("zero-magic-constant-verdict/1", [
      ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
      accepted,
      [...checkedFiles],
      [...skippedFiles],
      Arr.map(violations, findingDigestTuple),
    ]),
  };
};

export const makeZeroMagicConstantFailVerdict = (input: {
  readonly code: ZeroMagicConstantViolationCode;
  readonly file: string;
  readonly message: string;
  readonly checkedFiles?: ReadonlyArray<string> | undefined;
  readonly skippedFiles?: ReadonlyArray<string> | undefined;
  readonly category?: ZeroMagicConstantCategory | undefined;
  readonly expression?: string | undefined;
  readonly span?: ZeroMagicConstantSpan | undefined;
}): ZeroMagicConstantVerdict =>
  buildZeroMagicConstantVerdict({
    checkedFiles: input.checkedFiles ?? [],
    skippedFiles: input.skippedFiles ?? [],
    violations: [
      {
        code: input.code,
        file: input.file,
        ...(input.span === undefined
          ? {}
          : {
              span: input.span,
              line: input.span.line,
              column: input.span.column,
            }),
        ...(input.expression === undefined
          ? {}
          : { expression: input.expression }),
        ...(input.category === undefined ? {} : { category: input.category }),
        message: input.message,
      },
    ],
  });

export const decodeZeroMagicConstantInput = (
  raw: unknown
): Result.Result<ZeroMagicConstantGateInput, string> => {
  const decoded = S.decodeUnknownResult(ZeroMagicConstantGateInput)(
    raw,
    strict
  );
  return Result.isFailure(decoded)
    ? Result.fail(
        `Invalid zero-magic-constant gate input: ${decoded.failure.message}`
      )
    : Result.succeed(decoded.success);
};

export const decodeZeroMagicConstantInputJson = (
  raw: string
): Result.Result<ZeroMagicConstantGateInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return decodeZeroMagicConstantInput(parsed.success);
};
