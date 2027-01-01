import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { isAttributionToken } from "./targeted-mutation.ts";
import {
  digestOf,
  kit,
  Nat,
  Sha256Digest as H,
  WellFormedString as NE,
  WellFormedText as Txt,
} from "./text.ts";

export const FAULT_STRENGTH_DIFF_SCHEMA_VERSION =
  "fault-strength-diff/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B, NullOr: Null } = S;

const GLOB = /[*?[\]{}!#]/u;
export const FORBIDDEN_KEYS = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);
export const PLACEHOLDER_SIGNERS = new Set([
  "todo",
  "tbd",
  "none",
  "n/a",
  "na",
  "auto",
  "unknown",
  "bot",
  "placeholder",
  "anonymous",
]);

export const isRepoFile = (p: string): boolean =>
  p.length > 0 &&
  p.isWellFormed() &&
  !Str.startsWith("/")(p) &&
  !Str.includes("\\")(p) &&
  !Str.includes("\0")(p) &&
  !/^[A-Za-z]:/u.test(p) &&
  !GLOB.test(p) &&
  Arr.every(
    Str.split("/")(p),
    (part) => part !== "" && part !== "." && part !== ".."
  );

export const RepoFile = NE.check(
  S.makeFilter(
    (p: string) => isRepoFile(p) || "path must be a normalized repo file"
  )
);

export const SafeText = Txt.check(
  S.makeFilter((s: string) => !Str.includes("\0")(s) || "NUL byte disallowed")
);

export const NonBlankText = NE.check(
  S.makeFilter(
    (s: string) =>
      (!Str.includes("\0")(s) && Str.trim(s) !== "") ||
      "string must be non-blank and free of NUL"
  )
);

export const AttributionToken = NE.check(
  S.makeFilter(
    (s: string) =>
      isAttributionToken(s) ||
      "expectedInvariantId/expectedErrorCode must be a non-blank token without whitespace, control chars, or wildcards"
  )
);

export const FaultStrengthWaiver = St({
  suite: SafeText,
  file: SafeText,
  baseFind: SafeText,
  baseReplace: SafeText,
  baseExpectCompileError: Opt(B),
  headFind: Null(SafeText),
  headReplace: Null(SafeText),
  headExpectCompileError: Opt(Null(B)),
  reason: SafeText,
  signedOffBy: SafeText,
  faultPinDigest: SafeText,
});
export type FaultStrengthWaiver = typeof FaultStrengthWaiver.Type;

export const FaultStrengthViolationCode = Lit([
  "invalid-input",
  "vacuous-baseline",
  "vacuous-head",
  "suite-removed",
  "fault-removed",
  "fault-collapsed",
  "fault-weakened",
  "find-selectivity-weakened",
  "duplicate-fault",
  "malformed-fault",
  "invalid-waiver",
  "forged-waiver",
  "duplicate-waiver",
  "stale-waiver",
]);
export type FaultStrengthViolationCode = typeof FaultStrengthViolationCode.Type;

export const FaultStrengthFinding = St({
  suite: NE,
  file: NE,
  baseFind: Null(Txt),
  baseReplace: Null(Txt),
  headFind: Null(Txt),
  headReplace: Null(Txt),
  strengthDelta: S.Int,
  code: FaultStrengthViolationCode,
  message: NE,
});
export type FaultStrengthFinding = typeof FaultStrengthFinding.Type;

export const FaultStrengthDiffVerdict = St({
  schemaVersion: L(FAULT_STRENGTH_DIFF_SCHEMA_VERSION),
  accepted: B,
  baseFaultCount: Nat,
  headFaultCount: Nat,
  checkedSuites: A(NE),
  waivedFaultCount: Nat,
  findings: A(FaultStrengthFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.findings.length === 0)
      ? undefined
      : "accepted iff zero findings"
  )
);
export type FaultStrengthDiffVerdict = typeof FaultStrengthDiffVerdict.Type;

export const FaultStrengthKind = Lit([
  "compile-error-only",
  "unconditional-crash",
  "unconditional-deletion",
  "coarse-constant",
  "narrow-clause-deletion",
  "targeted-expression",
  "targeted-literal",
  "targeted-conditional",
  "single-conjunct-or-guard",
  "boundary-operator",
]);
export type FaultStrengthKind = typeof FaultStrengthKind.Type;

export interface FaultStrengthProfile {
  readonly kind: FaultStrengthKind;
  readonly tier: number;
  readonly selectivity: number;
  readonly preservedRatioPct: number;
  readonly preservedConjuncts: number;
  readonly score: number;
}

export interface PlantedFaultShape {
  readonly file: string;
  readonly find: string;
  readonly replace: string;
  readonly expectCompileError?: boolean;
  readonly killedBy?: string;
  readonly expectedInvariantId?: string;
  readonly expectedErrorCode?: string;
}

export interface IndexedFault {
  readonly suite: string;
  readonly fault: PlantedFaultShape;
  readonly profile: FaultStrengthProfile;
}

export interface ValidatedWaiver {
  readonly waiver: FaultStrengthWaiver;
  readonly key: string;
  used: boolean;
}

const findingKey = (f: FaultStrengthFinding): string =>
  canonicalJson([
    f.code,
    f.suite,
    f.file,
    f.baseFind,
    f.baseReplace,
    f.headFind,
    f.headReplace,
    f.strengthDelta,
    f.message,
  ]);

export const sortedStrings = (xs: Iterable<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe([...xs]), Order.String);

export const buildVerdict = (input: {
  readonly baseFaultCount: number;
  readonly headFaultCount: number;
  readonly checkedSuites: ReadonlyArray<string>;
  readonly waivedFaultCount: number;
  readonly findings: ReadonlyArray<FaultStrengthFinding>;
}): FaultStrengthDiffVerdict => {
  const checkedSuites = sortedStrings(input.checkedSuites);
  const findings = kit.sortBy(input.findings, findingKey);
  const accepted = findings.length === 0;
  return {
    schemaVersion: FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
    accepted,
    baseFaultCount: input.baseFaultCount,
    headFaultCount: input.headFaultCount,
    checkedSuites,
    waivedFaultCount: input.waivedFaultCount,
    findings,
    verdictDigest: digestOf("fault-strength-diff-verdict/1", [
      FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
      accepted,
      input.baseFaultCount,
      input.headFaultCount,
      [...checkedSuites],
      input.waivedFaultCount,
      Arr.map(findings, (f) => [
        f.code,
        f.suite,
        f.file,
        f.baseFind,
        f.baseReplace,
        f.headFind,
        f.headReplace,
        f.strengthDelta,
        f.message,
      ]),
    ]),
  };
};

export const refuse = (message: string): FaultStrengthDiffVerdict =>
  buildVerdict({
    baseFaultCount: 0,
    headFaultCount: 0,
    checkedSuites: [],
    waivedFaultCount: 0,
    findings: [
      {
        suite: "<input>",
        file: "<input>",
        baseFind: null,
        baseReplace: null,
        headFind: null,
        headReplace: null,
        strengthDelta: 0,
        code: "invalid-input",
        message,
      },
    ],
  });

const isAsciiCtrl = Num.between({ minimum: 0x0000, maximum: 0x001f });
const isZeroWidth = Num.between({ minimum: 0x200b, maximum: 0x200f });
const isBidiCtrl = Num.between({ minimum: 0x202a, maximum: 0x202e });
const isInvisibleOp = Num.between({ minimum: 0x2060, maximum: 0x206f });

export const hasInvisibleOrControl = (text: string): boolean => {
  for (let i = 0; i < text.length; i += 1) {
    const code = Option.getOrElse(Str.charCodeAt(i)(text), () => -1);
    if (
      isAsciiCtrl(code) ||
      code === 0x007f ||
      isZeroWidth(code) ||
      isBidiCtrl(code) ||
      isInvisibleOp(code) ||
      code === 0xfeff
    )
      return true;
  }
  return false;
};

const makeWaiverFail =
  (
    w: FaultStrengthWaiver,
    findings: Array<FaultStrengthFinding>
  ): ((code: FaultStrengthViolationCode, message: string) => void) =>
  (code, message) => {
    findings.push({
      suite: w.suite || "<waiver>",
      file: w.file || "<waiver>",
      baseFind: w.baseFind,
      baseReplace: w.baseReplace,
      headFind: w.headFind,
      headReplace: w.headReplace,
      strengthDelta: 0,
      code,
      message,
    });
  };

const pushVacuous = (
  findings: Array<FaultStrengthFinding>,
  side: "base" | "head",
  baseFaultCount: number
): void => {
  findings.push({
    suite: side === "base" ? "<base>" : "<head>",
    file: side === "base" ? "<base>" : "<head>",
    baseFind: null,
    baseReplace: null,
    headFind: null,
    headReplace: null,
    strengthDelta: side === "base" ? 0 : -baseFaultCount,
    code: side === "base" ? "vacuous-baseline" : "vacuous-head",
    message:
      side === "base"
        ? "Base specs manifest declares zero planted faults"
        : "Head specs manifest declares zero planted faults",
  });
};

const pushSuiteRemoved = (
  findings: Array<FaultStrengthFinding>,
  suite: string,
  baseFaults: ReadonlyArray<IndexedFault>
): void => {
  const firstFile = baseFaults[0]?.fault.file ?? "";
  findings.push({
    suite,
    file: firstFile !== "" ? firstFile : "<suite>",
    baseFind: null,
    baseReplace: null,
    headFind: null,
    headReplace: null,
    strengthDelta: -baseFaults.length,
    code: "suite-removed",
    message: `Baseline suite ${suite} was removed without waiving all planted faults`,
  });
};

const pushDuplicateTriple = (
  findings: Array<FaultStrengthFinding>,
  suite: string,
  side: "base" | "head",
  fault: PlantedFaultShape,
  prevSuite: string
): void => {
  findings.push({
    suite,
    file: fault.file || "<file>",
    baseFind: side === "base" ? fault.find : null,
    baseReplace: side === "base" ? fault.replace : null,
    headFind: side === "head" ? fault.find : null,
    headReplace: side === "head" ? fault.replace : null,
    strengthDelta: 0,
    code: "duplicate-fault",
    message: `Duplicate ${side} planted fault triple in ${suite} (already declared in ${prevSuite})`,
  });
};

const pushStaleWaiver = (
  findings: Array<FaultStrengthFinding>,
  w: FaultStrengthWaiver
): void => {
  findings.push({
    suite: w.suite,
    file: w.file,
    baseFind: w.baseFind,
    baseReplace: w.baseReplace,
    headFind: w.headFind,
    headReplace: w.headReplace,
    strengthDelta: 0,
    code: "stale-waiver",
    message: "Signed-off waiver matches no removed or weakened planted fault",
  });
};

const makeFaultFinding = (
  suite: string,
  side: "base" | "head",
  b: PlantedFaultShape,
  message: string
): FaultStrengthFinding => ({
  suite: suite || "<suite>",
  file: b.file || "<file>",
  baseFind: side === "base" ? b.find : null,
  baseReplace: side === "base" ? b.replace : null,
  headFind: side === "head" ? b.find : null,
  headReplace: side === "head" ? b.replace : null,
  strengthDelta: 0,
  code: "malformed-fault",
  message,
});

const isStrengthWeakenedTail = (
  base: IndexedFault,
  head: IndexedFault,
  selWeakened: boolean
): boolean => {
  if (
    base.fault.find === head.fault.find &&
    (head.profile.score < base.profile.score ||
      (base.profile.preservedConjuncts > 0 &&
        head.profile.preservedConjuncts < base.profile.preservedConjuncts &&
        head.profile.tier <= base.profile.tier))
  )
    return true;
  if (
    head.profile.tier <= base.profile.tier &&
    head.profile.preservedRatioPct + 15 < base.profile.preservedRatioPct &&
    !selWeakened
  )
    return true;
  return false;
};

const checkWhitespaceOnlyReplace = (b: PlantedFaultShape): boolean =>
  b.replace !== "" &&
  Str.trim(b.replace) === "" &&
  !Str.startsWith(b.replace)(b.find) &&
  !Str.endsWith(b.replace)(b.find);

const cmpReflexiveConst = (
  op: string,
  reflexive: boolean,
  bothLit: boolean
): boolean | undefined => {
  if (reflexive)
    return op === "===" || op === "==" || op === "<=" || op === ">=";
  return bothLit ? true : undefined;
};

const exactKey = (b: PlantedFaultShape, base: string): string =>
  b.expectedInvariantId === undefined && b.expectedErrorCode === undefined
    ? base
    : canonicalJson([
        base,
        b.expectedInvariantId ?? null,
        b.expectedErrorCode ?? null,
      ]);

const tripleKey = (b: PlantedFaultShape): string =>
  canonicalJson([b.file, b.find, b.replace]);

const makeProfile = (args: {
  readonly kind: FaultStrengthKind;
  readonly tier: number;
  readonly selectivity: number;
  readonly preservedRatioPct: number;
  readonly preservedConjuncts: number;
}): FaultStrengthProfile => ({
  ...args,
  score:
    args.tier * 1000 +
    Math.min(args.selectivity, 250) +
    Math.min(args.preservedRatioPct, 100) * 2 +
    args.preservedConjuncts * 25,
});

type DecodedSpecs<M> =
  | { readonly _tag: "Success"; readonly success: M }
  | { readonly _tag: "Failure"; readonly failure: string };

type DecodedWaivers =
  | {
      readonly _tag: "Success";
      readonly success: ReadonlyArray<FaultStrengthWaiver>;
    }
  | {
      readonly _tag: "Failure";
      readonly failure: { readonly message: string };
    };

const evaluateSpecsJsonWith = <M>(args: {
  readonly baseSpecsJson: string;
  readonly headSpecsJson: string;
  readonly waivers?: ReadonlyArray<FaultStrengthWaiver>;
  readonly decodeSpecs: (raw: string) => DecodedSpecs<M>;
  readonly hasForbidden: (v: unknown) => string | undefined;
  readonly decodeWaivers: (
    waivers: ReadonlyArray<FaultStrengthWaiver>
  ) => DecodedWaivers;
  readonly evaluate: (input: {
    readonly schemaVersion: typeof FAULT_STRENGTH_DIFF_SCHEMA_VERSION;
    readonly baseSpecs: M;
    readonly headSpecs: M;
    readonly waivers?: ReadonlyArray<FaultStrengthWaiver>;
  }) => FaultStrengthDiffVerdict;
}): FaultStrengthDiffVerdict => {
  const base = args.decodeSpecs(args.baseSpecsJson);
  if (base._tag === "Failure") return refuse(`baseSpecsJson: ${base.failure}`);
  const head = args.decodeSpecs(args.headSpecsJson);
  if (head._tag === "Failure") return refuse(`headSpecsJson: ${head.failure}`);
  if (args.waivers !== undefined) {
    const forbidden = args.hasForbidden(args.waivers);
    if (forbidden !== undefined)
      return refuse(`Disallowed prototype key in input: ${forbidden}`);
    const decodedWaivers = args.decodeWaivers(args.waivers);
    if (decodedWaivers._tag === "Failure")
      return refuse(decodedWaivers.failure.message);
    return args.evaluate({
      schemaVersion: FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
      baseSpecs: base.success,
      headSpecs: head.success,
      waivers: decodedWaivers.success,
    });
  }
  return args.evaluate({
    schemaVersion: FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
    baseSpecs: base.success,
    headSpecs: head.success,
  });
};

const countSuiteFaults = (
  suites: ReadonlyMap<string, ReadonlyArray<IndexedFault>>
): number => {
  let total = 0;
  for (const faults of suites.values()) total += faults.length;
  return total;
};

const makeWaiverConsumer = (
  validatedWaivers: ReadonlyMap<string, ValidatedWaiver>,
  keyOf: (pin: {
    readonly suite: string;
    readonly file: string;
    readonly baseFind: string;
    readonly baseReplace: string;
    readonly baseExpectCompileError: boolean;
    readonly headFind: string | null;
    readonly headReplace: string | null;
    readonly headExpectCompileError: boolean | null;
  }) => string
) => {
  let count = 0;
  const consume = (pin: {
    readonly suite: string;
    readonly file: string;
    readonly baseFind: string;
    readonly baseReplace: string;
    readonly baseExpectCompileError: boolean;
    readonly headFind: string | null;
    readonly headReplace: string | null;
    readonly headExpectCompileError: boolean | null;
  }): boolean => {
    const hit = validatedWaivers.get(keyOf(pin));
    if (hit === undefined || hit.used) return false;
    hit.used = true;
    count += 1;
    return true;
  };
  return { consume, getCount: () => count };
};

const checkCmpKeyTaut = (
  cmp: { readonly op: string; readonly lhs: string; readonly rhs: string },
  cmpKeys: Set<string>,
  complementMap: ReadonlyMap<string, string>,
  canonicalCmpKey: (op: string, lhs: string, rhs: string) => string
): boolean => {
  const compOp = complementMap.get(cmp.op);
  const hit =
    compOp !== undefined &&
    cmpKeys.has(canonicalCmpKey(compOp, cmp.lhs, cmp.rhs));
  cmpKeys.add(canonicalCmpKey(cmp.op, cmp.lhs, cmp.rhs));
  return hit;
};

const checkFaultPre = (
  suite: string,
  side: "base" | "head",
  b: PlantedFaultShape
): FaultStrengthFinding | undefined => {
  if (!isRepoFile(b.file))
    return makeFaultFinding(
      suite,
      side,
      b,
      `Malformed ${side} fault file path: ${canonicalJson(b.file)}`
    );
  if (Str.trim(b.find) === "")
    return makeFaultFinding(
      suite,
      side,
      b,
      `Malformed ${side} fault in ${b.file}: find is empty or blank`
    );
  return undefined;
};

export interface WaiverPinInput {
  readonly suite: string;
  readonly file: string;
  readonly baseFind: string;
  readonly baseReplace: string;
  readonly baseExpectCompileError?: boolean;
  readonly headFind: string | null;
  readonly headReplace: string | null;
  readonly headExpectCompileError?: boolean | null;
}

export const faultSchemaOps = {
  makeWaiverFail,
  pushVacuous,
  pushSuiteRemoved,
  pushDuplicateTriple,
  pushStaleWaiver,
  makeFaultFinding,
  isStrengthWeakenedTail,
  checkWhitespaceOnlyReplace,
  cmpReflexiveConst,
  exactKey,
  tripleKey,
  makeProfile,
  evaluateSpecsJsonWith,
  countSuiteFaults,
  makeWaiverConsumer,
  checkCmpKeyTaut,
  checkFaultPre,
};
