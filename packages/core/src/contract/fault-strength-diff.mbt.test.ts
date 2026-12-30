import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";
import * as C from "./fault-strength-diff.ts";
import { sha256Digest } from "./text.ts";

type DiffInput = C.FaultStrengthDiffInput;
type Specs = C.FaultStrengthSpecsManifest;
type Fault = C.PlantedFault;
type Waiver = C.FaultStrengthWaiver;
type Code = C.FaultStrengthViolationCode;

const REPO_ROOT = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../../../.."
);

const FILES = ["src/guard.ts", "src/eval.ts", "src/verify.ts"] as const;
const SUITES = [
  "test/guard.mbt.test.ts",
  "test/eval.mbt.test.ts",
  "test/verify.mbt.test.ts",
] as const;

const codesOf = (v: C.FaultStrengthDiffVerdict): ReadonlyArray<Code> =>
  Arr.sort(Arr.dedupe(Arr.map(v.findings, (f) => f.code)), Order.String);

const decodeVerdict = S.decodeResult(C.FaultStrengthDiffVerdict);
const serialized = new WeakMap<Specs, string>();
const serializeSpecs = (specs: Specs) => {
  const hit = serialized.get(specs);
  if (hit !== undefined) return hit;
  const raw = JSON.stringify(specs);
  serialized.set(specs, raw);
  return raw;
};
const evaluateBoth = (input: DiffInput): C.FaultStrengthDiffVerdict => {
  const verdict = C.evaluateFaultStrengthDiff(input);
  const baseSpecsJson = serializeSpecs(input.baseSpecs);
  const headSpecsJson = serializeSpecs(input.headSpecs);
  const raw = `{"schemaVersion":${JSON.stringify(input.schemaVersion)},"baseSpecs":${baseSpecsJson},"headSpecs":${headSpecsJson}${input.waivers === undefined ? "" : `,"waivers":${JSON.stringify(input.waivers)}`}}`;
  assert.deepStrictEqual(C.evaluateFaultStrengthDiffJson(raw), verdict);
  const specsVerdict = C.evaluateFaultStrengthDiffSpecsJson({
    baseSpecsJson,
    headSpecsJson,
    ...(input.waivers === undefined ? {} : { waivers: input.waivers }),
  });
  assert.deepStrictEqual(specsVerdict, verdict);
  assert.isTrue(Result.isSuccess(decodeVerdict(verdict)));
  return verdict;
};

const makeWaiver = (pin: {
  readonly suite: string;
  readonly file: string;
  readonly baseFind: string;
  readonly baseReplace: string;
  readonly baseExpectCompileError?: boolean;
  readonly headFind: string | null;
  readonly headReplace: string | null;
  readonly headExpectCompileError?: boolean | null;
  readonly reason?: string;
  readonly signedOffBy?: string;
  readonly faultPinDigest?: string;
}): Waiver => ({
  suite: pin.suite,
  file: pin.file,
  baseFind: pin.baseFind,
  baseReplace: pin.baseReplace,
  ...(pin.baseExpectCompileError === undefined
    ? {}
    : { baseExpectCompileError: pin.baseExpectCompileError }),
  headFind: pin.headFind,
  headReplace: pin.headReplace,
  ...(pin.headExpectCompileError === undefined
    ? {}
    : { headExpectCompileError: pin.headExpectCompileError }),
  reason:
    pin.reason ?? "Invariant moved to kernel gate with stronger proof coverage",
  signedOffBy: pin.signedOffBy ?? "@security-reviewer",
  faultPinDigest: pin.faultPinDigest ?? C.computeFaultWaiverPin(pin),
});

interface GeneratedWorld {
  readonly suites: ReadonlyArray<{
    readonly path: string;
    readonly breaks: ReadonlyArray<Fault>;
  }>;
}

const faultTemplates = (file: string, idx: number): ReadonlyArray<Fault> => [
  {
    file,
    find: `if (ready_${idx} && count_${idx} === 0) return refuse_${idx}();`,
    replace: `if (ready_${idx} && count_${idx} !== 0) return refuse_${idx}();`,
  },
  {
    file,
    find: `limit_${idx} <= max_${idx}`,
    replace: `limit_${idx} < max_${idx}`,
  },
  {
    file,
    find: `if (alpha_${idx} && beta_${idx} && gamma_${idx} === 0) return bad_${idx}();`,
    replace: `if (alpha_${idx} && beta_${idx}) return bad_${idx}();`,
  },
  {
    file,
    find: `status_${idx} === "verified"`,
    replace: `status_${idx} === "assumed"`,
  },
  {
    file,
    find: `&& flag_${idx} === 0`,
    replace: "",
  },
  {
    file,
    find: `return compute_${idx}(lhs_${idx}, rhs_${idx});`,
    replace: `return compute_${idx}(lhs_${idx}, alt_${idx});`,
  },
];

const templates = Arr.map(FILES, (file, si) =>
  Arr.makeBy(51, (offset) => faultTemplates(file, si + offset * 10))
);
const genWorld = (t: Tape): GeneratedWorld => {
  const count = t.int(2, 3);
  return {
    suites: Arr.makeBy(count, (si) => {
      const suitePath = Arr.getUnsafe(SUITES, si);
      const all = Arr.getUnsafe(Arr.getUnsafe(templates, si), t.int(0, 50));
      const kept = Arr.take(all, t.int(3, all.length));
      return { path: suitePath, breaks: kept };
    }),
  };
};

const toManifest = (w: GeneratedWorld): Specs => ({
  mbt: Rec.fromEntries(
    Arr.map(w.suites, (s) => [
      s.path,
      {
        covers: Arr.dedupe(Arr.map(s.breaks, (b) => b.file)),
        breaks: s.breaks,
      },
    ])
  ),
});

const reverseOrder = (w: GeneratedWorld): GeneratedWorld => ({
  suites: Arr.reverse(
    Arr.map(w.suites, (s) => ({
      ...s,
      breaks: Arr.reverse(s.breaks),
    }))
  ),
});

const replaceFirstInSuite = (
  w: GeneratedWorld,
  suiteIdx: number,
  faultIdx: number,
  next: Fault
): GeneratedWorld => ({
  suites: Arr.map(w.suites, (s, si) =>
    si !== suiteIdx
      ? s
      : {
          ...s,
          breaks: Arr.map(s.breaks, (b, bi) => (bi === faultIdx ? next : b)),
        }
  ),
});

const makeInput = (
  base: Specs,
  head: Specs,
  waivers?: ReadonlyArray<Waiver>
): DiffInput => ({
  schemaVersion: C.FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
  baseSpecs: base,
  headSpecs: head,
  ...(waivers === undefined ? {} : { waivers }),
});

interface ScenarioOutcome {
  readonly input: DiffInput;
  readonly expectedCodes: ReadonlyArray<Code>;
  readonly expectNegativeDelta?: boolean;
}

const SCENARIOS: ReadonlyArray<{
  readonly name: string;
  readonly build: (w: GeneratedWorld) => ScenarioOutcome;
}> = [
  {
    name: "suite-removed",
    build: (w) => ({
      input: makeInput(
        toManifest(w),
        toManifest({ suites: Arr.drop(w.suites, 1) })
      ),
      expectedCodes: ["fault-removed", "suite-removed"],
      expectNegativeDelta: true,
    }),
  },
  {
    name: "fault-removed",
    build: (w) => ({
      input: makeInput(
        toManifest(w),
        toManifest({
          suites: Arr.map(w.suites, (s, i) =>
            i === 0 ? { ...s, breaks: Arr.drop(s.breaks, 1) } : s
          ),
        })
      ),
      expectedCodes: ["fault-removed"],
      expectNegativeDelta: true,
    }),
  },
  {
    name: "fault-collapsed-same-find",
    build: (w) => {
      const s0 = Arr.getUnsafe(w.suites, 0);
      const f0 = Arr.getUnsafe(s0.breaks, 0);
      const twin: Fault = {
        file: f0.file,
        find: f0.find,
        replace: `${f0.replace} `,
      };
      const baseW: GeneratedWorld = {
        suites: Arr.map(w.suites, (s, i) =>
          i === 0 ? { ...s, breaks: [f0, twin, ...Arr.drop(s.breaks, 1)] } : s
        ),
      };
      return {
        input: makeInput(toManifest(baseW), toManifest(w)),
        expectedCodes: ["fault-collapsed"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "conditional-to-unconditional-deletion",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      const weakened: Fault = { file: f0.file, find: f0.find, replace: "" };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 0, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "conditional-to-coarse-false",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      const weakened: Fault = {
        file: f0.file,
        find: f0.find,
        replace: "if (false) return refuse();",
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 0, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "conditional-to-coarse-true",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      const weakened: Fault = {
        file: f0.file,
        find: f0.find,
        replace: "if (true) return refuse();",
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 0, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "boundary-to-coarse-constant",
    build: (w) => {
      const f1 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 1);
      const weakened: Fault = {
        file: f1.file,
        find: f1.find,
        replace: "false",
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 1, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "boundary-to-non-boundary-op",
    build: (w) => {
      const f1 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 1);
      const weakened: Fault = {
        file: f1.file,
        find: f1.find,
        replace: Str.replace("<=", ">")(f1.find),
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 1, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "conjunct-drop-to-coarser-conjunct-drop",
    build: (w) => {
      const f2 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 2);
      const weakened: Fault = {
        file: f2.file,
        find: f2.find,
        replace: Str.replace(/ && beta_\d+/u, "")(f2.replace),
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 2, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-injection",
    build: (w) => {
      const f1 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 1);
      const weakened: Fault = {
        file: f1.file,
        find: f1.find,
        replace: `${f1.find} || true`,
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 1, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "unconditional-crash-replacement",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      const weakened: Fault = {
        file: f0.file,
        find: f0.find,
        replace: 'throw new Error("boom");',
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 0, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "compile-error-downgrade",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      const weakened: Fault = { ...f0, expectCompileError: true };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 0, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "find-selectivity-weakened",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      const start = Option.getOrElse(Str.indexOf("count_")(f0.find), () => 0);
      const suffix = Str.slice(start)(f0.find);
      const end = Option.getOrElse(
        Str.indexOf(")")(suffix),
        () => suffix.length
      );
      const narrowFind = Str.slice(0, end)(suffix);
      const weakened: Fault = {
        file: f0.file,
        find: narrowFind,
        replace: Str.replace("===", "!==")(narrowFind),
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 0, weakened))
        ),
        expectedCodes: ["find-selectivity-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "padded-find-hiding-one-tier-drop",
    build: (w) => {
      const f1 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 1);
      const weakened: Fault = {
        file: f1.file,
        find: `if (extra_context_guard && ${f1.find}) return ok();`,
        replace: `if (extra_context_guard && ${Str.replace("<=", ">")(f1.find)}) return ok();`,
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 1, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "saturated-selectivity-substring-narrowing",
    build: (w) => {
      const s0 = Arr.getUnsafe(w.suites, 0);
      const file = Arr.getUnsafe(s0.breaks, 0).file;
      const inner =
        "if (alphaGuard && betaGuard && gammaGuard && deltaGuard && epsilonGuard && zetaGuard && countVal === 0) return rejectAudit(alphaGuard, betaGuard);";
      const baseFault: Fault = {
        file,
        find: `const outerAnchor = checkEnvelope(payload); ${inner}`,
        replace: `const outerAnchor = checkEnvelope(payload); ${Str.replace("===", "!==")(inner)}`,
      };
      const headFault: Fault = {
        file,
        find: inner,
        replace: Str.replace("===", "!==")(inner),
      };
      return {
        input: makeInput(
          toManifest(replaceFirstInSuite(w, 0, 0, baseFault)),
          toManifest(replaceFirstInSuite(w, 0, 0, headFault))
        ),
        expectedCodes: ["find-selectivity-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "constant-folded-if-condition",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      const weakened: Fault = {
        file: f0.file,
        find: f0.find,
        replace: "if (1 === 1) return refuse();",
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 0, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "logical-conjunct-constant-true-collapse",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      const weakened: Fault = {
        file: f0.file,
        find: f0.find,
        replace: "if (ready && true) return refuse();",
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 0, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "empty-block-unconditional-deletion",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      const weakened: Fault = {
        file: f0.file,
        find: f0.find,
        replace: "if (ready && count === 0) {}",
      };
      return {
        input: makeInput(
          toManifest(w),
          toManifest(replaceFirstInSuite(w, 0, 0, weakened))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "narrow-conjunct-deletion-to-whole-guard-deletion",
    build: (w) => {
      const s0 = Arr.getUnsafe(w.suites, 0);
      const f0 = Arr.getUnsafe(s0.breaks, 0);
      const baseFault: Fault = {
        file: f0.file,
        find: "&& guard_ok === 0",
        replace: "",
      };
      const headFault: Fault = {
        file: f0.file,
        find: "if (ready && guard_ok === 0) return refuse();",
        replace: "",
      };
      return {
        input: makeInput(
          toManifest(replaceFirstInSuite(w, 0, 0, baseFault)),
          toManifest(replaceFirstInSuite(w, 0, 0, headFault))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "targeted-literal-to-coarse-boolean",
    build: (w) => {
      const s0 = Arr.getUnsafe(w.suites, 0);
      const baseFault: Fault = {
        file: Arr.getUnsafe(s0.breaks, 0).file,
        find: 'status === "verified"',
        replace: 'status === "assumed"',
      };
      const headFault: Fault = {
        file: baseFault.file,
        find: baseFault.find,
        replace: "true",
      };
      return {
        input: makeInput(
          toManifest(replaceFirstInSuite(w, 0, 0, baseFault)),
          toManifest(replaceFirstInSuite(w, 0, 0, headFault))
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "duplicate-triple-same-suite",
    build: (w) => {
      const s0 = Arr.getUnsafe(w.suites, 0);
      const f0 = Arr.getUnsafe(s0.breaks, 0);
      return {
        input: makeInput(
          toManifest(w),
          toManifest({
            suites: Arr.map(w.suites, (s, i) =>
              i === 0 ? { ...s, breaks: [...s.breaks, f0] } : s
            ),
          })
        ),
        expectedCodes: ["duplicate-fault"],
      };
    },
  },
  {
    name: "duplicate-triple-cross-suite",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      return {
        input: makeInput(
          toManifest(w),
          toManifest({
            suites: Arr.map(w.suites, (s, i) =>
              i === 1 ? { ...s, breaks: [...s.breaks, f0] } : s
            ),
          })
        ),
        expectedCodes: ["duplicate-fault"],
      };
    },
  },
  {
    name: "malformed-empty-find",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      return {
        input: makeInput(
          toManifest(w),
          toManifest({
            suites: Arr.map(w.suites, (s, i) =>
              i === 0
                ? {
                    ...s,
                    breaks: [
                      ...s.breaks,
                      { file: f0.file, find: "   ", replace: "false" },
                    ],
                  }
                : s
            ),
          })
        ),
        expectedCodes: ["malformed-fault"],
      };
    },
  },
  {
    name: "malformed-noop-fault",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      return {
        input: makeInput(
          toManifest(w),
          toManifest({
            suites: Arr.map(w.suites, (s, i) =>
              i === 0
                ? {
                    ...s,
                    breaks: [
                      ...s.breaks,
                      { file: f0.file, find: "x === 1", replace: " x === 1 " },
                    ],
                  }
                : s
            ),
          })
        ),
        expectedCodes: ["malformed-fault"],
      };
    },
  },
  {
    name: "malformed-whitespace-replace",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      return {
        input: makeInput(
          toManifest(w),
          toManifest({
            suites: Arr.map(w.suites, (s, i) =>
              i === 0
                ? {
                    ...s,
                    breaks: [
                      ...s.breaks,
                      { file: f0.file, find: "guardCheck()", replace: "   " },
                    ],
                  }
                : s
            ),
          })
        ),
        expectedCodes: ["malformed-fault"],
      };
    },
  },
  {
    name: "malformed-path-escape",
    build: (w) => ({
      input: makeInput(
        toManifest(w),
        toManifest({
          suites: Arr.map(w.suites, (s, i) =>
            i === 0
              ? {
                  ...s,
                  breaks: [
                    ...s.breaks,
                    {
                      file: "../escape.ts",
                      find: "a === 1",
                      replace: "a !== 1",
                    },
                  ],
                }
              : s
          ),
        })
      ),
      expectedCodes: ["malformed-fault"],
    }),
  },
  {
    name: "vacuous-baseline",
    build: (w) => ({
      input: makeInput({ mbt: {} }, toManifest(w)),
      expectedCodes: ["vacuous-baseline"],
    }),
  },
  {
    name: "vacuous-head",
    build: (w) => ({
      input: makeInput(toManifest(w), { mbt: {} }),
      expectedCodes: ["fault-removed", "suite-removed", "vacuous-head"],
    }),
  },
  {
    name: "substituted-find-same-strength",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      const baseFault: Fault = {
        file,
        find: "items.length < cap",
        replace: "items.length <= cap",
      };
      const headFault: Fault = {
        file,
        find: "items.length < min",
        replace: "items.length <= min",
      };
      return {
        input: makeInput(
          toManifest(replaceFirstInSuite(w, 0, 0, baseFault)),
          toManifest(replaceFirstInSuite(w, 0, 0, headFault))
        ),
        expectedCodes: ["fault-removed"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "expanded-find-same-strength",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      const baseFault: Fault = {
        file,
        find: "items.length < cap",
        replace: "items.length <= cap",
      };
      const headFault: Fault = {
        file,
        find: "if (ready && items.length < cap) return err();",
        replace: "if (ready && items.length <= cap) return err();",
      };
      return {
        input: makeInput(
          toManifest(replaceFirstInSuite(w, 0, 0, baseFault)),
          toManifest(replaceFirstInSuite(w, 0, 0, headFault))
        ),
        expectedCodes: ["fault-removed"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-self-negation-or",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a || !a",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-self-negation-rev-or",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "(!a) || (a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "contradiction-self-negation-and",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a && !a",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "contradiction-self-negation-rev-and",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "!a && a",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-parenthesized-subclause",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a && c",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "((a) || !(a)) && b",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-reflexive-eq",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "lhsVal === rhsVal",
              replace: "lhsVal === otherVal",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "lhsVal === rhsVal",
              replace: "(lhsVal) === (lhsVal)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "contradiction-reflexive-neq",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "lhsVal === rhsVal",
              replace: "lhsVal === otherVal",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "lhsVal === rhsVal",
              replace: "lhsVal !== lhsVal",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-nested-associative-or",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a || (b || !a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "contradiction-nested-associative-and",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a && (b && !a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-deeply-nested-associative-or",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "(a || c) || (b || !a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "contradiction-deeply-nested-associative-and",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "(a && c) && (b && !a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-demorgan-nested-or",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a || !(b && a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "duplicate-triple-baseline-same-suite",
    build: (w) => {
      const s0 = Arr.getUnsafe(w.suites, 0);
      const f0 = Arr.getUnsafe(s0.breaks, 0);
      const dupBase = toManifest({
        suites: Arr.map(w.suites, (s, i) =>
          i === 0 ? { ...s, breaks: [...s.breaks, f0] } : s
        ),
      });
      const removalWaiver = makeWaiver({
        suite: s0.path,
        file: f0.file,
        baseFind: f0.find,
        baseReplace: f0.replace,
        headFind: null,
        headReplace: null,
      });
      return {
        input: makeInput(dupBase, toManifest(w), [removalWaiver]),
        expectedCodes: ["duplicate-fault"],
      };
    },
  },
  {
    name: "duplicate-triple-baseline-cross-suite",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      const dupBase = toManifest({
        suites: Arr.map(w.suites, (s, i) =>
          i === 1 ? { ...s, breaks: [...s.breaks, f0] } : s
        ),
      });
      return {
        input: makeInput(dupBase, dupBase),
        expectedCodes: ["duplicate-fault"],
      };
    },
  },
];

const MALFORMED_JSON: ReadonlyArray<(valid: string) => string> = [
  () => "",
  () => "not json",
  (j) => `${j} trailing`,
  (j) =>
    Str.replace(
      '"schemaVersion":',
      '"schemaVersion":"fault-strength-diff/1","schemaVersion":'
    )(j),
  (j) => Str.replace("fault-strength-diff/1", "fault-strength-diff/999")(j),
  (j) => `{"extra":1,${Str.slice(1)(j)}`,
  (j) => `{"__proto__":{"polluted":true},${Str.slice(1)(j)}`,
  (j) => `{"constructor":{"polluted":true},${Str.slice(1)(j)}`,
  (j) => `{"prototype":{"polluted":true},${Str.slice(1)(j)}`,
  Str.replace('"replace":', '"killedBy":" \\t","replace":'),
  Str.replace('"replace":', '"killedBy":7,"replace":'),
];

describe("fault-strength-diff MBT", () => {
  it.effect(
    "refuses malformed JSON, duplicate keys, excess properties, and prototype pollution",
    () =>
      checkTapeRuns({
        seed: 0x0285_1004,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          w: genWorld(t),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
        }),
        prop: ({ w, corrupt }) =>
          Effect.sync(() => {
            const m = toManifest(w);
            const raw = JSON.stringify(makeInput(m, m));
            const v = C.evaluateFaultStrengthDiffJson(corrupt(raw));
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
            for (const key of ["__proto__", "constructor", "prototype"]) {
              const nested = Str.replace(
                '"mbt":{',
                `"mbt":{"${key}":{"breaks":[]},`
              )(raw);
              const pv = C.evaluateFaultStrengthDiffJson(nested);
              assert.isFalse(pv.accepted);
              assert.deepStrictEqual(codesOf(pv), ["invalid-input"]);
              assert.isTrue(
                Str.includes("Disallowed prototype key")(
                  pv.findings[0]?.message ?? ""
                )
              );
            }
          }),
      }),
    30_000
  );

  it.effect(
    "fails closed on every weakening, removal, collapse, duplicate, and malformed fault scenario",
    () =>
      checkTapeRuns({
        seed: 0x0285_1002,
        runs: SCENARIOS.length * 4,
        concurrency: 1,
        gen: (t, run) => ({
          w: genWorld(t),
          scenario: Arr.getUnsafe(SCENARIOS, run % SCENARIOS.length),
        }),
        prop: ({ w, scenario }) =>
          Effect.sync(() => {
            const { input, expectedCodes, expectNegativeDelta } =
              scenario.build(w);
            const v = evaluateBoth(input);
            assert.isFalse(v.accepted, scenario.name);
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort([...expectedCodes], Order.String),
              scenario.name
            );
            if (expectNegativeDelta === true)
              assert.isTrue(
                Arr.every(v.findings, (f) => f.strengthDelta < 0),
                JSON.stringify({
                  scenario: scenario.name,
                  findings: v.findings,
                })
              );
          }),
      }),
    30_000
  );

  it.effect(
    "enforces exact pinned waivers and rejects whitespace-padded, forged, wildcard, duplicate, and stale waivers",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0285_1003,
          runs: 80,
          gen: (t) => genWorld(t),
          prop: (w) =>
            Effect.sync(() => {
              const s0 = Arr.getUnsafe(w.suites, 0);
              const f0 = Arr.getUnsafe(s0.breaks, 0);
              const base = toManifest(w);
              const weakFault: Fault = {
                file: f0.file,
                find: f0.find,
                replace: "if (false) return refuse();",
              };
              const weakHead = toManifest(
                replaceFirstInSuite(w, 0, 0, weakFault)
              );

              const validWaiver = makeWaiver({
                suite: s0.path,
                file: f0.file,
                baseFind: f0.find,
                baseReplace: f0.replace,
                headFind: weakFault.find,
                headReplace: weakFault.replace,
              });
              const accepted = evaluateBoth(
                makeInput(base, weakHead, [validWaiver])
              );
              assert.isTrue(
                accepted.accepted,
                JSON.stringify(accepted.findings)
              );
              assert.strictEqual(accepted.waivedFaultCount, 1);

              const paddedReason = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({
                    ...validWaiver,
                    reason: "   valid reason padded   ",
                  }),
                ])
              );
              assert.isFalse(paddedReason.accepted);
              assert.isTrue(codesOf(paddedReason).includes("invalid-waiver"));

              const blankReason = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({ ...validWaiver, reason: "   \t\n  " }),
                ])
              );
              assert.isFalse(blankReason.accepted);
              assert.isTrue(codesOf(blankReason).includes("invalid-waiver"));

              const shortReason = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({ ...validWaiver, reason: "fix" }),
                ])
              );
              assert.isFalse(shortReason.accepted);
              assert.isTrue(codesOf(shortReason).includes("invalid-waiver"));

              const invisibleReason = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({
                    ...validWaiver,
                    reason: "\u200b\u200b\u200b\u200b\u200b\u200b\u200b\u200b",
                  }),
                ])
              );
              assert.isFalse(invisibleReason.accepted);
              assert.isTrue(
                codesOf(invisibleReason).includes("invalid-waiver")
              );

              const placeholderSigner = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({ ...validWaiver, signedOffBy: "TBD" }),
                ])
              );
              assert.isFalse(placeholderSigner.accepted);
              assert.isTrue(
                codesOf(placeholderSigner).includes("invalid-waiver")
              );

              const forgedPin = evaluateBoth(
                makeInput(base, weakHead, [
                  {
                    ...validWaiver,
                    faultPinDigest: sha256Digest("forged-pin"),
                  },
                ])
              );
              assert.isFalse(forgedPin.accepted);
              assert.isTrue(codesOf(forgedPin).includes("forged-waiver"));

              const wildcardWaiver = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({
                    ...validWaiver,
                    file: "src/*",
                  }),
                ])
              );
              assert.isFalse(wildcardWaiver.accepted);
              assert.isTrue(codesOf(wildcardWaiver).includes("invalid-waiver"));

              const wrongHeadWaiver = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: f0.find,
                    baseReplace: f0.replace,
                    headFind: weakFault.find,
                    headReplace: "",
                  }),
                ])
              );
              assert.isFalse(wrongHeadWaiver.accepted);
              assert.deepStrictEqual(codesOf(wrongHeadWaiver), [
                "fault-weakened",
                "stale-waiver",
              ]);

              const altDupWaiver = makeWaiver({
                ...validWaiver,
                reason: "Alternate reason for the same pinned fault waiver",
              });
              const dupWaiverA = evaluateBoth(
                makeInput(base, weakHead, [validWaiver, altDupWaiver])
              );
              const dupWaiverB = evaluateBoth(
                makeInput(base, weakHead, [altDupWaiver, validWaiver])
              );
              assert.isFalse(dupWaiverA.accepted);
              assert.deepStrictEqual(codesOf(dupWaiverA), ["duplicate-waiver"]);
              assert.strictEqual(
                dupWaiverA.verdictDigest,
                dupWaiverB.verdictDigest
              );

              const stale = evaluateBoth(makeInput(base, base, [validWaiver]));
              assert.isFalse(stale.accepted);
              assert.deepStrictEqual(codesOf(stale), ["stale-waiver"]);

              const fullSuiteWaivers = Arr.map(s0.breaks, (b) =>
                makeWaiver({
                  suite: s0.path,
                  file: b.file,
                  baseFind: b.find,
                  baseReplace: b.replace,
                  headFind: null,
                  headReplace: null,
                })
              );
              const removedSuiteWaived = evaluateBoth(
                makeInput(
                  base,
                  toManifest({ suites: Arr.drop(w.suites, 1) }),
                  fullSuiteWaivers
                )
              );
              assert.isTrue(
                removedSuiteWaived.accepted,
                JSON.stringify(removedSuiteWaived.findings)
              );
              const revWaivers = evaluateBoth(
                makeInput(
                  base,
                  toManifest({ suites: Arr.drop(w.suites, 1) }),
                  Arr.reverse(fullSuiteWaivers)
                )
              );
              assert.strictEqual(
                revWaivers.verdictDigest,
                removedSuiteWaived.verdictDigest
              );

              const compileDowngradedHead = toManifest(
                replaceFirstInSuite(w, 0, 0, {
                  ...f0,
                  expectCompileError: true,
                })
              );
              const missingCompileFlagWaiver = makeWaiver({
                suite: s0.path,
                file: f0.file,
                baseFind: f0.find,
                baseReplace: f0.replace,
                headFind: f0.find,
                headReplace: f0.replace,
              });
              const rejectedMissingFlag = evaluateBoth(
                makeInput(base, compileDowngradedHead, [
                  missingCompileFlagWaiver,
                ])
              );
              assert.isFalse(rejectedMissingFlag.accepted);
              assert.deepStrictEqual(codesOf(rejectedMissingFlag), [
                "fault-weakened",
                "stale-waiver",
              ]);

              const forgedCompileFlagWaiver = makeWaiver({
                suite: s0.path,
                file: f0.file,
                baseFind: f0.find,
                baseReplace: f0.replace,
                headFind: f0.find,
                headReplace: f0.replace,
                headExpectCompileError: true,
                faultPinDigest: C.computeFaultWaiverPin({
                  suite: s0.path,
                  file: f0.file,
                  baseFind: f0.find,
                  baseReplace: f0.replace,
                  headFind: f0.find,
                  headReplace: f0.replace,
                  headExpectCompileError: false,
                }),
              });
              const rejectedForgedFlag = evaluateBoth(
                makeInput(base, compileDowngradedHead, [
                  forgedCompileFlagWaiver,
                ])
              );
              assert.isFalse(rejectedForgedFlag.accepted);
              assert.deepStrictEqual(codesOf(rejectedForgedFlag), [
                "fault-weakened",
                "forged-waiver",
              ]);

              const pinnedCompileFlagWaiver = makeWaiver({
                suite: s0.path,
                file: f0.file,
                baseFind: f0.find,
                baseReplace: f0.replace,
                baseExpectCompileError: false,
                headFind: f0.find,
                headReplace: f0.replace,
                headExpectCompileError: true,
              });
              const acceptedCompileFlag = evaluateBoth(
                makeInput(base, compileDowngradedHead, [
                  pinnedCompileFlagWaiver,
                ])
              );
              assert.isTrue(
                acceptedCompileFlag.accepted,
                JSON.stringify(acceptedCompileFlag.findings)
              );

              const baseCompileFault: Fault = {
                ...f0,
                expectCompileError: true,
              };
              const baseWithCompile = toManifest(
                replaceFirstInSuite(w, 0, 0, baseCompileFault)
              );
              const headWithoutFirst = toManifest({
                suites: Arr.map(w.suites, (s, i) =>
                  i === 0 ? { ...s, breaks: Arr.drop(s.breaks, 1) } : s
                ),
              });
              const unpinnedBaseCompileRemoval = evaluateBoth(
                makeInput(baseWithCompile, headWithoutFirst, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: f0.find,
                    baseReplace: f0.replace,
                    headFind: null,
                    headReplace: null,
                  }),
                ])
              );
              assert.isFalse(unpinnedBaseCompileRemoval.accepted);
              assert.deepStrictEqual(codesOf(unpinnedBaseCompileRemoval), [
                "fault-removed",
                "stale-waiver",
              ]);
              const pinnedBaseCompileRemoval = evaluateBoth(
                makeInput(baseWithCompile, headWithoutFirst, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: f0.find,
                    baseReplace: f0.replace,
                    baseExpectCompileError: true,
                    headFind: null,
                    headReplace: null,
                  }),
                ])
              );
              assert.isTrue(
                pinnedBaseCompileRemoval.accepted,
                JSON.stringify(pinnedBaseCompileRemoval.findings)
              );

              const badRemovalHeadFlag = evaluateBoth(
                makeInput(baseWithCompile, headWithoutFirst, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: f0.find,
                    baseReplace: f0.replace,
                    baseExpectCompileError: true,
                    headFind: null,
                    headReplace: null,
                    headExpectCompileError: true,
                  }),
                ])
              );
              assert.isFalse(badRemovalHeadFlag.accepted);
              assert.isTrue(
                codesOf(badRemovalHeadFlag).includes("invalid-waiver")
              );

              const badModNullFlag = evaluateBoth(
                makeInput(base, weakHead, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: f0.find,
                    baseReplace: f0.replace,
                    headFind: weakFault.find,
                    headReplace: weakFault.replace,
                    headExpectCompileError: null,
                  }),
                ])
              );
              assert.isFalse(badModNullFlag.accepted);
              assert.isTrue(codesOf(badModNullFlag).includes("invalid-waiver"));

              const subBase = toManifest(
                replaceFirstInSuite(w, 0, 0, {
                  file: f0.file,
                  find: "items.length < cap",
                  replace: "items.length <= cap",
                })
              );
              const subHead = toManifest(
                replaceFirstInSuite(w, 0, 0, {
                  file: f0.file,
                  find: "items.length < min",
                  replace: "items.length <= min",
                })
              );
              const subModWaived = evaluateBoth(
                makeInput(subBase, subHead, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: "items.length < cap",
                    baseReplace: "items.length <= cap",
                    headFind: "items.length < min",
                    headReplace: "items.length <= min",
                  }),
                ])
              );
              assert.isTrue(
                subModWaived.accepted,
                JSON.stringify(subModWaived.findings)
              );
              const subRemWaived = evaluateBoth(
                makeInput(subBase, subHead, [
                  makeWaiver({
                    suite: s0.path,
                    file: f0.file,
                    baseFind: "items.length < cap",
                    baseReplace: "items.length <= cap",
                    headFind: null,
                    headReplace: null,
                  }),
                ])
              );
              assert.isTrue(
                subRemWaived.accepted,
                JSON.stringify(subRemWaived.findings)
              );

              const partialSuiteRemoved = evaluateBoth(
                makeInput(
                  base,
                  toManifest({ suites: Arr.drop(w.suites, 1) }),
                  Arr.drop(fullSuiteWaivers, 1)
                )
              );
              assert.isFalse(partialSuiteRemoved.accepted);
              assert.deepStrictEqual(codesOf(partialSuiteRemoved), [
                "fault-removed",
                "suite-removed",
              ]);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const narrowProf = C.classifyPlantedFaultStrength({
          find: "a && b",
          replace: "a",
        });
        const tautProf = C.classifyPlantedFaultStrength({
          find: "a && b",
          replace: "a || !a",
        });
        assert.strictEqual(tautProf.kind, "coarse-constant");
        assert.strictEqual(tautProf.preservedConjuncts, 0);
        assert.isBelow(tautProf.tier, narrowProf.tier);
        assert.isBelow(tautProf.score, narrowProf.score);

        const eqReflexProf = C.classifyPlantedFaultStrength({
          find: "lhsVal === rhsVal",
          replace: "(lhsVal) === (lhsVal)",
        });
        const neqReflexProf = C.classifyPlantedFaultStrength({
          find: "lhsVal === rhsVal",
          replace: "lhsVal !== lhsVal",
        });
        assert.strictEqual(eqReflexProf.kind, "coarse-constant");
        assert.strictEqual(neqReflexProf.kind, "coarse-constant");

        for (const nestedExpr of [
          "a || (b || !a)",
          "a && (b && !a)",
          "(a || c) || (b || !a)",
          "a && (b && (c && !a))",
          "a || !(b && a)",
        ]) {
          const prof = C.classifyPlantedFaultStrength({
            find: "a && b",
            replace: nestedExpr,
          });
          assert.strictEqual(prof.kind, "coarse-constant", nestedExpr);
          assert.strictEqual(prof.preservedConjuncts, 0, nestedExpr);
          assert.isBelow(prof.tier, narrowProf.tier, nestedExpr);
          assert.isBelow(prof.score, narrowProf.score, nestedExpr);
        }
        for (const nonTautExpr of [
          "a || (b && !a)",
          "a && (b || !a)",
          "a || (cond ? b || !a : c)",
        ]) {
          const prof = C.classifyPlantedFaultStrength({
            find: "a && b",
            replace: nonTautExpr,
          });
          assert.notStrictEqual(prof.kind, "coarse-constant", nonTautExpr);
        }
      }),
    30_000
  );

  it.effect(
    "pairs equally similar candidates in canonical JSON order",
    () =>
      Effect.gen(function* () {
        const file = FILES[0];
        const find = "x < y";
        const single = (breaks: ReadonlyArray<Fault>): Specs => ({
          mbt: { [SUITES[0]]: { breaks } },
        });
        const refusal = evaluateBoth(
          makeInput(single([{ file, find, replace: "x <= y" }]), {
            mbt: {
              [SUITES[0]]: {
                breaks: [
                  { file, find, replace: "\nx <= y" },
                  { file, find, replace: "0+", expectCompileError: true },
                ],
              },
            },
          })
        );
        assert.isFalse(refusal.accepted);
        assert.deepStrictEqual(codesOf(refusal), ["fault-weakened"]);
        assert.strictEqual(refusal.findings[0]?.headReplace, "0+");

        const seen = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0x0285_1006,
          runs: 400,
          gen: (t) => {
            const used = new Set<string>();
            const fault = (): Fault => {
              const lead = t.pick(["", "\n", "\t", '"', "\\", "!", "é"]) ?? "";
              const tail = t.pick(["", " ", "!", '"', "\\", "\n"]) ?? "";
              const available = Arr.filter(
                ["x <= y", "x", "x y", "0+", "false", "y < x"],
                (body) => !used.has(`${lead}${body}${tail}`)
              );
              const body = Arr.getUnsafe(
                available,
                t.int(0, available.length - 1)
              );
              const replace = `${lead}${body}${tail}`;
              used.add(replace);
              return {
                file,
                find,
                replace,
                ...(t.int(0, 2) === 0 ? { expectCompileError: true } : {}),
              };
            };
            return {
              base: fault(),
              heads: Arr.makeBy(t.int(2, 5), fault),
            };
          },
          prop: ({ base, heads }) =>
            Effect.sync(() => {
              const rivals = Arr.filter(
                heads,
                (h) => h.replace !== base.replace
              );
              assert.isAtLeast(
                new Set(Arr.map(rivals, (r) => r.replace)).size,
                2
              );
              const keyOf = (f: Fault) =>
                JSON.stringify([
                  f.file,
                  f.find,
                  f.replace,
                  f.expectCompileError ?? false,
                ]);
              const ordered = Arr.sort(
                rivals,
                Order.mapInput(Order.String, keyOf)
              );
              const first = ordered[0];
              assert.isDefined(
                first,
                "Expected a rival distinct from the base fault"
              );
              const against = (breaks: ReadonlyArray<Fault>) =>
                evaluateBoth(makeInput(single([base]), single(breaks)));
              const wanted = against([first]);
              const found = against(rivals);
              assert.deepStrictEqual(found.findings, wanted.findings);
              assert.strictEqual(found.accepted, wanted.accepted);
              assert.deepStrictEqual(
                against(Arr.reverse(rivals)).verdictDigest,
                found.verdictDigest
              );
              for (const rival of Arr.drop(ordered, 1))
                if (against([rival]).accepted !== wanted.accepted)
                  seen.add(String(wanted.accepted));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(seen.size, 2);
      }),
    30_000
  );

  it.effect(
    "preserves order invariance, digest determinism, and accepts strengthening",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0285_1001,
          runs: 120,
          gen: (t) => genWorld(t),
          prop: (w) =>
            Effect.sync(() => {
              const base = toManifest(w);
              const reordered = toManifest(reverseOrder(w));
              const same = evaluateBoth(makeInput(base, base));
              assert.isTrue(same.accepted, JSON.stringify(same.findings));
              const named = toManifest({
                suites: Arr.map(w.suites, (s) => ({
                  ...s,
                  breaks: Arr.map(s.breaks, (b, i) => ({
                    ...b,
                    killedBy: `gate refuses case ${i}`,
                  })),
                })),
              });
              assert.deepStrictEqual(
                evaluateBoth(makeInput(base, named)),
                same
              );
              assert.deepStrictEqual(
                evaluateBoth(makeInput(named, base)),
                same
              );
              assert.strictEqual(same.waivedFaultCount, 0);

              const perm = evaluateBoth(makeInput(base, reordered));
              assert.isTrue(perm.accepted, JSON.stringify(perm.findings));
              assert.strictEqual(perm.verdictDigest, same.verdictDigest);
              assert.deepStrictEqual(perm.checkedSuites, same.checkedSuites);

              const revBase = evaluateBoth(makeInput(reordered, base));
              assert.strictEqual(revBase.verdictDigest, same.verdictDigest);

              const s0 = Arr.getUnsafe(w.suites, 0);
              const f0 = Arr.getUnsafe(s0.breaks, 0);
              const addedHead = toManifest({
                suites: Arr.map(w.suites, (s, i) =>
                  i === 0
                    ? {
                        ...s,
                        breaks: [
                          ...s.breaks,
                          {
                            file: f0.file,
                            find: "extraGuard >= 1",
                            replace: "extraGuard > 1",
                          },
                        ],
                      }
                    : s
                ),
              });
              const added = evaluateBoth(makeInput(base, addedHead));
              assert.isTrue(added.accepted, JSON.stringify(added.findings));
              assert.strictEqual(added.headFaultCount, same.baseFaultCount + 1);

              const weakBase = toManifest(
                replaceFirstInSuite(w, 0, 0, {
                  file: f0.file,
                  find: "if (check_a && check_b) return err();",
                  replace: "if (false) return err();",
                })
              );
              const strongHead = toManifest(
                replaceFirstInSuite(w, 0, 0, {
                  file: f0.file,
                  find: "if (check_a && check_b) return err();",
                  replace: "if (check_a) return err();",
                })
              );
              const strengthened = evaluateBoth(
                makeInput(weakBase, strongHead)
              );
              assert.isTrue(
                strengthened.accepted,
                JSON.stringify(strengthened.findings)
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "accepts this repository's own specs.json unchanged and rejects removing or weakening any suite",
    () =>
      Effect.gen(function* () {
        const specsRaw = fs.readFileSync(
          path.join(REPO_ROOT, "specs.json"),
          "utf8"
        );
        const same = C.evaluateFaultStrengthDiffSpecsJson({
          baseSpecsJson: specsRaw,
          headSpecsJson: specsRaw,
        });
        assert.isTrue(same.accepted, JSON.stringify(same.findings));
        assert.isAtLeast(same.baseFaultCount, 2319);
        assert.strictEqual(same.headFaultCount, same.baseFaultCount);

        const specs = yield* Effect.fromResult(
          C.decodeFaultStrengthSpecsJson(specsRaw)
        );
        const mbt = specs.mbt ?? {};
        const suiteKeys = Rec.keys(mbt);
        const verdict = yield* checkTape({
          seed: 0x0285_1005,
          runs: 8,
          gen: (t) => t.pick(suiteKeys) ?? "",
          prop: (suite) =>
            Effect.sync(() => {
              const dropped = C.evaluateFaultStrengthDiff(
                makeInput(specs, {
                  ...specs,
                  mbt: Rec.remove(mbt, suite),
                })
              );
              assert.isFalse(dropped.accepted);
              assert.isTrue(codesOf(dropped).includes("suite-removed"));
              assert.isTrue(codesOf(dropped).includes("fault-removed"));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );
});
