import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns, type Tape } from "../tape-replay.ts";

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

const evaluateBoth = (input: DiffInput): C.FaultStrengthDiffVerdict => {
  const verdict = C.evaluateFaultStrengthDiff(input);
  const raw = S.encodeSync(S.fromJsonString(C.FaultStrengthDiffInput))(input);
  assert.deepStrictEqual(C.evaluateFaultStrengthDiffJson(raw), verdict);
  const specsVerdict = C.evaluateFaultStrengthDiffSpecsJson({
    baseSpecsJson: JSON.stringify(input.baseSpecs),
    headSpecsJson: JSON.stringify(input.headSpecs),
    ...(input.waivers === undefined ? {} : { waivers: input.waivers }),
  });
  assert.deepStrictEqual(specsVerdict, verdict);
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.FaultStrengthDiffVerdict)(verdict))
  );
  return verdict;
};

const makeWaiver = (pin: {
  readonly suite: string;
  readonly file: string;
  readonly baseFind: string;
  readonly baseReplace: string;
  readonly headFind: string | null;
  readonly headReplace: string | null;
  readonly reason?: string;
  readonly signedOffBy?: string;
  readonly faultPinDigest?: string;
}): Waiver => ({
  suite: pin.suite,
  file: pin.file,
  baseFind: pin.baseFind,
  baseReplace: pin.baseReplace,
  headFind: pin.headFind,
  headReplace: pin.headReplace,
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

const genWorld = (t: Tape): GeneratedWorld => {
  const count = t.int(2, 3);
  return {
    suites: Arr.makeBy(count, (si) => {
      const suitePath = Arr.getUnsafe(SUITES, si);
      const file = Arr.getUnsafe(FILES, si);
      const all = faultTemplates(file, si + t.int(0, 50) * 10);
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
];

describe("fault-strength-diff MBT", () => {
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
                    faultPinDigest: C.sha256Digest("forged-pin"),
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
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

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
