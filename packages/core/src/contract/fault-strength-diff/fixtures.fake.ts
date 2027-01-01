import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import type { Tape } from "../../tape-replay.fake.ts";
import * as C from "../fault-strength-diff.ts";

type DiffInput = C.FaultStrengthDiffInput;
export type Specs = C.FaultStrengthSpecsManifest;
export type Fault = C.PlantedFault;
type Waiver = C.FaultStrengthWaiver;
type Code = C.FaultStrengthViolationCode;

export const REPO_ROOT = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../../../../.."
);

export const FILES = ["src/guard.ts", "src/eval.ts", "src/verify.ts"] as const;
export const SUITES = [
  "test/guard.mbt.test.ts",
  "test/eval.mbt.test.ts",
  "test/verify.mbt.test.ts",
] as const;

export const codesOf = (v: C.FaultStrengthDiffVerdict): ReadonlyArray<Code> =>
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

export const evaluateBoth = (input: DiffInput): C.FaultStrengthDiffVerdict => {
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

export const makeWaiver = (pin: {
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

export interface GeneratedWorld {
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

export const genWorld = (t: Tape): GeneratedWorld => {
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

export const toManifest = (w: GeneratedWorld): Specs => ({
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

export const reverseOrder = (w: GeneratedWorld): GeneratedWorld => ({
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

export interface ScenarioCase {
  readonly name: string;
  readonly build: (w: GeneratedWorld) => ScenarioOutcome;
}

export const faultDiffOps = { makeInput, replaceFirstInSuite };
