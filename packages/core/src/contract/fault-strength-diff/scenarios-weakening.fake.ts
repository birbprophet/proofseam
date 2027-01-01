import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import {
  type Fault,
  faultDiffOps,
  type GeneratedWorld,
  type ScenarioCase,
  toManifest,
} from "./fixtures.fake.ts";

const { makeInput, replaceFirstInSuite } = faultDiffOps;

export const WEAKENING_SCENARIOS: ReadonlyArray<ScenarioCase> = [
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
];
