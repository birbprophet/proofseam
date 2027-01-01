import * as Arr from "effect/Array";

import { isPlainRecord } from "../seam-value.ts";
import { kit } from "../text.ts";
import {
  MAX_HOST_PREMISE_JSON_DEPTH,
  MAX_HOST_PREMISE_RAW_ITEMS,
  MAX_HOST_PREMISE_SOURCE_CHARS,
  MAX_HOST_PREMISE_SOURCE_PATH_LENGTH,
  MAX_HOST_PREMISE_SOURCES,
  sortStrings,
  STANDARD_AXIOM_SET,
  STRICT_OBS_EXPR_RE,
  STRICT_VIEW_DROPPED_RE,
  STRICT_VIEW_EXPR_RE,
} from "./constants.ts";
import type { CatalogEntryShape } from "./constraints.ts";
import type {
  HostPremiseWitnessFinding,
  HostPremiseWitnessSource,
  RefinementObservationSpec,
} from "./schema.ts";

export interface DischargeClosureReport {
  readonly circular: boolean;
  readonly missing: ReadonlyArray<string>;
  readonly unverified: ReadonlyArray<string>;
  readonly sorry: ReadonlyArray<string>;
  readonly badAxioms: ReadonlyArray<readonly [string, ReadonlyArray<string>]>;
}

const walkRawValueGuard = (
  value: unknown,
  depth: number,
  pathLabel: string,
  errors: Array<string>,
  isForbiddenKey: (key: string) => boolean
): void => {
  if (depth > MAX_HOST_PREMISE_JSON_DEPTH) {
    errors.push(
      `nesting depth exceeds ${String(MAX_HOST_PREMISE_JSON_DEPTH)} at ${pathLabel}`
    );
    return;
  }
  if (Arr.isArray(value)) {
    if (value.length > MAX_HOST_PREMISE_RAW_ITEMS) {
      errors.push(
        `array length ${String(value.length)} exceeds cap ${String(MAX_HOST_PREMISE_RAW_ITEMS)} at ${pathLabel}`
      );
      return;
    }
    for (let i = 0; i < value.length; i += 1) {
      walkRawValueGuard(
        value[i],
        depth + 1,
        `${pathLabel}[${String(i)}]`,
        errors,
        isForbiddenKey
      );
    }
    return;
  }
  if (typeof value === "object" && value !== null) {
    if (!isPlainRecord(value)) {
      errors.push(`non-plain object at ${pathLabel}`);
      return;
    }
    const keys = sortStrings(Object.getOwnPropertyNames(value));
    for (const key of keys) {
      if (isForbiddenKey(key)) {
        errors.push(
          `forbidden prototype-pollution key "${key}" at ${pathLabel}`
        );
        continue;
      }
      walkRawValueGuard(
        value[key],
        depth + 1,
        `${pathLabel}.${key}`,
        errors,
        isForbiddenKey
      );
    }
    return;
  }
  if (
    typeof value === "number" &&
    (!Number.isFinite(value) || Object.is(value, -0))
  ) {
    errors.push(`non-exact or non-finite number at ${pathLabel}`);
  }
};

const walkSourcesBounds = (
  sources: ReadonlyArray<HostPremiseWitnessSource>,
  formatMessages: (messages: ReadonlyArray<string>) => string,
  onPath: (
    seenPaths: Set<string>,
    srcPath: string,
    errors: Array<string>
  ) => void
): string | null => {
  if (!Arr.isArray(sources)) return "Sources must be an array";
  if (sources.length > MAX_HOST_PREMISE_SOURCES)
    return `Sources count ${String(sources.length)} exceeds cap ${String(MAX_HOST_PREMISE_SOURCES)}`;
  const errors: Array<string> = [];
  const seenPaths = new Set<string>();
  for (let i = 0; i < sources.length; i += 1) {
    const s: unknown = sources[i];
    if (!isPlainRecord(s)) {
      errors.push(`Source entry ${String(i)} must be an object`);
      continue;
    }
    const srcPath = s["path"];
    if (typeof srcPath !== "string") {
      errors.push(`Source entry ${String(i)} path must be a string`);
      continue;
    }
    if (srcPath.length > MAX_HOST_PREMISE_SOURCE_PATH_LENGTH) {
      errors.push(
        `Source entry ${String(i)} path exceeds cap ${String(MAX_HOST_PREMISE_SOURCE_PATH_LENGTH)}`
      );
    }
    onPath(seenPaths, srcPath, errors);
    const srcContent = s["content"];
    if (srcContent !== null && typeof srcContent !== "string") {
      errors.push(`Source entry ${String(i)} content must be a string or null`);
      continue;
    }
    if (
      typeof srcContent === "string" &&
      srcContent.length > MAX_HOST_PREMISE_SOURCE_CHARS
    ) {
      errors.push(
        `Source entry ${String(i)} content exceeds cap ${String(MAX_HOST_PREMISE_SOURCE_CHARS)}`
      );
    }
  }
  return errors.length === 0 ? null : formatMessages(errors);
};

const walkDischargeClosure = (
  startTheorem: string,
  refinementTheorem: string,
  catalogMap: ReadonlyMap<string, CatalogEntryShape>,
  duplicateCatalogIds: ReadonlySet<string>,
  forDeps: (deps: ReadonlyArray<string>, onDep: (dep: string) => void) => void
): DischargeClosureReport => {
  if (startTheorem === refinementTheorem) {
    return {
      circular: true,
      missing: [],
      unverified: [],
      sorry: [],
      badAxioms: [],
    };
  }
  let circular = false;
  const missing = new Set<string>();
  const unverified = new Set<string>();
  const sorry = new Set<string>();
  const badAxioms = new Map<string, ReadonlyArray<string>>();
  const visited = new Set<string>();
  const active = new Set<string>();
  const stack: Array<{ readonly name: string; readonly exit: boolean }> = [
    { name: startTheorem, exit: false },
  ];
  while (stack.length > 0) {
    const frame = stack.pop();
    if (frame === undefined) break;
    if (frame.exit) {
      active.delete(frame.name);
      visited.add(frame.name);
      continue;
    }
    if (frame.name === refinementTheorem || active.has(frame.name)) {
      circular = true;
      continue;
    }
    if (visited.has(frame.name)) continue;
    const entry = catalogMap.get(frame.name);
    if (entry === undefined) {
      if (!duplicateCatalogIds.has(frame.name)) missing.add(frame.name);
      visited.add(frame.name);
      continue;
    }
    if (frame.name !== startTheorem) {
      if (!entry.verified) unverified.add(entry.theorem);
      const hasSorryAxiom = Arr.some(
        entry.axioms,
        (ax) => ax === "sorryAx" || ax === "admit"
      );
      if (entry.usesSorry || hasSorryAxiom) sorry.add(entry.theorem);
      const bad = sortStrings(
        Arr.dedupe(
          Arr.filter(
            entry.axioms,
            (ax) =>
              ax !== "sorryAx" && ax !== "admit" && !STANDARD_AXIOM_SET.has(ax)
          )
        )
      );
      if (bad.length > 0) badAxioms.set(entry.theorem, bad);
    }
    active.add(frame.name);
    stack.push({ name: frame.name, exit: true });
    if (entry.dependsOn !== undefined) {
      forDeps(entry.dependsOn, (dep) => {
        if (dep === refinementTheorem || active.has(dep)) {
          circular = true;
          return;
        }
        if (!visited.has(dep)) stack.push({ name: dep, exit: false });
      });
    }
  }
  return {
    circular,
    missing: sortStrings(Arr.fromIterable(missing)),
    unverified: sortStrings(Arr.fromIterable(unverified)),
    sorry: sortStrings(Arr.fromIterable(sorry)),
    badAxioms: kit.sortBy(
      Arr.fromIterable(badAxioms.entries()),
      ([name]) => name
    ),
  };
};

const checkLhsExprDetails = (
  theoremName: string,
  expectedLoweredVar: string,
  abstractVar: string,
  observedLhs: RefinementObservationSpec,
  lhsExprNorm: string,
  violations: Array<HostPremiseWitnessFinding>
): boolean => {
  let intact = true;
  const lhsExprMatch = STRICT_VIEW_EXPR_RE.exec(lhsExprNorm);
  if (lhsExprMatch !== null) {
    const vmVar = lhsExprMatch[1] ?? "";
    const vmPhase = lhsExprMatch[2] ?? "";
    if (
      vmVar !== observedLhs.stateVar ||
      vmVar === abstractVar ||
      vmVar !== expectedLoweredVar
    ) {
      intact = false;
      violations.push({
        code: "refinement-target-weakened",
        theorem: theoremName,
        subject: "observedLhs.expression",
        message: `observedLhs expression observes 'view ${vmVar} ${vmPhase}' instead of lowered state '${expectedLoweredVar}'`,
      });
    }
    if (vmPhase !== observedLhs.phase || vmPhase !== "after") {
      intact = false;
      violations.push({
        code: "refinement-target-dropped-post-state",
        theorem: theoremName,
        subject: "observedLhs.expression",
        message: `observedLhs expression observes phase '${vmPhase}' instead of 'after'`,
      });
    }
    return intact;
  }
  const droppedMatch = STRICT_VIEW_DROPPED_RE.exec(lhsExprNorm);
  if (droppedMatch !== null && observedLhs.phase === "dropped") {
    const droppedVar = droppedMatch[1] ?? "";
    if (
      droppedVar !== observedLhs.stateVar ||
      droppedVar === abstractVar ||
      droppedVar !== expectedLoweredVar
    ) {
      intact = false;
      violations.push({
        code: "refinement-target-weakened",
        theorem: theoremName,
        subject: "observedLhs.expression",
        message: `observedLhs expression observes 'view ${droppedVar}' instead of lowered state '${expectedLoweredVar}'`,
      });
    }
    return intact;
  }
  violations.push({
    code: "refinement-target-signature-mismatch",
    theorem: theoremName,
    subject: "observedLhs.expression",
    message: `observedLhs expression '${observedLhs.expression}' is not a recognized 'view <var> <phase>' observation`,
  });
  return false;
};

const checkRhsExprDetails = (
  theoremName: string,
  abstractVar: string,
  observedLhs: RefinementObservationSpec | undefined,
  observedRhs: RefinementObservationSpec,
  lhsExprNorm: string,
  rhsExprNorm: string,
  violations: Array<HostPremiseWitnessFinding>
): boolean => {
  let intact = true;
  if (observedRhs.phase === "dropped" || observedRhs.phase === "before") {
    intact = false;
    violations.push({
      code: "refinement-target-dropped-post-state",
      theorem: theoremName,
      subject: "observedRhs",
      message: `Refinement theorem ${theoremName} drops post-state observation on observedRhs (phase '${observedRhs.phase}')`,
    });
  }
  const rhsExprMatch = STRICT_OBS_EXPR_RE.exec(rhsExprNorm);
  if (rhsExprMatch !== null) {
    const rhsVar = rhsExprMatch[2] ?? "";
    const rhsPhase = rhsExprMatch[3] ?? "";
    if (rhsVar !== observedRhs.stateVar || rhsVar !== abstractVar) {
      intact = false;
      violations.push({
        code: "refinement-target-weakened",
        theorem: theoremName,
        subject: "observedRhs.expression",
        message: `observedRhs expression observes state '${rhsVar}' instead of abstract state '${abstractVar}'`,
      });
    }
    if (rhsPhase !== observedRhs.phase || rhsPhase !== "after") {
      intact = false;
      violations.push({
        code: "refinement-target-dropped-post-state",
        theorem: theoremName,
        subject: "observedRhs.expression",
        message: `observedRhs expression observes phase '${rhsPhase}' instead of 'after'`,
      });
    }
  } else if (observedRhs.phase !== "dropped") {
    intact = false;
    violations.push({
      code: "refinement-target-signature-mismatch",
      theorem: theoremName,
      subject: "observedRhs.expression",
      message: `observedRhs expression '${observedRhs.expression}' is not a recognized '<fn> <var> <phase>' observation`,
    });
  }
  if (
    observedLhs !== undefined &&
    (lhsExprNorm === rhsExprNorm ||
      (observedLhs.stateRole === observedRhs.stateRole &&
        observedLhs.stateVar === observedRhs.stateVar &&
        observedLhs.phase === observedRhs.phase))
  ) {
    intact = false;
    violations.push({
      code: "refinement-target-tautological",
      theorem: theoremName,
      subject: "target",
      message: `Refinement theorem ${theoremName} tautologically equates '${observedLhs.expression}' with '${observedRhs.expression}'`,
    });
  }
  return intact;
};

const checkConclusionTail = (args: {
  readonly theoremName: string;
  readonly abstractVar: string;
  readonly observedLhs: RefinementObservationSpec | undefined;
  readonly observedRhs: RefinementObservationSpec | undefined;
  readonly rawLhs: string;
  readonly rawRhs: string;
  readonly lhsNorm: string;
  readonly rhsNorm: string;
  readonly lhsExprNorm: string;
  readonly rhsExprNorm: string;
  readonly isTautology: boolean;
  readonly lhsViewViolation: boolean;
  readonly violations: Array<HostPremiseWitnessFinding>;
}): boolean => {
  const {
    theoremName,
    abstractVar,
    observedLhs,
    observedRhs,
    rawLhs,
    rawRhs,
    lhsNorm,
    rhsNorm,
    lhsExprNorm,
    rhsExprNorm,
    isTautology,
    lhsViewViolation,
    violations,
  } = args;
  let intact = true;
  if (observedLhs !== undefined) {
    const lhsMatchesDeclared = lhsNorm === lhsExprNorm;
    const lhsRecognized =
      STRICT_VIEW_EXPR_RE.test(lhsNorm) ||
      (observedLhs.phase === "dropped" && STRICT_VIEW_DROPPED_RE.test(lhsNorm));
    if (!lhsMatchesDeclared && !lhsViewViolation) {
      intact = false;
      violations.push({
        code: "refinement-target-signature-mismatch",
        theorem: theoremName,
        subject: "conclusionSignature",
        message: `Conclusion LHS '${rawLhs}' does not match declared observedLhs '${observedLhs.expression}'`,
      });
    } else if (!lhsRecognized && !lhsViewViolation) {
      intact = false;
      violations.push({
        code: "refinement-target-signature-mismatch",
        theorem: theoremName,
        subject: "conclusionSignature",
        message: `Conclusion LHS '${rawLhs}' is not a recognized 'view <var> <phase>' observation`,
      });
    }
  }
  if (observedRhs !== undefined) {
    const rhsMatchesDeclared = rhsNorm === rhsExprNorm;
    const rhsRecognized =
      STRICT_OBS_EXPR_RE.test(rhsNorm) || observedRhs.phase === "dropped";
    if (!rhsMatchesDeclared) {
      intact = false;
      violations.push({
        code: "refinement-target-signature-mismatch",
        theorem: theoremName,
        subject: "conclusionSignature",
        message: `Conclusion RHS '${rawRhs}' does not match declared observedRhs '${observedRhs.expression}'`,
      });
    } else if (!rhsRecognized) {
      intact = false;
      violations.push({
        code: "refinement-target-signature-mismatch",
        theorem: theoremName,
        subject: "conclusionSignature",
        message: `Conclusion RHS '${rawRhs}' is not a recognized '<fn> <var> <phase>' observation`,
      });
    }
  } else if (!isTautology) {
    const rhsMatch = STRICT_OBS_EXPR_RE.exec(rhsNorm);
    if (rhsMatch === null) {
      intact = false;
      violations.push({
        code: "refinement-target-signature-mismatch",
        theorem: theoremName,
        subject: "conclusionSignature",
        message: `Conclusion RHS '${rawRhs}' is not a recognized '<fn> <var> <phase>' observation`,
      });
    } else {
      const rhsPhase = rhsMatch[3] ?? "";
      if (rhsPhase !== "after") {
        intact = false;
        violations.push({
          code: "refinement-target-dropped-post-state",
          theorem: theoremName,
          subject: "conclusionSignature",
          message: `Conclusion RHS drops 'after' phase ('${rawRhs}')`,
        });
      }
      const rhsVar = rhsMatch[2] ?? "";
      if (
        observedLhs !== undefined &&
        lhsNorm === lhsExprNorm &&
        rhsVar !== abstractVar
      ) {
        intact = false;
        violations.push({
          code: "refinement-target-weakened",
          theorem: theoremName,
          subject: "conclusionSignature",
          message: `Conclusion RHS observes state '${rhsVar}' instead of abstract state '${abstractVar}'`,
        });
      }
    }
  }
  return intact;
};

const refReporter = (
  violations: Array<HostPremiseWitnessFinding>,
  theoremName: string
) => ({
  missingTarget: () =>
    violations.push({
      code: "refinement-target-missing",
      theorem: theoremName,
      subject: "<target>",
      message: `Refinement theorem ${theoremName} omits its target observation specification`,
    }),
  sameVar: (low: string, abs: string) =>
    violations.push({
      code: "refinement-target-weakened",
      theorem: theoremName,
      subject: "target",
      message: `Lowered variable ${low} must be distinct from abstract variable ${abs}`,
    }),
  missingLhs: () =>
    violations.push({
      code: "refinement-target-missing",
      theorem: theoremName,
      subject: "observedLhs",
      message: `Refinement theorem ${theoremName} omits observedLhs on the lowered state`,
    }),
  weakLhs: (lhs: RefinementObservationSpec, low: string) =>
    violations.push({
      code: "refinement-target-weakened",
      theorem: theoremName,
      subject: "observedLhs",
      message: `Refinement theorem ${theoremName} weakens observedLhs to ${lhs.stateRole} state '${lhs.stateVar}' instead of lowered state '${low}'`,
    }),
  dropLhs: (phase: string) =>
    violations.push({
      code: "refinement-target-dropped-post-state",
      theorem: theoremName,
      subject: "observedLhs",
      message: `Refinement theorem ${theoremName} drops post-state observation on observedLhs (phase '${phase}')`,
    }),
  weakRhsRole: (rhs: RefinementObservationSpec, abs: string) =>
    violations.push({
      code: "refinement-target-weakened",
      theorem: theoremName,
      subject: "observedRhs",
      message: `Refinement theorem ${theoremName} weakens observedRhs to ${rhs.stateRole} state '${rhs.stateVar}' instead of abstract state '${abs}'`,
    }),
  weakRhsVar: (rhsVar: string, abs: string) =>
    violations.push({
      code: "refinement-target-weakened",
      theorem: theoremName,
      subject: "observedRhs",
      message: `Refinement theorem ${theoremName} observes RHS state '${rhsVar}' instead of abstract state '${abs}'`,
    }),
  badEqSig: (sig: string) =>
    violations.push({
      code: "refinement-target-signature-mismatch",
      theorem: theoremName,
      subject: "conclusionSignature",
      message: `Conclusion signature '${sig}' is not a recognized top-level equality`,
    }),
  tautSig: (lhsNorm: string) =>
    violations.push({
      code: "refinement-target-tautological",
      theorem: theoremName,
      subject: "conclusionSignature",
      message: `Conclusion signature tautologically equates '${lhsNorm}' to itself`,
    }),
  weakView: (low: string, vmVar: string, vmPhase: string) =>
    violations.push({
      code: "refinement-target-weakened",
      theorem: theoremName,
      subject: "conclusionSignature",
      message: `Conclusion LHS weakens target from '${low}' to 'view ${vmVar} ${vmPhase}'`,
    }),
  dropView: (vmVar: string, vmPhase: string) =>
    violations.push({
      code: "refinement-target-dropped-post-state",
      theorem: theoremName,
      subject: "conclusionSignature",
      message: `Conclusion LHS drops 'after' phase ('view ${vmVar} ${vmPhase}')`,
    }),
});

export const refinementOps = {
  checkConclusionTail,
  checkLhsExprDetails,
  checkRhsExprDetails,
  refReporter,
  walkDischargeClosure,
  walkRawValueGuard,
  walkSourcesBounds,
};
