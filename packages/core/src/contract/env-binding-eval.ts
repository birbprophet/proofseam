import * as Arr from "effect/Array";
import type * as S from "effect/Schema";

import {
  type DeployWrapperBinding,
  type DeployWrapperScript,
  ENV_BINDING_SCHEMA_VERSION,
  type EnvBindingFinding,
  type EnvBindingKind,
  type EnvBindingLayer,
  type EnvBindingSource,
  type EnvBindingTotals,
  type EnvBindingVerdict,
  type EnvBindingViolationCode,
  envSchemaOps,
  type WorkerRuntimeBinding,
} from "./env-binding-schema.ts";
import { canonicalJson } from "./receipt.ts";
import { isNonBlankWellFormed } from "./seam-value.ts";
import { digestOf, type Sha256Digest as H, kit } from "./text.ts";

const sc = envSchemaOps;

export interface WrapperEntry {
  readonly record: DeployWrapperScript;
  readonly bindings: ReadonlyMap<string, DeployWrapperBinding>;
  readonly allowlist: ReadonlySet<string>;
  readonly denylist: ReadonlySet<string>;
  readonly unsetNames: ReadonlySet<string>;
}

export interface VerdictBody {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedBindings: ReadonlyArray<string>;
  readonly checkedWrappers: ReadonlyArray<string>;
  readonly totals: EnvBindingTotals;
  readonly violations: ReadonlyArray<EnvBindingFinding>;
}

const sealVerdict = (
  body: VerdictBody,
  violations: ReadonlyArray<EnvBindingFinding>,
  accepted: boolean
): EnvBindingVerdict => {
  const sealed = {
    schemaVersion: ENV_BINDING_SCHEMA_VERSION,
    seamId: isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>",
    accepted,
    inputDigest: body.inputDigest,
    sourcesDigest: body.sourcesDigest,
    checkedBindings: sc.sortStrings(Arr.dedupe(body.checkedBindings)),
    checkedWrappers: sc.sortStrings(Arr.dedupe(body.checkedWrappers)),
    totals: body.totals,
    violations,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("env-binding-verdict/1", [
      canonicalJson({
        ...sealed,
        totals: { ...sealed.totals },
        violations: Arr.map(violations, (v) => ({ ...v })),
      }),
    ]),
  };
};

const refuseBody = (message: string, seamId: string) => ({
  seamId,
  inputDigest: null,
  sourcesDigest: null,
  checkedBindings: [] as ReadonlyArray<string>,
  checkedWrappers: [] as ReadonlyArray<string>,
  totals: sc.EMPTY_TOTALS,
  violations: [
    {
      code: "invalid-input" as const,
      layer: "input" as const,
      binding: "<input>",
      message: isNonBlankWellFormed(message)
        ? message
        : "Env binding input was refused",
    },
  ],
});

const pushSimple = (
  violations: Array<EnvBindingFinding>,
  code: EnvBindingViolationCode,
  layer: EnvBindingLayer,
  binding: string,
  message: string,
  extra?: {
    readonly wrapperId?: string | undefined;
    readonly expectedKind?: EnvBindingKind | undefined;
    readonly observedKind?: EnvBindingKind | undefined;
  }
): void => {
  violations.push({
    code,
    layer,
    binding,
    ...(extra?.wrapperId === undefined ? {} : { wrapperId: extra.wrapperId }),
    ...(extra?.expectedKind === undefined
      ? {}
      : { expectedKind: extra.expectedKind }),
    ...(extra?.observedKind === undefined
      ? {}
      : { observedKind: extra.observedKind }),
    message,
  });
};

const pushDefOff = (
  violations: Array<EnvBindingFinding>,
  b: WorkerRuntimeBinding,
  tag:
    | "ambig"
    | "def-on"
    | "false"
    | "truthy"
    | "missing-flag"
    | "missing-beh"
    | "bad-beh"
): void => {
  const map: Record<typeof tag, readonly [EnvBindingViolationCode, string]> = {
    ambig: [
      "ambiguous-unset-behavior",
      `Binding ${b.name} has ambiguous or unset behavior (${String(b.unsetBehavior)})`,
    ],
    "def-on": [
      "default-off-violated",
      `Binding ${b.name} defaults ON when unset`,
    ],
    false: [
      "default-off-violated",
      `Binding ${b.name} declares defaultOffWhenUnset=false`,
    ],
    truthy: [
      "truthy-default-expression",
      `Binding ${b.name} has truthy or unverified default expression: ${String(b.defaultExpression)}`,
    ],
    "missing-flag": [
      "default-off-missing",
      `Binding ${b.name} must explicitly declare defaultOffWhenUnset=true`,
    ],
    "missing-beh": [
      "default-off-missing",
      `Binding ${b.name} must explicitly declare unsetBehavior="default-off"`,
    ],
    "bad-beh": [
      "default-off-violated",
      `Binding ${b.name} must use unsetBehavior="default-off" instead of ${String(b.unsetBehavior)}`,
    ],
  };
  const [code, msg] = map[tag];
  pushSimple(violations, code, "worker-runtime", b.name, msg, {
    expectedKind: b.kind,
  });
};

const sortSources = (sources: ReadonlyArray<EnvBindingSource>) =>
  kit.sortBy(sources, (s) =>
    canonicalJson([
      s.path,
      s.content === null ? null : sc.digestSourceContent(s.content),
    ])
  );

const forEachSymbolBinding = (
  input: {
    readonly runtimeBindings: ReadonlyArray<{
      readonly name: string;
      readonly sourcePath?: string | undefined;
      readonly symbol?: string | undefined;
    }>;
    readonly stackBindings: ReadonlyArray<{
      readonly name: string;
      readonly sourcePath?: string | undefined;
      readonly symbol?: string | undefined;
    }>;
    readonly secretGrants: ReadonlyArray<{
      readonly name: string;
      readonly sourcePath?: string | undefined;
      readonly symbol?: string | undefined;
    }>;
  },
  fn: (
    layer: EnvBindingLayer,
    binding: string,
    filePath: string | undefined,
    symbol: string | undefined
  ) => void
): void => {
  for (const b of input.runtimeBindings)
    fn("worker-runtime", b.name, b.sourcePath, b.symbol);
  for (const b of input.stackBindings)
    fn("stack-iac", b.name, b.sourcePath, b.symbol);
  for (const g of input.secretGrants)
    fn("secret-grant", g.name, g.sourcePath, g.symbol);
};

const collectDeclaredNames = (
  runtimeBindings: ReadonlyArray<{ readonly name: string }>,
  stackBindings: ReadonlyArray<{ readonly name: string }>
): ReadonlyArray<string> =>
  sc.sortStrings(
    Arr.dedupe([
      ...Arr.map(runtimeBindings, (b) => b.name),
      ...Arr.map(stackBindings, (b) => b.name),
    ])
  );

const createEvalCtx = (violations: Array<EnvBindingFinding>) => ({
  empty: (
    code:
      | "empty-runtime-bindings"
      | "empty-stack-bindings"
      | "empty-deploy-wrappers",
    layer: "worker-runtime" | "stack-iac" | "deploy-wrapper",
    field: string
  ) =>
    pushSimple(
      violations,
      code,
      layer,
      "<layer>",
      `${field} must not be empty`
    ),
  dup: (layer: EnvBindingLayer, name: string, wrapperId?: string) => {
    let msg = `Duplicate binding ${name} in ${layer}`;
    if (wrapperId !== undefined) {
      msg = `Duplicate binding ${name} in deploy wrapper ${wrapperId}`;
    } else if (layer === "secret-grant") {
      msg = `Duplicate secret grant ${name} in secret-grant`;
    }
    pushSimple(violations, "duplicate-binding", layer, name, msg, {
      wrapperId,
    });
  },
  dupWrap: (wrapperId: string) =>
    pushSimple(
      violations,
      "duplicate-wrapper",
      "deploy-wrapper",
      wrapperId,
      `Duplicate deploy wrapper ${wrapperId}`,
      { wrapperId }
    ),
  stackUnset: (name: string, kind: EnvBindingKind) =>
    pushSimple(
      violations,
      "missing-in-stack-iac",
      "stack-iac",
      name,
      `Binding ${name} is declared with source="unset" in stack-iac`,
      { expectedKind: kind }
    ),
  missingRt: (name: string, kind: EnvBindingKind) =>
    pushSimple(
      violations,
      "missing-in-worker-runtime",
      "worker-runtime",
      name,
      `Binding ${name} is declared in stack-iac but missing from worker-runtime`,
      { expectedKind: kind }
    ),
  missingSt: (name: string, kind: EnvBindingKind) =>
    pushSimple(
      violations,
      "missing-in-stack-iac",
      "stack-iac",
      name,
      `Binding ${name} is declared in worker-runtime but missing from stack-iac`,
      { expectedKind: kind }
    ),
  orphanWrap: (name: string) => {
    pushSimple(
      violations,
      "missing-in-worker-runtime",
      "worker-runtime",
      name,
      `Binding ${name} is referenced in a deploy wrapper but missing from worker-runtime`
    );
    pushSimple(
      violations,
      "missing-in-stack-iac",
      "stack-iac",
      name,
      `Binding ${name} is referenced in a deploy wrapper but missing from stack-iac`
    );
  },
  kindDiff: (name: string, rtKind: EnvBindingKind, stKind: EnvBindingKind) =>
    pushSimple(
      violations,
      "kind-mismatch",
      "stack-iac",
      name,
      `Binding ${name} kind mismatch: worker-runtime declares ${rtKind} but stack-iac declares ${stKind}`,
      { expectedKind: rtKind, observedKind: stKind }
    ),
  secretDenied: (name: string) =>
    pushSimple(
      violations,
      "secret-grant-denied",
      "secret-grant",
      name,
      `Secret binding ${name} is denied in secret-grant policy`,
      { expectedKind: "secret" }
    ),
  wrapKind: (
    name: string,
    wrapperId: string,
    expectedKind: EnvBindingKind,
    observedKind: EnvBindingKind
  ) =>
    pushSimple(
      violations,
      "kind-mismatch",
      "deploy-wrapper",
      name,
      `Binding ${name} kind mismatch in wrapper ${wrapperId}: expected ${expectedKind} but got ${observedKind}`,
      { wrapperId, expectedKind, observedKind }
    ),
  wrapMsg: (
    tag: "strip" | "allow" | "scrub" | "omit",
    name: string,
    wrapperId: string,
    expectedKind: EnvBindingKind
  ) => {
    const code: EnvBindingViolationCode =
      tag === "omit" ? "missing-in-deploy-wrapper" : "wrapper-silent-strip";
    let msg = `Binding ${name} is omitted in deploy wrapper ${wrapperId}`;
    if (tag === "strip") {
      msg = `Deploy wrapper ${wrapperId} strips or unsets binding ${name}`;
    } else if (tag === "allow") {
      msg = `Deploy wrapper ${wrapperId} uses allowlist mode and omits binding ${name}`;
    } else if (tag === "scrub") {
      msg = `Deploy wrapper ${wrapperId} scrubs env without forwarding binding ${name}`;
    }
    pushSimple(violations, code, "deploy-wrapper", name, msg, {
      wrapperId,
      expectedKind,
    });
  },
});

const checkExtraLimits = (
  input: {
    readonly secretGrants: ReadonlyArray<unknown>;
    readonly deployWrappers: ReadonlyArray<DeployWrapperScript>;
  },
  maxPerLayer: number
) => {
  if (input.secretGrants.length > maxPerLayer)
    return `secretGrants exceeds max ${String(maxPerLayer)}`;
  const lim = sc.checkWrapperListLimits(input.deployWrappers);
  return lim._tag === "Failure" ? lim.failure : undefined;
};

const createSourceCtx = (violations: Array<EnvBindingFinding>) => ({
  conflict: (path: string) =>
    pushSimple(
      violations,
      "unresolved-source",
      "source",
      path,
      `Conflicting source entries supplied for ${path}`
    ),
  unresolved: (layer: EnvBindingLayer, binding: string, filePath: string) =>
    pushSimple(
      violations,
      "unresolved-source",
      layer,
      binding,
      `Source file ${filePath} is missing, unreadable, invalid UTF-8, or oversized`
    ),
  unwired: (
    layer: EnvBindingLayer,
    binding: string,
    symbol: string,
    filePath: string
  ) =>
    pushSimple(
      violations,
      "unwired-symbol",
      layer,
      binding,
      `Symbol ${symbol} was not found in active code of ${filePath}`
    ),
  wrapUnresolved: (wrapperId: string, sourcePath: string) =>
    pushSimple(
      violations,
      "unresolved-source",
      "deploy-wrapper",
      wrapperId,
      `Wrapper source file ${sourcePath} is missing, unreadable, invalid UTF-8, or oversized`,
      { wrapperId }
    ),
  wrapStrip: (wrapperId: string, name: string, sourcePath: string) =>
    pushSimple(
      violations,
      "wrapper-silent-strip",
      "deploy-wrapper",
      name,
      `Wrapper script ${sourcePath} strips or unsets binding ${name}`,
      { wrapperId }
    ),
  wrapReason: (wrapperId: string, sourcePath: string, reason: string) =>
    pushSimple(
      violations,
      "wrapper-silent-strip",
      "deploy-wrapper",
      wrapperId,
      `Wrapper script ${sourcePath} contains unresolved env stripping: ${reason}`,
      { wrapperId }
    ),
});

const pushInvalidName = (
  violations: Array<EnvBindingFinding>,
  layer: EnvBindingLayer,
  name: string,
  wrapperId?: string
) =>
  pushSimple(
    violations,
    "invalid-binding-name",
    layer,
    name,
    `Binding name ${canonicalJson(name)} is invalid in ${layer}`,
    { wrapperId }
  );

const pushCaseCollision = (
  violations: Array<EnvBindingFinding>,
  layer: EnvBindingLayer,
  name: string,
  existing: string,
  wrapperId?: string
) =>
  pushSimple(
    violations,
    "case-collision",
    layer,
    name,
    `Binding name ${name} collides case-insensitively with ${existing}`,
    { wrapperId }
  );

const pushDupList = (
  violations: Array<EnvBindingFinding>,
  wrapperId: string,
  listName: string,
  name: string
) =>
  pushSimple(
    violations,
    "duplicate-binding",
    "deploy-wrapper",
    name,
    `Duplicate binding ${name} in wrapper ${wrapperId} ${listName}`,
    { wrapperId }
  );

const sortGrants = <T extends { readonly name: string }>(
  grants: ReadonlyArray<T>,
  canon: (g: T) => S.Json
) =>
  kit.sortBy(grants, (g) => canonicalJson([g.name, canonicalJson(canon(g))]));

const sortWrapperBindings = (bindings: ReadonlyArray<DeployWrapperBinding>) =>
  kit.sortBy(bindings, (x) =>
    canonicalJson([x.name, canonicalJson(sc.canonicalWrapperBinding(x))])
  );

const collectAllBindings = <A, B, C>(
  runtimeMap: ReadonlyMap<string, A>,
  stackMap: ReadonlyMap<string, B>,
  secretGrantMap: ReadonlyMap<string, C>,
  allWrapperNames: ReadonlySet<string>
): ReadonlyArray<string> =>
  sc.sortStrings(
    Arr.dedupe([
      ...runtimeMap.keys(),
      ...stackMap.keys(),
      ...secretGrantMap.keys(),
      ...allWrapperNames,
    ])
  );

const countTrue = (m: ReadonlyMap<string, boolean>): number => {
  let n = 0;
  for (const ok of m.values()) if (ok) n += 1;
  return n;
};

const makeFinalBody = <A, B, C, D>(
  seamId: string,
  inputDigest: H,
  sourcesDigest: H | null,
  allBindings: ReadonlyArray<string>,
  runtimeMap: ReadonlyMap<string, A>,
  stackMap: ReadonlyMap<string, B>,
  wrapperMap: ReadonlyMap<string, C>,
  secretGrantMap: ReadonlyMap<string, D>,
  runtimeSatisfied: ReadonlyMap<string, boolean>,
  violations: ReadonlyArray<EnvBindingFinding>
): VerdictBody => ({
  seamId,
  inputDigest,
  sourcesDigest,
  checkedBindings: allBindings,
  checkedWrappers: Arr.fromIterable(wrapperMap.keys()),
  totals: {
    runtimeBindings: runtimeMap.size,
    stackBindings: stackMap.size,
    deployWrappers: wrapperMap.size,
    secretGrants: secretGrantMap.size,
    checkedBindings: allBindings.length,
    defaultOffChecked: runtimeMap.size,
    defaultOffSatisfied: countTrue(runtimeSatisfied),
  },
  violations,
});

const addWrapperEntry = (
  wrapperMap: Map<string, WrapperEntry>,
  w: DeployWrapperScript,
  bindings: ReadonlyMap<string, DeployWrapperBinding>,
  listOf: (
    listName: "allowlist" | "denylist" | "unsetNames",
    xs: ReadonlyArray<string> | undefined
  ) => ReadonlySet<string>
): void => {
  wrapperMap.set(w.wrapperId, {
    record: w,
    bindings,
    allowlist: listOf("allowlist", w.allowlist),
    denylist: listOf("denylist", w.denylist),
    unsetNames: listOf("unsetNames", w.unsetNames),
  });
};

const makeStrippedGetter = (
  getRawValid: (filePath: string) => string | null,
  strip: (content: string, filePath: string) => string
) => {
  const cache = new Map<string, string>();
  return (filePath: string): string | null => {
    const content = getRawValid(filePath);
    if (content === null) return null;
    const cached = cache.get(filePath);
    if (cached !== undefined) return cached;
    const stripped = strip(content, filePath);
    cache.set(filePath, stripped);
    return stripped;
  };
};

const limitErr = (field: string, max: number) =>
  `${field} exceeds max ${String(max)}`;

const defOffMissingRest = (b: WorkerRuntimeBinding, kind: "expr" | "req") => ({
  layer: "worker-runtime" as const,
  binding: b.name,
  expectedKind: b.kind,
  message:
    kind === "expr"
      ? `Binding ${b.name} must explicitly declare a proven default-off defaultExpression`
      : `Required binding ${b.name} must explicitly declare unsetBehavior ("fail-closed" or "default-off")`,
});

const secretRest = (kind: "orphan" | "missing" | "non-secret", name: string) =>
  kind === "non-secret"
    ? {
        layer: "secret-grant" as const,
        binding: name,
        expectedKind: "env" as const,
        observedKind: "secret" as const,
        message: `Non-secret env binding ${name} is granted as a secret in secret-grant policy`,
      }
    : {
        layer: "secret-grant" as const,
        binding: name,
        expectedKind: "secret" as const,
        message:
          kind === "orphan"
            ? `Secret grant ${name} has no corresponding runtime or stack-iac binding`
            : `Secret binding ${name} is missing from secret-grant policy`,
      };

export const envEvalOps = {
  limitErr,
  defOffMissingRest,
  secretRest,
  sealVerdict,
  refuseBody,
  pushSimple,
  pushDefOff,
  sortSources,
  forEachSymbolBinding,
  collectDeclaredNames,
  createEvalCtx,
  checkExtraLimits,
  createSourceCtx,
  pushInvalidName,
  pushCaseCollision,
  pushDupList,
  sortGrants,
  sortWrapperBindings,
  collectAllBindings,
  makeFinalBody,
  addWrapperEntry,
  makeStrippedGetter,
};
