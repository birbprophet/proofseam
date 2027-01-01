import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  envEvalOps,
  type VerdictBody,
  type WrapperEntry,
} from "./env-binding-eval.ts";
import {
  computeEnvBindingInputDigest,
  computeEnvBindingSourcesDigest,
  type DeployWrapperBinding,
  type EnvBindingFinding,
  type EnvBindingInput,
  type EnvBindingKind,
  type EnvBindingLayer,
  type EnvBindingSource,
  type EnvBindingVerdict,
  envSchemaOps,
  MAX_ENV_BINDING_SOURCE_CHARS,
  MAX_ENV_BINDINGS_PER_LAYER,
  MAX_ENV_WRAPPERS,
  type SecretGrantEntry,
  type StackIacBinding,
  type WorkerRuntimeBinding,
} from "./env-binding-schema.ts";
import { envShellOps, type ShellStripScan } from "./env-binding-shell.ts";
import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import { kit } from "./text.ts";

export {
  computeEnvBindingInputDigest,
  computeEnvBindingSourcesDigest,
  DeployWrapperBinding,
  DeployWrapperScript,
  ENV_BINDING_SCHEMA_VERSION,
  EnvBindingEvidenceText,
  EnvBindingFinding,
  EnvBindingInput,
  EnvBindingKind,
  EnvBindingLayer,
  EnvBindingNameText,
  EnvBindingNecessity,
  EnvBindingRepoPath,
  type EnvBindingSource,
  envBindingSourcePaths,
  EnvBindingSymbol,
  EnvBindingTotals,
  EnvBindingVerdict,
  EnvBindingViolationCode,
  EnvIacSource,
  EnvSecretGrantStatus,
  EnvUnsetBehavior,
  EnvWrapperAction,
  EnvWrapperMode,
  MAX_ENV_BINDING_EVIDENCE_LENGTH,
  MAX_ENV_BINDING_NAME_LENGTH,
  MAX_ENV_BINDING_SOURCE_CHARS,
  MAX_ENV_BINDING_SYMBOL_LENGTH,
  MAX_ENV_BINDINGS_PER_LAYER,
  MAX_ENV_WRAPPERS,
  SecretGrantEntry,
  StackIacBinding,
  WorkerRuntimeBinding,
} from "./env-binding-schema.ts";

const ev = envEvalOps;
const sc = envSchemaOps;
const sh = envShellOps;
const {
  FORBIDDEN_KEYS,
  BINDING_NAME_RE,
  sortStrings,
  canonicalRuntimeBinding,
  canonicalStackBinding,
  canonicalWrapper,
  SAFE_FALSY_LITERAL_RE,
  SAFE_STRICT_EQ_ENABLE_RE,
  SAFE_FALLBACK_STRICT_EQ_RE,
  SAFE_FALSY_FALLBACK_RE,
  containsStandaloneSymbol,
} = sc;

const isValidBindingName = (name: string): boolean =>
  name === Str.trim(name) &&
  BINDING_NAME_RE.test(name) &&
  !FORBIDDEN_KEYS.has(name);

export const decodeEnvBindingInput = (
  raw: unknown
): Result.Result<EnvBindingInput, string> => {
  const forbidden = sc.findForbiddenObjectKey(raw);
  if (forbidden !== null) {
    return Result.fail(`Forbidden prototype-pollution key: ${forbidden}`);
  }
  const decoded = sc.rawDecodeEnvBindingInput(raw);
  if (Result.isFailure(decoded))
    return Result.fail(`Invalid env-binding input: ${decoded.failure.message}`);
  const input = decoded.success;
  if (input.runtimeBindings.length > MAX_ENV_BINDINGS_PER_LAYER) {
    return Result.fail(ev.limitErr("runtimeBindings", MAX_ENV_BINDINGS_PER_LAYER));
  }
  if (input.stackBindings.length > MAX_ENV_BINDINGS_PER_LAYER) {
    return Result.fail(ev.limitErr("stackBindings", MAX_ENV_BINDINGS_PER_LAYER));
  }
  if (input.deployWrappers.length > MAX_ENV_WRAPPERS) {
    return Result.fail(ev.limitErr("deployWrappers", MAX_ENV_WRAPPERS));
  }
  const extra = ev.checkExtraLimits(input, MAX_ENV_BINDINGS_PER_LAYER);
  return extra !== undefined ? Result.fail(extra) : Result.succeed(input);
};

export const decodeEnvBindingInputJson = (
  raw: string
): Result.Result<EnvBindingInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return decodeEnvBindingInput(parsed.success);
};

const buildVerdict = (body: VerdictBody): EnvBindingVerdict => {
  const violations = kit.sortBy(body.violations, sc.findingSortKey);
  const accepted = violations.length === 0;
  return ev.sealVerdict(body, violations, accepted);
};

const refuseWithSeamId = (message: string, seamId: string): EnvBindingVerdict =>
  buildVerdict(ev.refuseBody(message, seamId));

export const refuseEnvBindingSeam = (message: string): EnvBindingVerdict =>
  refuseWithSeamId(message, "<input>");

const matchesBindingRef = (
  match: RegExpExecArray | null,
  bindingName: string | undefined
): boolean => {
  if (match === null) return false;
  if (bindingName === undefined) return true;
  return match[1] === bindingName;
};

const isTruthyDefaultExpressionFor = (
  expr: string,
  bindingName: string | undefined
): boolean => {
  const trimmed = Str.trim(expr);
  if (trimmed === "") return true;
  if (SAFE_FALSY_LITERAL_RE.test(trimmed)) return false;
  if (matchesBindingRef(SAFE_STRICT_EQ_ENABLE_RE.exec(trimmed), bindingName)) {
    return false;
  }
  if (
    matchesBindingRef(SAFE_FALLBACK_STRICT_EQ_RE.exec(trimmed), bindingName)
  ) {
    return false;
  }
  if (matchesBindingRef(SAFE_FALSY_FALLBACK_RE.exec(trimmed), bindingName)) {
    return false;
  }
  return true;
};

export const isTruthyDefaultExpression = (expr: string): boolean =>
  isTruthyDefaultExpressionFor(expr, undefined);

const stripSourceCommentsAndStrings = (
  content: string,
  filePath: string
): string => {
  const out: Array<string> = [];
  const n = content.length;
  const shell = sc.isShellPath(filePath);
  let i = 0;
  while (i < n) {
    const ch = content[i];
    const next = content[i + 1];
    if (shell && ch === "#") {
      i = sh.skipLineComment(content, i, out);
      continue;
    }
    if (!shell && ch === "/" && next === "/") {
      i = sh.skipLineComment(content, i, out);
      continue;
    }
    if (!shell && ch === "/" && next === "*") {
      i = sh.skipBlockComment(content, i, out);
      continue;
    }
    if (ch === '"' || ch === "'" || (!shell && ch === "`")) {
      i = sh.skipQuotedLiteral(content, i, ch, out);
      continue;
    }
    out.push(ch ?? "");
    i += 1;
  }
  return Arr.join(out, "");
};

const skipLineContinuation = (content: string, idx: number): number => {
  if (content[idx] !== "\\") return idx;
  if (content[idx + 1] === "\n") return idx + 2;
  if (content[idx + 1] === "\r" && content[idx + 2] === "\n") return idx + 3;
  return idx;
};

const tokenizeShellCommands = (content: string) => {
  const st = sh.makeTokState();
  const n = content.length;
  let i = 0;
  while (i < n) {
    const ch = content[i] ?? "";
    if (ch === "#") {
      while (i < n && content[i] !== "\n") i += 1;
      continue;
    }
    i = sh.stepToken(content, i, st, skipLineContinuation);
  }
  return sh.finishTok(st);
};

const scanShellEnvStrips = (
  content: string,
  declaredNames: ReadonlyArray<string>
): ShellStripScan =>
  sh.runShellScan({
    content,
    declaredNames,
    tokenize: tokenizeShellCommands,
    onEnv: (ignoreEnv, reSupplied, strippedNames, unresolvedReasons) => {
      if (ignoreEnv) {
            if (declaredNames.length === 0) {
              unresolvedReasons.push("env -i with no declared bindings");
            }
            for (const name of declaredNames) {
              if (!reSupplied.has(name)) {
                strippedNames.add(name);
              }
            }
      }
    },
    onHead: (head, cmd, idx, unresolvedReasons) => {
      if (head.value === "eval") {
        sh.scanEvalArgs(cmd, idx, unresolvedReasons);
      }
    },
  });

const registerCaseAndName = (
  layer: EnvBindingLayer,
  name: string,
  lowerOwners: Map<string, string>,
  violations: Array<EnvBindingFinding>,
  wrapperId?: string
): boolean => {
  if (!isValidBindingName(name)) {
    ev.pushInvalidName(violations, layer, name, wrapperId);
    return false;
  }
  const lower = Str.toLowerCase(name);
  const existing = lowerOwners.get(lower);
  if (existing !== undefined && existing !== name) {
    ev.pushCaseCollision(violations, layer, name, existing, wrapperId);
    return false;
  }
  if (existing === undefined) lowerOwners.set(lower, name);
  return true;
};

const checkDefaultOff = (
  binding: WorkerRuntimeBinding,
  violations: Array<EnvBindingFinding>
): { readonly checked: boolean; readonly satisfied: boolean } => {
  const requiresDefaultOff =
    binding.necessity === "optional" ||
    binding.defaultOffRequired === true ||
    binding.unsetBehavior === "default-off";
  let ok = true;
  const fail = (tag: Parameters<typeof ev.pushDefOff>[2]) => {
    ok = false;
    ev.pushDefOff(violations, binding, tag);
  };
  if (
    binding.unsetBehavior === "ambiguous" ||
    binding.unsetBehavior === "unset"
  ) {
    fail("ambig");
  }
  if (binding.unsetBehavior === "default-on") {
    fail("def-on");
  }
  if (binding.defaultOffWhenUnset === false) {
    fail("false");
  }
  if (
    binding.defaultExpression !== undefined &&
    isTruthyDefaultExpressionFor(binding.defaultExpression, binding.name)
  ) {
    fail("truthy");
  }
  if (requiresDefaultOff) {
    if (binding.defaultOffWhenUnset === undefined) {
      fail("missing-flag");
    }
    if (binding.unsetBehavior === undefined) {
      ok = false;
      ev.pushDefOff(violations, binding, "missing-beh");
    } else if (
      binding.unsetBehavior !== "default-off" &&
      binding.unsetBehavior !== "ambiguous" &&
      binding.unsetBehavior !== "unset" &&
      binding.unsetBehavior !== "default-on"
    ) {
      fail("bad-beh");
    }
    if (binding.defaultExpression === undefined) {
      ok = false;
      violations.push({
        code: "default-off-missing",
        ...ev.defOffMissingRest(binding, "expr"),
      });
    }
  } else if (binding.unsetBehavior === undefined) {
    ok = false;
    violations.push({
      code: "default-off-missing",
      ...ev.defOffMissingRest(binding, "req"),
    });
  }
  return { checked: true, satisfied: ok };
};

const checkWrapperNameList = (
  wrapperId: string,
  listName: "allowlist" | "denylist" | "unsetNames",
  names: ReadonlyArray<string> | undefined,
  lowerOwners: Map<string, string>,
  allWrapperNames: Set<string>,
  violations: Array<EnvBindingFinding>
): ReadonlySet<string> => {
  const seen = new Set<string>();
  if (names === undefined) return seen;
  for (const name of names) {
    if (
      !registerCaseAndName(
        "deploy-wrapper",
        name,
        lowerOwners,
        violations,
        wrapperId
      )
    )
      continue;
    if (seen.has(name)) {
      ev.pushDupList(violations, wrapperId, listName, name);
      continue;
    }
    seen.add(name);
    allWrapperNames.add(name);
  }
  return seen;
};

const verifySources = (
  input: EnvBindingInput,
  sources: ReadonlyArray<EnvBindingSource>,
  violations: Array<EnvBindingFinding>
): void => {
  const sctx = ev.createSourceCtx(violations);
  const sourceMap = new Map<string, string | null>();
  for (const s of ev.sortSources(sources)) {
    if (!sourceMap.has(s.path)) {
      sourceMap.set(s.path, s.content);
    } else if (sourceMap.get(s.path) !== s.content) {
      sctx.conflict(s.path);
      sourceMap.set(s.path, null);
    }
  }
  const getRawValid = (filePath: string): string | null => {
    const content = sourceMap.get(filePath);
    if (content === undefined || content === null) return null;
    if (!content.isWellFormed() || Str.includes("\0")(content)) return null;
    if (content.length > MAX_ENV_BINDING_SOURCE_CHARS) return null;
    return content;
  };
  const getStripped = ev.makeStrippedGetter(
    getRawValid,
    stripSourceCommentsAndStrings
  );
  ev.forEachSymbolBinding(input, (layer, binding, filePath, symbol) => {
    if (filePath === undefined) return;
    const stripped = getStripped(filePath);
    if (stripped === null) {
      sctx.unresolved(layer, binding, filePath);
      return;
    }
    if (symbol !== undefined && !containsStandaloneSymbol(stripped, symbol)) {
      sctx.unwired(layer, binding, symbol, filePath);
    }
  });
  const declaredNames = ev.collectDeclaredNames(
    input.runtimeBindings,
    input.stackBindings
  );
  for (const w of input.deployWrappers) {
    if (w.sourcePath === undefined) continue;
    const rawContent = getRawValid(w.sourcePath);
    if (rawContent === null) {
      sctx.wrapUnresolved(w.wrapperId, w.sourcePath);
      continue;
    }
    if (sc.isShellPath(w.sourcePath)) {
      const scan = scanShellEnvStrips(rawContent, declaredNames);
      for (const name of declaredNames) {
        if (scan.strippedNames.has(name)) {
          sctx.wrapStrip(w.wrapperId, name, w.sourcePath);
        }
      }
      for (const reason of sortStrings(Arr.dedupe(scan.unresolvedReasons))) {
        sctx.wrapReason(w.wrapperId, w.sourcePath, reason);
      }
    }
  }
};

const evaluateDecoded = (
  input: EnvBindingInput,
  sources?: ReadonlyArray<EnvBindingSource>
): EnvBindingVerdict => {
  const violations: Array<EnvBindingFinding> = [];
  const ctx = ev.createEvalCtx(violations);
  const lowerOwners = new Map<string, string>();
  const reg = (layer: EnvBindingLayer, name: string, wrapperId?: string) =>
    registerCaseAndName(layer, name, lowerOwners, violations, wrapperId);

  if (input.runtimeBindings.length === 0) {
    ctx.empty("empty-runtime-bindings", "worker-runtime", "runtimeBindings");
  }
  if (input.stackBindings.length === 0) {
    ctx.empty("empty-stack-bindings", "stack-iac", "stackBindings");
  }
  if (input.deployWrappers.length === 0) {
    ctx.empty("empty-deploy-wrappers", "deploy-wrapper", "deployWrappers");
  }

  const sortedRuntime = kit.sortBy(input.runtimeBindings, (b) =>
    canonicalJson([b.name, canonicalJson(canonicalRuntimeBinding(b))])
  );
  const runtimeMap = new Map<string, WorkerRuntimeBinding>();
  const runtimeSatisfied = new Map<string, boolean>();
  for (const b of sortedRuntime) {
    if (!reg("worker-runtime", b.name)) continue;
    const defaultOff = checkDefaultOff(b, violations);
    if (runtimeMap.has(b.name)) {
      ctx.dup("worker-runtime", b.name);
      runtimeSatisfied.set(
        b.name,
        (runtimeSatisfied.get(b.name) ?? false) && defaultOff.satisfied
      );
      continue;
    }
    runtimeMap.set(b.name, b);
    runtimeSatisfied.set(b.name, defaultOff.satisfied);
  }

  const sortedStack = kit.sortBy(input.stackBindings, (b) =>
    canonicalJson([b.name, canonicalJson(canonicalStackBinding(b))])
  );
  const stackMap = new Map<string, StackIacBinding>();
  for (const b of sortedStack) {
    if (!reg("stack-iac", b.name)) continue;
    if (b.source === "unset") {
      ctx.stackUnset(b.name, b.kind);
    }
    if (stackMap.has(b.name)) {
      ctx.dup("stack-iac", b.name);
      continue;
    }
    stackMap.set(b.name, b);
  }

  const secretGrantMap = new Map<string, SecretGrantEntry>();
  for (const g of ev.sortGrants(input.secretGrants, sc.canonicalSecretGrant)) {
    if (!reg("secret-grant", g.name)) continue;
    if (secretGrantMap.has(g.name)) {
      ctx.dup("secret-grant", g.name);
      continue;
    }
    secretGrantMap.set(g.name, g);
  }

  const sortedWrappers = kit.sortBy(input.deployWrappers, (w) =>
    canonicalJson([w.wrapperId, canonicalJson(canonicalWrapper(w))])
  );
  const wrapperMap = new Map<string, WrapperEntry>();
  const allWrapperNames = new Set<string>();
  for (const w of sortedWrappers) {
    if (wrapperMap.has(w.wrapperId)) {
      ctx.dupWrap(w.wrapperId);
      continue;
    }
    const bindings = new Map<string, DeployWrapperBinding>();
    for (const wb of ev.sortWrapperBindings(w.bindings)) {
      if (!reg("deploy-wrapper", wb.name, w.wrapperId)) continue;
      if (bindings.has(wb.name)) {
        ctx.dup("deploy-wrapper", wb.name, w.wrapperId);
        continue;
      }
      bindings.set(wb.name, wb);
      allWrapperNames.add(wb.name);
    }
    ev.addWrapperEntry(wrapperMap, w, bindings, (listName, xs) =>
      checkWrapperNameList(
        w.wrapperId,
        listName,
        xs === undefined ? undefined : sortStrings(xs),
        lowerOwners,
        allWrapperNames,
        violations
      )
    );
  }

  const allBindings = ev.collectAllBindings(
    runtimeMap,
    stackMap,
    secretGrantMap,
    allWrapperNames
  );
  for (const name of allBindings) {
    const rt = runtimeMap.get(name);
    const st = stackMap.get(name);
    const sg = secretGrantMap.get(name);
    if (rt === undefined && st !== undefined) {
      ctx.missingRt(name, st.kind);
    }
    if (st === undefined && rt !== undefined) {
      ctx.missingSt(name, rt.kind);
    }
    if (rt === undefined && st === undefined) {
      if (sg !== undefined) {
        violations.push({
          code: "orphan-secret-grant",
          ...ev.secretRest("orphan", name),
        });
      }
      if (allWrapperNames.has(name)) {
        ctx.orphanWrap(name);
      }
      continue;
    }

    const expectedKind: EnvBindingKind = rt?.kind ?? st?.kind ?? "env";
    if (rt !== undefined && st !== undefined && rt.kind !== st.kind) {
      ctx.kindDiff(name, rt.kind, st.kind);
    }
    const isSecret = rt?.kind === "secret" || st?.kind === "secret";
    if (isSecret) {
      if (sg === undefined) {
        violations.push({
          code: "missing-secret-grant",
          ...ev.secretRest("missing", name),
        });
      } else if (sg.status === "denied") {
        ctx.secretDenied(name);
      }
    } else if (sg !== undefined) {
      violations.push({
        code: "non-secret-granted-as-secret",
        ...ev.secretRest("non-secret", name),
      });
    }

    for (const w of wrapperMap.values()) {
      const wid = w.record.wrapperId;
      const wb = w.bindings.get(name);
      if (wb?.kind !== undefined && wb.kind !== expectedKind) {
        ctx.wrapKind(name, wid, expectedKind, wb.kind);
      }
      const strippedByUnset = w.unsetNames.has(name);
      const strippedByDenylist = w.denylist.has(name);
      const strippedByAction = wb?.action === "strip" || wb?.action === "unset";
      const omittedByAction = wb?.action === "omit";
      const allowedExplicitly =
        w.allowlist.has(name) && !strippedByDenylist && !strippedByUnset;
      const passedExplicitly =
        wb?.action === "forward" || wb?.action === "pass";
      if (strippedByUnset || strippedByDenylist || strippedByAction) {
        ctx.wrapMsg("strip", name, wid, expectedKind);
        continue;
      }
      if (w.record.mode === "allowlist" && !allowedExplicitly) {
        ctx.wrapMsg("allow", name, wid, expectedKind);
        continue;
      }
      if (
        w.record.scrubsEnv === true &&
        !allowedExplicitly &&
        !passedExplicitly
      ) {
        ctx.wrapMsg("scrub", name, wid, expectedKind);
        continue;
      }
      if (omittedByAction || (wb === undefined && !allowedExplicitly)) {
        ctx.wrapMsg("omit", name, wid, expectedKind);
      }
    }
  }

  if (sources !== undefined) verifySources(input, sources, violations);

  return buildVerdict(
    ev.makeFinalBody(
      input.seamId,
      computeEnvBindingInputDigest(input),
      sources === undefined ? null : computeEnvBindingSourcesDigest(sources),
      allBindings,
      runtimeMap,
      stackMap,
      wrapperMap,
      secretGrantMap,
      runtimeSatisfied,
      violations
    )
  );
};

const decodeAndEval = (
  raw: unknown,
  sources?: ReadonlyArray<EnvBindingSource>
): EnvBindingVerdict => {
  const decoded = decodeEnvBindingInput(raw);
  return Result.isFailure(decoded)
    ? refuseWithSeamId(decoded.failure, sc.extractSeamId(raw))
    : evaluateDecoded(decoded.success, sources);
};

export const evaluateEnvBindingSeam = (raw: unknown): EnvBindingVerdict =>
  decodeAndEval(raw);

export const evaluateEnvBindingSeamWithSources = (input: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<EnvBindingSource>;
}): EnvBindingVerdict => decodeAndEval(input.input, input.sources);

export const evaluateEnvBindingSeamJson = (raw: string): EnvBindingVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) {
    return refuseEnvBindingSeam(parsed.failure.message);
  }
  return evaluateEnvBindingSeam(parsed.success);
};
