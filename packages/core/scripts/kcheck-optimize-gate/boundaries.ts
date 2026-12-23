import { readdirSync, readFileSync, statSync } from "node:fs";
import { join, relative, resolve } from "node:path";

import { NodeServices } from "@effect/platform-node";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../src/contract/index.ts";
import { findAeneasTools } from "../../src/realize/rust-toolchain.ts";
import * as V from "../../src/verifier/index.ts";
import {
  checkPureModules,
  extractPureModules,
  readPureSources,
  type RealizeReport,
} from "./realize.ts";

export const KCHECK_GAPS: ReadonlyArray<string> = [];

export const ALLOWED_KERNEL_AXIOMS: ReadonlySet<string> = new Set(
  C.STANDARD_KERNEL_AXIOMS
);

const CHAR_RE = /^'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.)|[^'\\])'/u;
const UNSAFE_RE = /\bunsafe\b|\b(?:allow|warn)\s*\(\s*unsafe_code\s*\)/u;
export const NO_STD_ATTR_RE = /^\s*no_std\s*$/u;
export const FORBID_UNSAFE_ATTR_RE = /^\s*forbid\s*\(\s*unsafe_code\s*\)\s*$/u;
const decodeReceipts = Schema.decodeUnknownResult(
  Schema.fromJsonString(Schema.Array(C.VerificationReceipt))
);
const encodeReceipts = Schema.encodeSync(
  Schema.fromJsonString(Schema.Array(C.VerificationReceipt))
);

export const stripRust = (src: string): string => {
  let out = "";
  for (let i = 0; i < src.length;) {
    const c = src[i];
    const n = src[i + 1];
    if (c === "/" && n === "/") {
      while (i < src.length && src[i] !== "\n") i += 1;
      continue;
    }
    if (c === "/" && n === "*") {
      let d = 1;
      for (i += 2; i < src.length && d > 0; i += 1) {
        if (src[i] === "/" && src[i + 1] === "*") {
          d += 1;
          i += 1;
        } else if (src[i] === "*" && src[i + 1] === "/") {
          d -= 1;
          i += 1;
        }
      }
      out += " ";
      continue;
    }
    if (c === "r" || (c === "b" && n === "r")) {
      let j = c === "b" ? i + 2 : i + 1;
      let h = 0;
      while (src[j] === "#") {
        h += 1;
        j += 1;
      }
      if (src[j] === '"') {
        const mark = `"${"#".repeat(h)}`;
        const end = src.indexOf(mark, j + 1);
        i = end === -1 ? src.length : end + mark.length;
        out += " ";
        continue;
      }
    }
    if (c === '"') {
      for (i += 1; i < src.length && src[i] !== '"';)
        i += src[i] === "\\" ? 2 : 1;
      i += 1;
      out += " ";
      continue;
    }
    if (c === "'") {
      const hit = CHAR_RE.exec(src.slice(i));
      if (hit !== null) {
        i += hit[0].length;
        out += " ";
        continue;
      }
    }
    out += c ?? "";
    i += 1;
  }
  return out;
};

const skipWs = (src: string, index: number): number => {
  let i = index;
  while (i < src.length && /\s/u.test(src[i] ?? "")) i += 1;
  return i;
};

export const parseCrateInnerAttributes = (
  source: string
): ReadonlyArray<string> => {
  const stripped = stripRust(source);
  const attrs: Array<string> = [];
  let i = skipWs(stripped, 0);
  while (i < stripped.length) {
    if (stripped[i] !== "#") break;
    const bang = skipWs(stripped, i + 1);
    if (stripped[bang] !== "!") break;
    const open = skipWs(stripped, bang + 1);
    if (stripped[open] !== "[") break;
    const stack: Array<string> = ["]"];
    let cur = open + 1;
    let balanced = true;
    while (cur < stripped.length && stack.length > 0) {
      const ch = stripped[cur];
      if (ch === "[") stack.push("]");
      else if (ch === "(") stack.push(")");
      else if (ch === "{") stack.push("}");
      else if (ch === "]" || ch === ")" || ch === "}") {
        if (stack.at(-1) !== ch) {
          balanced = false;
          break;
        }
        stack.pop();
      }
      cur += 1;
    }
    if (!balanced || stack.length !== 0) break;
    attrs.push(Str.trim(stripped.slice(open + 1, cur - 1)));
    i = skipWs(stripped, cur);
  }
  return attrs;
};

export const listFiles = (input: {
  readonly dir: string;
  readonly keep: (n: string) => boolean;
}): Array<string> =>
  Arr.sort(
    Arr.flatMap(readdirSync(input.dir, { withFileTypes: true }), (e) => {
      const p = join(input.dir, e.name);
      if (e.isDirectory()) return listFiles({ dir: p, keep: input.keep });
      if (!e.isFile()) throw new Error(`not a regular file: ${p}`);
      return input.keep(e.name) ? [p] : [];
    }),
    Order.String
  );

export const axiomsOfEvidence = (evidence: string): ReadonlyArray<string> => {
  const hit = /axioms: ([^;]+)/u.exec(evidence);
  if (hit?.[1] === undefined) return [];
  return Arr.filter(
    Arr.map(Str.split(",")(hit[1]), (a) => Str.trim(a)),
    (a) => a.length > 0
  );
};

export interface ModuleCoverageResult {
  readonly ok: boolean;
  readonly clean: ReadonlyArray<string>;
  readonly gaps: ReadonlyArray<string>;
  readonly missingGaps: ReadonlyArray<string>;
}

export const checkKcheckModuleCoverage = (input: {
  readonly found: ReadonlyArray<string>;
  readonly gaps?: ReadonlyArray<string> | undefined;
}): ModuleCoverageResult => {
  const found = Arr.sort(Arr.dedupe(input.found), Order.String);
  const gaps = Arr.sort(Arr.dedupe(input.gaps ?? KCHECK_GAPS), Order.String);
  const missingGaps = Arr.filter(gaps, (m) => !Arr.contains(found, m));
  const clean = Arr.filter(found, (m) => !Arr.contains(gaps, m));
  return {
    ok: clean.length > 0 && missingGaps.length === 0,
    clean,
    gaps,
    missingGaps,
  };
};

type ReceiptFailureReason =
  | "verify-failed"
  | "invalid-receipt"
  | "missing-receipt"
  | "module-mismatch"
  | "unproven-claim"
  | "prohibited-axiom"
  | "incomplete-receipt";

export interface ModuleBoundaryResult {
  readonly moduleName: string;
  readonly ok: boolean;
  readonly reason: ReceiptFailureReason | null;
  readonly detail: string | null;
  readonly receiptDigest: string | null;
  readonly theoremCount: number | null;
  readonly axioms: ReadonlyArray<string>;
  readonly openClaims: ReadonlyArray<string>;
  readonly prohibitedAxioms: ReadonlyArray<string>;
}

export const validateReceiptJson = (input: {
  readonly moduleName: string;
  readonly rawJson: string;
  readonly allowedAxioms?: ReadonlySet<string> | undefined;
}): ModuleBoundaryResult => {
  const { moduleName, rawJson } = input;
  const allowedAxioms = input.allowedAxioms ?? ALLOWED_KERNEL_AXIOMS;
  const empty = {
    moduleName,
    ok: false,
    receiptDigest: null,
    theoremCount: null,
    axioms: [] as ReadonlyArray<string>,
    openClaims: [] as ReadonlyArray<string>,
    prohibitedAxioms: [] as ReadonlyArray<string>,
  };
  const decoded = decodeReceipts(rawJson);
  if (Result.isFailure(decoded))
    return {
      ...empty,
      reason: "invalid-receipt",
      detail: Str.slice(0, 200)(String(decoded.failure)),
    };
  if (decoded.success.length !== 1 || decoded.success[0] === undefined)
    return {
      ...empty,
      reason: "missing-receipt",
      detail: `expected 1 receipt, got ${String(decoded.success.length)}`,
    };
  const receipt = decoded.success[0];
  const digest = C.receiptDigest(receipt);
  const axioms = Arr.sort(
    Arr.dedupe(
      Arr.flatMap(receipt.claims, (c) => [...axiomsOfEvidence(c.evidence)])
    ),
    Order.String
  );
  const openClaims = Arr.sort(
    Arr.map(
      Arr.filter(receipt.claims, (c) => c.status !== "proven"),
      (c) => c.name
    ),
    Order.String
  );
  const prohibitedAxioms = Arr.sort(
    Arr.filter(axioms, (a) => !allowedAxioms.has(a)),
    Order.String
  );
  const base = {
    moduleName,
    receiptDigest: digest,
    theoremCount: receipt.theoremCount,
    axioms,
    openClaims,
    prohibitedAxioms,
  };
  if (receipt.moduleName !== moduleName)
    return {
      ...base,
      ok: false,
      reason: "module-mismatch",
      detail: `expected ${moduleName}, got ${receipt.moduleName}`,
    };
  if (openClaims.length > 0)
    return {
      ...base,
      ok: false,
      reason: "unproven-claim",
      detail: Arr.join(openClaims, ", "),
    };
  if (prohibitedAxioms.length > 0)
    return {
      ...base,
      ok: false,
      reason: "prohibited-axiom",
      detail: Arr.join(prohibitedAxioms, ", "),
    };
  if (!C.receiptDischargesAll(receipt))
    return {
      ...base,
      ok: false,
      reason: "incomplete-receipt",
      detail: "receipt did not discharge all theorems within budget",
    };
  return {
    ...base,
    ok: true,
    reason: null,
    detail: null,
  };
};

interface ScopeCheckItem {
  readonly name: string;
  readonly ok: boolean;
  readonly detail: string;
}

export interface RustScopeResult {
  readonly ok: boolean;
  readonly checks: ReadonlyArray<ScopeCheckItem>;
}

export const checkRustScope = (input: {
  readonly coreLibPath: string;
  readonly coreLibSource: string;
  readonly files: ReadonlyArray<{
    readonly path: string;
    readonly source: string;
  }>;
}): RustScopeResult => {
  const crateAttrs = parseCrateInnerAttributes(input.coreLibSource);
  const bad = Arr.sort(
    Arr.map(
      Arr.filter(input.files, (f) => UNSAFE_RE.test(stripRust(f.source))),
      (f) => f.path
    ),
    Order.String
  );
  const checks: ReadonlyArray<ScopeCheckItem> = [
    {
      name: "core-no-std",
      ok: Arr.some(crateAttrs, (a) => NO_STD_ATTR_RE.test(a)),
      detail: input.coreLibPath,
    },
    {
      name: "core-forbid-unsafe-code",
      ok: Arr.some(crateAttrs, (a) => FORBID_UNSAFE_ATTR_RE.test(a)),
      detail: input.coreLibPath,
    },
    {
      name: "core-files-present",
      ok: input.files.length > 0,
      detail: `${String(input.files.length)} files`,
    },
    {
      name: "no-unsafe-tokens",
      ok: bad.length === 0,
      detail: bad.length === 0 ? "clean" : Arr.join(bad, ","),
    },
  ];
  return {
    ok: Arr.every(checks, (c) => c.ok),
    checks,
  };
};

export interface RealizeResult {
  readonly ok: boolean;
  readonly status: "unavailable" | "unverified" | "rejected" | "verified";
  readonly reason: string;
  readonly charonPath: string | null;
  readonly aeneasPath: string | null;
  readonly structure?: RealizeReport | undefined;
  readonly extraction?: RealizeReport | undefined;
}

export const evaluateRealizeStatus = (input: {
  readonly charonPath?: string | undefined;
  readonly aeneasPath?: string | undefined;
  readonly leanPaths?: ReadonlyArray<string> | undefined;
}): RealizeResult => {
  const charonPath = input.charonPath ?? null;
  const aeneasPath = input.aeneasPath ?? null;
  const leanCount = input.leanPaths?.length ?? 0;
  if (charonPath === null || aeneasPath === null || leanCount === 0)
    return {
      ok: false,
      status: "unavailable",
      reason: "Charon/Aeneas toolchain unavailable; --realize fails closed",
      charonPath,
      aeneasPath,
    };
  return {
    ok: false,
    status: "unverified",
    reason:
      "Charon/Aeneas extraction runner not configured for proofseam-kcheck-core",
    charonPath,
    aeneasPath,
  };
};

const failedChecks = (report: RealizeReport): ReadonlyArray<string> =>
  Arr.map(
    Arr.filter(report.checks, (c) => !c.ok),
    (c) => `${c.name}: ${c.detail}`
  );

export const settleRealizeResult = (input: {
  readonly tools: RealizeResult;
  readonly structure: RealizeReport;
  readonly extraction?: RealizeReport | undefined;
}): RealizeResult => {
  const { extraction, structure, tools } = input;
  if (!structure.ok)
    return {
      ...tools,
      ok: false,
      status: "rejected",
      reason: Arr.join(failedChecks(structure), "; "),
      structure,
    };
  if (tools.status !== "unverified" || extraction === undefined)
    return { ...tools, ok: false, structure };
  if (!extraction.ok)
    return {
      ...tools,
      ok: false,
      status: "rejected",
      reason: Arr.join(failedChecks(extraction), "; "),
      structure,
      extraction,
    };
  return {
    ...tools,
    ok: true,
    status: "verified",
    reason:
      "level, policy, and nat extract through Charon; contracted functions translate through Aeneas and pass the Lean kernel",
    structure,
    extraction,
  };
};

export const runRealizeCheck = async (
  rootDir: string
): Promise<RealizeResult> => {
  const found = findAeneasTools({ workspaceRoot: rootDir });
  const tools = evaluateRealizeStatus({
    charonPath: found?.charon,
    aeneasPath: found?.aeneas,
    leanPaths: found?.leanPaths,
  });
  const structure = checkPureModules({ sources: readPureSources(rootDir) });
  const extraction =
    structure.ok && tools.status === "unverified"
      ? await Effect.runPromise(extractPureModules({ rootDir }))
      : undefined;
  return settleRealizeResult({ tools, structure, extraction });
};

export interface BoundarySummary {
  readonly ok: boolean;
  readonly coverage: ModuleCoverageResult;
  readonly modules: ReadonlyArray<ModuleBoundaryResult>;
  readonly rustScope: RustScopeResult;
  readonly pureModules: RealizeReport;
}

export const summarizeBoundaries = (input: {
  readonly coverage: ModuleCoverageResult;
  readonly modules: ReadonlyArray<ModuleBoundaryResult>;
  readonly rustScope: RustScopeResult;
  readonly pureModules: RealizeReport;
}): BoundarySummary => {
  const verified = Arr.sort(
    Arr.map(input.modules, (m) => m.moduleName),
    Order.String
  );
  const expected = Arr.sort(Arr.dedupe(input.coverage.clean), Order.String);
  const allCleanVerified =
    verified.length === expected.length &&
    Arr.every(expected, (name, idx) => verified[idx] === name);
  return {
    ok:
      input.coverage.ok &&
      input.rustScope.ok &&
      input.pureModules.ok &&
      input.modules.length > 0 &&
      allCleanVerified &&
      Arr.every(input.modules, (m) => m.ok),
    coverage: input.coverage,
    modules: input.modules,
    rustScope: input.rustScope,
    pureModules: input.pureModules,
  };
};

const listKcheckLeanModules = (rootDir: string): Array<string> => {
  const leanRoot = join(rootDir, "lean");
  const kcheckDir = join(leanRoot, "proofseam", "kcheck");
  if (statSync(kcheckDir, { throwIfNoEntry: false })?.isDirectory() !== true)
    return [];
  return Arr.sort(
    Arr.map(
      listFiles({ dir: kcheckDir, keep: (n) => Str.endsWith(".lean")(n) }),
      (file) =>
        Str.replaceAll("/", ".")(Str.slice(0, -5)(relative(leanRoot, file)))
    ),
    Order.String
  );
};

const scanKcheckRustScope = (
  rootDir: string,
  coreLibPath: string,
  coreSrcDir: string
): RustScopeResult => {
  const coreLibAbs = resolve(rootDir, coreLibPath);
  const coreSrcAbs = resolve(rootDir, coreSrcDir);
  if (
    statSync(coreLibAbs, { throwIfNoEntry: false })?.isFile() !== true ||
    statSync(coreSrcAbs, { throwIfNoEntry: false })?.isDirectory() !== true
  )
    return {
      ok: false,
      checks: [
        {
          name: "core-files-present",
          ok: false,
          detail: coreSrcDir,
        },
      ],
    };
  const files = Arr.map(
    listFiles({ dir: coreSrcAbs, keep: (n) => Str.endsWith(".rs")(n) }),
    (path) => ({
      path: relative(rootDir, path),
      source: readFileSync(path, "utf8"),
    })
  );
  return checkRustScope({
    coreLibPath,
    coreLibSource: readFileSync(coreLibAbs, "utf8"),
    files,
  });
};

export const runVerifyBoundaries = async (input: {
  readonly rootDir: string;
  readonly coreLibPath: string;
  readonly coreSrcDir: string;
}): Promise<BoundarySummary> => {
  const found = listKcheckLeanModules(input.rootDir);
  const coverage = checkKcheckModuleCoverage({ found });
  const rustScope = scanKcheckRustScope(
    input.rootDir,
    input.coreLibPath,
    input.coreSrcDir
  );
  const pureModules = checkPureModules({
    sources: readPureSources(input.rootDir),
  });
  const projectDir = resolve(input.rootDir, "lean");
  const verifierLayer = V.makeLean4VerifierLayer({
    projectDir,
    workspaceDir: input.rootDir,
  }).pipe(Layer.provide(NodeServices.layer));
  const modules = await Effect.runPromise(
    Effect.gen(function* () {
      const backend = yield* V.VerifierBackend;
      return yield* Effect.forEach(
        coverage.clean,
        (moduleName) =>
          Effect.gen(function* () {
            const sourcePath = join(
              projectDir,
              `${Str.replaceAll(".", "/")(moduleName)}.lean`
            );
            const exited = yield* Effect.exit(
              backend.verifyModule({
                moduleName,
                specHash: "unpinned",
                sourcePath,
              })
            );
            if (Exit.isFailure(exited)) {
              const sq = Cause.squash(exited.cause);
              const detail = sq instanceof Error ? sq.message : String(sq);
              return {
                moduleName,
                ok: false,
                reason: "verify-failed" as const,
                detail: Str.slice(0, 200)(detail),
                receiptDigest: null,
                theoremCount: null,
                axioms: [],
                openClaims: [],
                prohibitedAxioms: [],
              } satisfies ModuleBoundaryResult;
            }
            const rawJson = encodeReceipts([exited.value]);
            return validateReceiptJson({ moduleName, rawJson });
          }),
        { concurrency: 2 }
      );
    }).pipe(Effect.provide(verifierLayer))
  );
  return summarizeBoundaries({ coverage, modules, rustScope, pureModules });
};
