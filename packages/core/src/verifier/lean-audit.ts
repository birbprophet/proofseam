import { randomBytes } from "node:crypto";
import { existsSync, realpathSync } from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  type MemGuard,
  nodeProbeHost,
  probeMemGuard,
  spawnOk,
} from "../mem.ts";
import { readUtf8Strict, unlinkedPath } from "../strict-utf8.ts";
import { forbiddenDigests } from "./forbidden-decls.ts";
import { OLEAN_INSPECTOR } from "./lean-driver.ts";
import {
  afterModules,
  buildModules,
  exactReplay,
  type WorkerBuild,
} from "./module-workers.ts";
import {
  bindSpecHash,
  checkRootPins,
  type DepPolicy,
  type MetaDeps,
  NO_META_DEPS,
  policyDigests,
  recheckStagedOleans,
  refuseProjectShadow,
  resolveDepPolicy,
  resolveSearchDirs,
  reusedOleanDigest,
  withMetaRoots,
} from "./olean-deps.ts";
import { makeOleanStage, stageExternalOleans } from "./olean-stage.ts";
import {
  buildSandboxInvocation,
  compileCachedLeanBin,
  DRIVER_CACHES,
  execP,
  getProcessBinCache,
  getSpawnerProbeCache,
  mkSbEnv,
  pickEnv,
  readable,
  resolveBins,
  resolveExecutableIdentity,
  resolveSb,
  splitProtocol,
  wrapErr,
} from "./sandbox.ts";
import {
  buildStatementInspectorSource,
  parseStatementInspectorOutput,
  type StatementInspectReport,
  type StatementInspectRequest,
} from "./statement-inspect.ts";
import {
  addSet,
  AENEAS_ROOTS,
  type Args,
  auditedToolchainImport,
  axErr,
  badAx,
  canon,
  type Cfg,
  CONST_RE,
  CONST_SRC,
  DEFAULT_MEMORY_MAX_MIB,
  type ElaboratedDefInfo,
  type ElaboratedTheoremInfo,
  type EnvMap,
  fail,
  hexHash,
  joinCsv,
  KERNEL_PIN,
  KERNEL_VERSION,
  leanJ,
  type LeanAuditReport,
  LIST_SRC,
  mkErr,
  mkSet,
  isAuditableModuleName,
  isLibraryToolchain,
  MOD_RE,
  MOD_TOK,
  modFile,
  type ModuleDeclaration,
  type OleanArtifact,
  type Pair,
  ProofZoneDeclKind,
  type ProofZoneViolation,
  type RawDef,
  re,
  RES_ROOTS,
  SandboxMode,
  SB_TAG,
  type SetMap,
  sortStr,
  spf,
  splitCsv,
  type StatementInspectConfig,
  STD_ALLOWED,
  STD_AX,
  stdTransOk,
  type StepO,
  toErr,
  TOOLCHAIN,
  under,
  VerifierDiagnosticCode,
  type VerifierError,
  type VerifyRequest,
} from "./types.ts";

const sortUnique = (xs: ReadonlyArray<string>) => Arr.dedupe(sortStr(xs));

const WS_RE = /[ \t\r\n]+|--[^\n]*/y;
const BLK_RE = /\/-[-!]?/y;
const HDR_TOK_RE = /(?:[^\s-/]|-(?!-)|\/(?!-))+/y;
const CMT_RE = /\/-|-\//g;

const headerImports = (raw: string, path: string): Array<string> => {
  const fbd = (msg: string): never => fail({ msg, code: "forbidden-syntax" });
  if (raw.length > 1_048_576 || Str.includes("\0")(raw))
    fail({ msg: `Invalid file: ${path}` });
  let i = 0;
  const at = (r: RegExp, p: number) => ((r.lastIndex = p), r.exec(raw));
  const next = () => {
    while (i < raw.length) {
      if (at(WS_RE, i)) i = WS_RE.lastIndex;
      else {
        const bm = at(BLK_RE, i);
        if (!bm) break;
        for (let d = 1, p = i + bm[0].length; d > 0; i = p = CMT_RE.lastIndex) {
          const cm = at(CMT_RE, p) ?? fbd("Unterminated block comment");
          d += Str.startsWith("/-")(cm[0]) ? 1 : -1;
        }
      }
    }
    const m = at(HDR_TOK_RE, i);
    const tok = m ? ((i = HDR_TOK_RE.lastIndex), m[0]) : "";
    if (/[«»]/.test(tok)) fbd(`Guillemet forbidden in header of ${path}`);
    return tok;
  };
  const imps: Array<string> = [];
  for (;;) {
    const t = next();
    if (t === "module" || t === "public") continue;
    if (t === "prelude" || t === "meta") fbd(`meta or prelude in ${path}`);
    if (t !== "import") break;
    let m = next();
    if (m === "all") m = next();
    if (!MOD_RE.test(m))
      fail({
        msg: `Invalid or relative import in ${path}`,
        code: "unaudited-import",
      });
    imps.push(m);
  }
  return imps;
};

export const scanClosure = ({
  c,
  dir,
  req,
  policy,
}: {
  readonly c: Pick<Cfg, "workspaceDir" | "expectedAxioms">;
  readonly dir: string;
  readonly req: VerifyRequest;
  readonly policy?: DepPolicy | undefined;
}) => {
  const impErr = (msg: string): never =>
    fail({ msg, code: "unaudited-import" });
  const mod = req.moduleName;
  if (!isAuditableModuleName(mod)) fail({ msg: `Invalid module: ${mod}` });
  for (const a of c.expectedAxioms ?? [])
    if (!CONST_RE.test(a) || badAx(a) || /^_private(?:\.|$)/.test(a))
      fail({ msg: `Invalid axiom: ${a}` });
  const realProj = unlinkedPath(dir);
  const realIn = (p: string, l: string) => {
    const rp = unlinkedPath(p);
    const r = P.relative(realProj, rp);
    if (r === "" || P.isAbsolute(r) || Str.startsWith("..")(r))
      impErr(`${l} escapes projectDir`);
    return rp;
  };
  const realSrc = realIn(P.resolve(c.workspaceDir, req.sourcePath), mod);
  if (!Str.endsWith(".lean")(realSrc))
    fail({ msg: `Not .lean: ${req.sourcePath}` });
  const rel = Str.slice(0, -5)(P.relative(realProj, realSrc));
  if (Str.replaceAll(P.sep, ".")(rel) !== mod)
    fail({ msg: `module mismatch ${mod}` });
  const files: Array<Pair> = [];
  const digests: Array<string> = [
    hexHash(`tc:${TOOLCHAIN}`),
    ...(policy === undefined ? [] : policyDigests(policy)),
    ...forbiddenDigests(policy?.forbidden ?? []),
  ];
  const [visiting, externals] = [mkSet(), mkSet()];
  const waveOf = new Map<string, number>();
  const waves: Array<Array<string>> = [];
  let stdRoot = false;
  const visit = (m: string): number => {
    if (visiting.has(m)) impErr(`Cyclic import: ${m}`);
    const known = waveOf.get(m);
    if (known !== undefined) return known;
    visiting.add(m);
    let wave = 0;
    const realMod = realIn(modFile({ d: realProj, m }), m);
    const text = readUtf8Strict(realMod);
    digests.push(hexHash(`mod:${m}\0${text}`));
    for (const imp of headerImports(text, realMod)) {
      if (imp === "Std") stdRoot = true;
      const local = existsSync(modFile({ d: realProj, m: imp }));
      const root = Str.split(".")(imp)[0];
      if (RES_ROOTS.has(root) && local) impErr(`Shadowing forbidden: ${imp}`);
      if (policy?.roots.has(root) === true) {
        refuseProjectShadow({ projectDir: realProj, root });
        externals.add(imp);
      } else if (local) wave = Math.max(wave, visit(imp) + 1);
      else if (!auditedToolchainImport(imp)) impErr(`Unaudited import: ${imp}`);
    }
    visiting.delete(m);
    waveOf.set(m, wave);
    (waves[wave] ??= []).push(m);
    files.push([m, text]);
    return wave;
  };
  visit(mod);
  const specHash = C.sha256Digest(Arr.join(sortStr(digests), "\n"));
  return {
    closure: Arr.map(files, ([m]) => m),
    waves,
    files,
    specHash,
    stdRoot,
    digests,
    externals: sortStr([...externals]),
  };
};

type ProofZoneResult = Result.Result<void, ReadonlyArray<ProofZoneViolation>>;
export const auditProofZoneDeclarations: {
  (zones: Args): (decls: ReadonlyArray<ModuleDeclaration>) => ProofZoneResult;
  (decls: ReadonlyArray<ModuleDeclaration>, zones: Args): ProofZoneResult;
} = dual(2, (decls: ReadonlyArray<ModuleDeclaration>, zones: Args) => {
  const zoneSet = new Set(zones);
  const bad: Array<ProofZoneViolation> = [];
  for (const d of decls)
    if (zoneSet.has(d.moduleName) && d.kind !== "theorem" && d.kind !== "lemma")
      bad.push({ moduleName: d.moduleName, name: d.name, kind: d.kind });
  return bad.length === 0 ? Result.void : Result.fail(bad);
});

const splitLines = (out: string) => {
  const norm = Str.replace(/\r\n?/g, "\n")(out);
  if (!Str.endsWith("\n")(norm)) spf("Driver output truncated");
  return Str.split("\n")(Str.slice(0, -1)(norm));
};

export const parseBuildOutput = ({
  out,
  nonce,
  expectedMods,
  budgetLoc = C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
}: {
  readonly out: string;
  readonly nonce: string;
  readonly expectedMods: number;
  readonly budgetLoc?: number | undefined;
}) => {
  const lines = splitLines(out);
  const pre = `^${nonce}:`;
  const version = `${pre}${KERNEL_PIN.driverVersionSrc}:(\\d+)$`;
  const drv = re({ s: version, f: "" }).exec(lines.pop() ?? "");
  const locRe = re({
    s: `${pre}MODLOC:(${MOD_TOK}):(\\d+):([a-z,]*):(${LIST_SRC})$`,
  });
  const meta = new Map<string, readonly [number, Args]>();
  const auxSet = mkSet();
  for (const line of lines) {
    const m = locRe.exec(line);
    if (!m) spf("Driver spoofing or bad version");
    meta.set(m[1] ?? "", [Number(m[2]), splitCsv(m[3] ?? "")]);
    for (const aux of splitCsv(m[4] ?? "")) auxSet.add(aux);
  }
  if (!drv || meta.size !== expectedMods) spf("Driver spoofing or bad version");
  const tcbLoc = Number(drv[1]);
  if (tcbLoc > budgetLoc)
    fail({
      msg: `TCB LOC ${String(tcbLoc)} exceeds budget`,
      code: "budget-exceeded",
    });
  return { tcbLoc, meta, auxSet };
};

const buildCompiledDefs = (
  defs: ReadonlyArray<RawDef>,
  comparedBy: SetMap,
  supportBy: SetMap
): ReadonlyArray<C.CompiledDefAuditEntry> => {
  const byName = new Map(Arr.map(defs, (d) => [d.name, d.calls] as const));
  const [byDigest, reached]: [SetMap, Set<string>] = [new Map(), mkSet()];
  const queue: Array<string> = [];
  for (const { name, bodyDigest } of defs) {
    addSet({ m: byDigest, k: bodyDigest, v: name });
    if (comparedBy.has(name) || supportBy.has(name)) queue.push(name);
  }
  for (let i = 0; i < queue.length; i += 1)
    for (const callee of byName.get(queue[i] ?? "") ?? [])
      if (byName.has(callee) && !reached.has(callee)) {
        reached.add(callee);
        queue.push(callee);
      }
  const mapDef = (d: RawDef): C.CompiledDefAuditEntry => {
    const { moduleName, kind, name, bodyDigest } = d;
    const [cmp, sup] = [comparedBy.get(name), supportBy.get(name)];
    const dups = sortStr(
      Arr.filter([...(byDigest.get(bodyDigest) ?? [])], (x) => x !== name)
    );
    const reason =
      dups.length > 0
        ? `duplicate unproved executable copy of ${joinCsv(dups)}`
        : "unreferenced executable definition";
    let copyStatus: C.CopyEnumStatus = { status: "left-out", reason };
    if (cmp !== undefined) copyStatus = { status: "compared" };
    else if (sup !== undefined) copyStatus = { status: "support" };
    else if (reached.has(name)) copyStatus = { status: "reached" };
    return {
      name,
      moduleName,
      kind,
      bodyDigest,
      referencedByTheorems: sortStr([
        ...new Set([...(cmp ?? []), ...(sup ?? [])]),
      ]),
      copyStatus,
      duplicateCopies: dups,
    };
  };
  return Arr.sortWith(Arr.map(defs, mapDef), (e) => e.name, Order.String);
};

const PremiseRows = Schema.fromJsonString(
  Schema.Array(Schema.Tuple([Schema.String, Schema.String, Schema.String]))
);
const decodePremises = Schema.decodeResult(PremiseRows);
const parsePremises = (raw: string): ReadonlyArray<C.SurvivingPremise> => {
  const rows = decodePremises(raw);
  if (Result.isFailure(rows)) spf("Premise provenance spoofing");
  return Arr.map(rows.success, ([binder, statement, exact]) => ({
    binder,
    statement,
    digest: C.sha256Digest(exact),
  }));
};

export const auditReceipt = ({
  req,
  sc,
  build: { tcbLoc, meta, auxSet },
  cfg,
  strictInternal,
  tags: [out, n, sbTag, memTag],
  budgetLoc,
  oleans,
  metaDeps = NO_META_DEPS,
  forbidden = [],
}: {
  readonly req: VerifyRequest;
  readonly sc: ReturnType<typeof scanClosure>;
  readonly build: WorkerBuild;
  readonly cfg: Cfg;
  readonly strictInternal: boolean;
  readonly tags: readonly [string, string, string, string];
  readonly budgetLoc: number;
  readonly oleans: ReadonlyArray<OleanArtifact>;
  readonly metaDeps?: MetaDeps | undefined;
  readonly forbidden?: Args | undefined;
}): LeanAuditReport => {
  const lines = splitLines(out);
  if (
    lines[0] !== `${n}:${KERNEL_PIN.startMarker}` ||
    lines.pop() !== `${n}:END`
  )
    spf("Axiom spoofing or bad version");
  const modRe = re({ s: `^${n}:MOD:(${MOD_TOK})$` });
  const rowRe = re({
    s: `^${n}:ROW:(${MOD_TOK}):(theorem|axiom|opaque|def|abbrev|instance|inductive|other):(0|1):(\\d+):'(${CONST_SRC})':'(${CONST_SRC})':(${LIST_SRC}):(${LIST_SRC}):(${LIST_SRC}):([^\\n]*)$`,
  });
  const metaRe = re({ s: `^${n}:META:(${MOD_TOK}):(${LIST_SRC})$` });
  const premRe = re({ s: `^${n}:PREM:(${CONST_SRC}):(\\[.*\\])$` });
  const vacRe = re({
    s: `^${n}:VAC:(${CONST_SRC}):(\\d+):(unconditioned|witnessed|unwitnessed|vacuous):(${CONST_SRC}|):(universal|groundRfl):(0|1):(0|1)$`,
  });
  const defMetaRe = re({
    s: `^${n}:DEFMETA:(${CONST_SRC}):(0|1):(0|1):(0|1):(0|1):(0|1):(0|1)$`,
  });
  const nonVacuityMode = cfg.nonVacuityMode ?? "refute-vacuous";
  const zones = cfg.proofOnlyModules ?? [];
  const prefixes = [...RES_ROOTS, ...(cfg.internalModulePrefixes ?? [])];
  const extra = new Set(
    Arr.filter(cfg.expectedAxioms ?? [], (a) => !STD_AX.has(a))
  );
  const [closureSet, zoneSet] = [new Set(sc.closure), new Set(zones)];
  const [seenMods, bad, seen] = [mkSet(), mkSet(), mkSet()];
  let i = 1;
  for (; i < lines.length; i += 1) {
    const m = modRe.exec(lines[i] ?? "")?.[1];
    if (m === undefined) break;
    const external = AENEAS_ROOTS.includes(Str.split(".")(m)[0]);
    if (!closureSet.has(m) && !external && stdTransOk({ m, full: sc.stdRoot }))
      continue;
    if (metaDeps.record !== "" && !closureSet.has(m) && isLibraryToolchain(m))
      continue;
    if (!MOD_RE.test(m) || !closureSet.has(m))
      fail({ msg: `Unaudited olean: ${m}`, code: "unaudited-import" });
    seenMods.add(m);
  }
  if (seenMods.size !== closureSet.size) spf("Module closure mismatch");
  const reuseTag =
    oleans.length === 0
      ? ""
      : `; reused-oleans=${String(oleans.length)}(${reusedOleanDigest(oleans)}); reused-loc=unmeasured${metaDeps.record}`;
  const claims: Array<C.SurfaceClaim> = [];
  const decls: Array<ModuleDeclaration> = [];
  const rawDefs: Array<RawDef> = [];
  const elaboratedDefs: Array<ElaboratedDefInfo> = [];
  const elaboratedTheorems: Array<ElaboratedTheoremInfo> = [];
  const vacuity: Array<C.TheoremVacuityOutcome> = [];
  const failures = new Map<string, string>();
  const [comparedBy, supportBy]: [SetMap, SetMap] = [new Map(), new Map()];
  const [laundered, intAx]: [Array<string>, Array<string>] = [[], []];
  let [theoremCount, atomicAssumptionCount] = [0, 0];
  const audited = mkSet();
  for (; i < lines.length; i += 1) {
    const mm = metaRe.exec(lines[i] ?? "");
    if (mm === null) break;
    const [, ms = "", axStr = ""] = mm;
    if (!metaDeps.modules.includes(ms) || audited.has(ms))
      spf("Library provenance spoofing");
    audited.add(ms);
    for (const ax of splitCsv(axStr)) {
      if (badAx(ax)) axErr(`Library module ${ms} depends on ${ax}`);
      if (!STD_AX.has(ax) && !extra.has(ax)) bad.add(ax);
    }
  }
  if (audited.size !== metaDeps.modules.length)
    spf("Library provenance spoofing");
  for (; i < lines.length; i += 1) {
    const rm = rowRe.exec(lines[i] ?? "");
    if (rm === null) spf("Axiom provenance spoofing");
    const [, ms, kind, isPub, m1s, name, userName, tr, vr, axStr, body] = rm;
    if (!ms || !name || !userName || seen.has(name))
      spf(`Duplicate constant: ${name ?? ""}`);
    if (kind === "axiom" && (STD_AX.has(userName) || badAx(name)))
      axErr(`Closure cannot declare ${name}`);
    if (kind === "opaque")
      fail({
        msg: `Opaque declaration forbidden: ${name}`,
        code: "opaque-declaration",
      });
    seen.add(name);
    const axs = splitCsv(axStr ?? "");
    for (const ax of axs) {
      if (badAx(ax)) axErr(`Lean declaration ${name} depends on ${ax}`);
      if (!STD_AX.has(ax) && !extra.has(ax)) bad.add(ax);
    }
    const metric = Number(m1s);
    const isCore = kind === "axiom" || kind === "theorem";
    if (Schema.is(ProofZoneDeclKind)(kind) && (isCore || !auxSet.has(name)))
      decls.push({ moduleName: ms, name: userName, kind });
    if (kind === "axiom") {
      atomicAssumptionCount += metric;
      const isInt = (p: string) =>
        under({ r: p, t: userName, sep: "." }) ||
        under({ r: p, t: ms, sep: "." });
      if (Arr.some(prefixes, isInt)) intAx.push(userName);
      if (isPub === "1")
        claims.push({ name, status: "assumed", evidence: "expected axiom" });
    } else if (kind === "theorem" && isPub === "1") {
      theoremCount += 1;
      const typeRefs = splitCsv(tr ?? "");
      const valueRefs = splitCsv(vr ?? "");
      for (const ref of typeRefs) addSet({ m: comparedBy, k: ref, v: name });
      for (const ref of valueRefs) addSet({ m: supportBy, k: ref, v: name });
      if (metric > 0) {
        laundered.push(name);
        atomicAssumptionCount += metric;
      }
      i += 1;
      const pm = premRe.exec(lines[i] ?? "");
      if (pm === null || pm[1] !== name) spf("Premise provenance spoofing");
      const premises = parsePremises(pm[2] ?? "");
      i += 1;
      const vm = vacRe.exec(lines[i] ?? "");
      if (vm === null || vm[1] !== name) spf("Vacuity provenance spoofing");
      const vStatusRaw = vm[3] ?? "";
      if (!Schema.is(C.VacuityStatus)(vStatusRaw))
        spf("Vacuity provenance spoofing");
      const univRaw = vm[5];
      if (univRaw !== "universal" && univRaw !== "groundRfl")
        spf("Universality provenance spoofing");
      elaboratedTheorems.push({
        name,
        moduleName: ms,
        universality: univRaw,
        isAuxiliary: vm[6] === "1",
        isDerived: vm[7] === "1",
        typeRefs: sortUnique(typeRefs),
        valueRefs: sortUnique(valueRefs),
      });
      const outcome: C.TheoremVacuityOutcome = {
        name,
        hypothesisCount: Number(vm[2]),
        status: vStatusRaw,
        ...(vm[4] && vStatusRaw !== "vacuous" ? { witnessTheorem: vm[4] } : {}),
      };
      const conditioned =
        outcome.hypothesisCount > 0 && vStatusRaw !== "unconditioned";
      if (premises.length > 0 && !conditioned)
        spf("Listed premises require a conditioned theorem with hypotheses");
      vacuity.push(outcome);
      const vacReason = C.nonVacuityFailure(outcome, nonVacuityMode);
      const part = vStatusRaw === "vacuous" && vm[4] ? ` (part ${vm[4]})` : "";
      if (vacReason !== undefined) failures.set(name, vacReason + part);
      let status: C.SurfaceStatus = Arr.some(axs, (a) => extra.has(a))
        ? "assumed"
        : "proven";
      if (vacReason !== undefined) status = "inconclusive";
      const base =
        axs.length > 0
          ? `lean4 kernel proof; axioms: ${Arr.join(axs, ",")}`
          : "lean4 kernel: axiom-free proof";
      const vacPart =
        outcome.status === "unconditioned"
          ? ""
          : `; non-vacuity=${outcome.status}${part}`;
      claims.push({
        name,
        status,
        evidence: `${base}${vacPart}; ${C.premisesEvidence(premises)}; mem=${memTag}; sandbox=${sbTag}${reuseTag}`,
        premises,
      });
    } else if (kind === "def" || kind === "abbrev" || kind === "instance") {
      i += 1;
      const dm = defMetaRe.exec(lines[i] ?? "");
      if (dm === null || dm[1] !== name) spf("Def metadata spoofing");
      const isPubMeta = dm[2] === "1";
      const isAux = dm[3] === "1" || auxSet.has(name);
      const isPropMeta = dm[4] === "1";
      const isType = dm[5] === "1";
      const isDerived = dm[6] === "1";
      const calls = sortUnique(splitCsv(vr ?? ""));
      elaboratedDefs.push({
        name,
        moduleName: ms,
        kind,
        isPublic: isPubMeta,
        isAuxiliary: isAux,
        isProp: isPropMeta,
        isType,
        isDerived,
        isChoiceSpec: dm[7] === "1",
        calls,
      });
      const includeCompiled =
        !isAux &&
        (kind === "def" ||
          kind === "abbrev" ||
          (isPubMeta && !isDerived && !isPropMeta && !isType));
      if (includeCompiled) {
        if (!body) spf("Malformed DEF row");
        rawDefs.push({
          moduleName: ms,
          kind,
          name,
          calls,
          bodyDigest: C.sha256Digest(body),
        });
      }
    }
  }
  let [customDefCount, specAndAssumptionsLoc, proofMachineryLoc] = [0, 0, 0];
  for (const [mod, [loc, declKinds]] of meta) {
    if (zoneSet.has(mod)) proofMachineryLoc += loc;
    else specAndAssumptionsLoc += loc;
    for (const dk of declKinds) {
      if (!Schema.is(ProofZoneDeclKind)(dk)) continue;
      if (dk !== "theorem" && dk !== "lemma" && dk !== "axiom")
        customDefCount += 1;
      decls.push({ moduleName: mod, name: `${mod}:ast:${dk}`, kind: dk });
    }
  }
  const pz = auditProofZoneDeclarations(decls, zones);
  if (Result.isFailure(pz))
    fail({
      msg: `Proof-zone violation: ${joinCsv(Arr.map(pz.failure, (v) => `${v.moduleName}:${v.kind}:${v.name}`))}`,
      code: "proof-zone-violation",
    });
  const intViol = Arr.dedupe(sortStr(intAx));
  if (strictInternal && intViol.length > 0)
    fail({
      msg: `Internal axiom violation: ${joinCsv(intViol)}`,
      code: "internal-axiom",
    });
  if (bad.size > 0)
    axErr(`Unexpected Lean axioms: ${joinCsv(sortStr([...bad]))}`);
  const sortedVacuity = Arr.sortWith(vacuity, (v) => v.name, Order.String);
  const sortedVacuous = sortStr([...failures.keys()]);
  if (strictInternal && failures.size > 0) {
    const details = Arr.map(sortedVacuous, (k) => `${k}: ${failures.get(k)}`);
    fail({
      msg: `Vacuous theorem: ${joinCsv(details)}`,
      code: "vacuous-theorem",
    });
  }
  const rootFile = Arr.findFirst(sc.files, ([m]) => m === req.moduleName);
  const moduleSourceHash =
    rootFile._tag === "Some" ? C.sha256Digest(rootFile.value[1]) : undefined;
  return {
    receipt: {
      moduleName: req.moduleName,
      specHash: sc.specHash,
      backend: "lean4",
      toolchain: TOOLCHAIN,
      tcbLoc,
      deBruijnBudgetLoc: budgetLoc,
      theoremCount,
      claims: Arr.sortWith(claims, (c) => c.name, Order.String),
      mode: strictInternal ? "strict" : "diagnostic",
      vacuity: sortedVacuity,
      ...(forbidden.length === 0 ? {} : { forbiddenDecls: [...forbidden] }),
      ...(oleans.length === 0
        ? {}
        : {
            reusedOleans: {
              modules: oleans.length,
              sha256: reusedOleanDigest(oleans),
              metaRoots: metaDeps.roots,
            },
          }),
      policy: C.makeVerificationPolicy({
        maxTcbLoc: budgetLoc,
        leanDeps: Arr.map(
          cfg.leanDeps ?? [],
          ({ root, sha256 = null, meta = false }) => ({ root, sha256, meta })
        ),
        sandboxMode: cfg.sandboxMode ?? "strict",
        allowAxioms: cfg.expectedAxioms ?? [],
        vacuityMode: nonVacuityMode,
      }),
    },
    metrics: {
      customDefCount,
      atomicAssumptionCount,
      internalAxiomViolations: intViol,
      specAndAssumptionsLoc,
      proofMachineryLoc,
    },
    parameterLaunderingTheorems: sortStr(laundered),
    compiledDefs: buildCompiledDefs(rawDefs, comparedBy, supportBy),
    vacuity: sortedVacuity,
    vacuousTheorems: sortedVacuous,
    ...(oleans.length === 0 ? {} : { reusedOleans: oleans }),
    ...(moduleSourceHash === undefined ? {} : { moduleSourceHash }),
    elaboratedDefs: Arr.sortWith(elaboratedDefs, (d) => d.name, Order.String),
    elaboratedTheorems: Arr.sortWith(
      elaboratedTheorems,
      (t) => t.name,
      Order.String
    ),
  };
};

export const authoredTheoremCount = (audit: LeanAuditReport): number =>
  Arr.filter(audit.elaboratedTheorems ?? [], (t) => !t.isDerived).length;

export const choiceTargetError = ({
  audit,
  moduleName,
  targets,
}: {
  readonly audit: LeanAuditReport;
  readonly moduleName: string;
  readonly targets: Args;
}): VerifierError | undefined => {
  const refused = Arr.filter(
    audit.elaboratedDefs ?? [],
    (d) => d.isChoiceSpec && targets.includes(d.name)
  );
  return refused.length === 0
    ? undefined
    : mkErr({
        m: moduleName,
        msg: `definition-choice ${moduleName}: emitter target depends on Classical.choice: ${joinCsv(Arr.map(refused, (d) => d.name))}`,
        code: "definition-choice",
      });
};

export const prepareLeanEnv = ({
  lean,
  env,
  eh,
}: {
  readonly lean: string;
  readonly env: EnvMap;
  readonly eh: string;
}) => {
  const abs = P.isAbsolute(lean);
  const bD = abs ? P.dirname(lean) : P.join(eh, "bin");
  const lp = Arr.join(Arr.dedupe([bD, "/usr/bin", "/bin"]), ":");
  const pv = process.platform === "win32" ? env.PATH : lp;
  const sr = abs ? P.dirname(P.dirname(canon(lean))) : "";
  const e0 = pv !== undefined ? { ...env, PATH: pv } : env;
  return sr !== "" && existsSync(P.join(sr, "lib/lean"))
    ? { ...e0, LEAN_SYSROOT: sr }
    : e0;
};

const OLEAN_ELAB_FLAGS = [
  "-DautoImplicit=false",
  "-DwarningAsError=true",
] as const;

const INSPECT_ERR_RE =
  /^uncaught exception: (missing-theorem|forbidden-syntax|opaque-declaration|unexpected-axiom|unaudited-import|unresolved-dependency|budget-exceeded|spoofing|invalid-input) /u;

export const wrapInspectErr =
  ({ mod, lbl, ms, closure }: Parameters<typeof wrapErr>[0]) =>
  (c: unknown) => {
    if (lbl === "statement-inspect" && typeof c === "string") {
      const { detail } = splitProtocol(c);
      const code = INSPECT_ERR_RE.exec(detail)?.[1];
      if (code !== undefined && Schema.is(VerifierDiagnosticCode)(code))
        return mkErr({ m: mod, msg: readable(detail), code });
    }
    return wrapErr({ mod, lbl, ms, closure })(c);
  };

export const inspectStatements = ({
  config: c,
  request: req,
}: {
  readonly config: StatementInspectConfig;
  readonly request: StatementInspectRequest;
}): Effect.Effect<
  StatementInspectReport,
  VerifierError,
  CPS.ChildProcessSpawner | FS.FileSystem
> =>
  Effect.gen(function* () {
    const mod = req.moduleName;
    const sync = <A>(f: () => A) => Effect.try({ try: f, catch: toErr(mod) });
    if (c.zeroCache !== undefined && c.zeroCache !== true)
      return yield* mkErr({
        m: mod,
        msg: "zeroCache cannot be disabled for statement inspection",
        code: "invalid-input",
      });
    const mode = c.sandboxMode ?? "strict";
    if (!Schema.is(SandboxMode)(mode))
      return yield* mkErr({
        m: mod,
        msg: "Invalid sandboxMode",
        code: "invalid-input",
      });
    if (mode === "off")
      return yield* mkErr({
        m: mod,
        msg: "OS sandbox cannot be disabled for strict statement inspection",
        code: "sandbox-unavailable",
      });
    const ms = c.timeoutMs ?? 60_000;
    if (!Number.isFinite(ms) || ms <= 0)
      return yield* mkErr({
        m: mod,
        msg: "Invalid timeoutMs",
        code: "invalid-input",
      });
    const mm = c.memoryMaxMiB ?? DEFAULT_MEMORY_MAX_MIB;
    if (!Number.isSafeInteger(mm) || mm < 64)
      return yield* mkErr({
        m: mod,
        msg: "Invalid memoryMaxMiB",
        code: "invalid-input",
      });
    if (req.includeImports === true && req.theorems !== undefined)
      return yield* mkErr({
        m: mod,
        msg: "includeImports cannot be combined with a theorems filter",
        code: "invalid-input",
      });
    const policy = yield* sync(() => resolveDepPolicy(c));
    const searchDirs = yield* sync(() => resolveSearchDirs(policy.searchDirs));
    const requestedTheorems = yield* sync(() => {
      if (req.theorems === undefined) return undefined;
      if (req.theorems.length === 0)
        fail({
          msg: "theorems filter must not be empty",
          code: "invalid-input",
        });
      for (const t of req.theorems)
        if (!CONST_RE.test(t) || badAx(t) || /^_private(?:\.|$)/u.test(t))
          fail({ msg: `Invalid theorem name: ${t}`, code: "invalid-input" });
      return sortUnique(req.theorems);
    });
    const [spawner, fs] = [
      yield* CPS.ChildProcessSpawner,
      yield* FS.FileSystem,
    ];
    const [env, eh] = pickEnv(process.env);
    const sharedDrvForProbes =
      c.driverCache !== undefined
        ? DRIVER_CACHES.get(c.driverCache)
        : undefined;
    const probeCache =
      sharedDrvForProbes !== undefined && c.sandboxCommand === undefined
        ? getSpawnerProbeCache({ cache: sharedDrvForProbes, spawner })
        : undefined;
    const sbKey = `strict|${env.PATH ?? ""}`;
    const sbHit = probeCache?.sb.get(sbKey);
    const sb =
      sbHit ??
      (yield* resolveSb({
        s: spawner,
        c: { ...c, sandboxMode: "strict" },
        ep: env.PATH,
      }));
    if (sb[0]) probeCache?.sb.set(sbKey, sb);
    if (!sb[0])
      return yield* mkErr({
        m: mod,
        msg: "OS sandbox unavailable for strict statement inspection",
        code: "sandbox-unavailable",
      });
    const host = nodeProbeHost(process.env);
    const memKey = `${host.platform}|${host.probeBin}|${host.env.XDG_RUNTIME_DIR ?? ""}|${host.env.DBUS_SESSION_BUS_ADDRESS ?? ""}`;
    const memHit = probeCache?.mem.get(memKey);
    const g0 =
      memHit ??
      (yield* probeMemGuard({
        run: spawnOk(spawner),
        host,
        maxMiB: mm,
      }));
    probeCache?.mem.set(memKey, g0);
    const mg: MemGuard = { ...g0, maxMiB: mm };
    const [lean, checker] = yield* sync(() =>
      resolveBins({ c, eh, ep: env.PATH })
    );
    const local = yield* sync(() =>
      scanClosure({
        c,
        dir: P.resolve(c.projectDir),
        policy,
        req: {
          moduleName: req.moduleName,
          specHash: req.specHash ?? "unpinned",
          sourcePath: req.sourcePath,
        },
      })
    );
    const external = local.externals.length > 0;
    const checkSpecPin = (specHash: C.Sha256Digest) => {
      if (
        req.specHash !== undefined &&
        req.specHash !== "unpinned" &&
        req.specHash !== specHash
      )
        fail({ msg: `spec hash ${specHash} != pinned ${req.specHash}` });
    };
    if (!external) yield* sync(() => checkSpecPin(local.specHash));
    const stg = yield* fs.makeTempDirectoryScoped({ prefix: "ps-show-" });
    const tmpDir = yield* fs.makeTempDirectoryScoped({
      prefix: "ps-show-tmp-",
    });
    yield* Effect.forEach(
      local.files,
      ([m, t]: Pair) => {
        const d = P.join(stg, `${Str.replace(/\./g, P.sep)(m)}.lean`);
        return Effect.andThen(
          fs.makeDirectory(P.dirname(d), { recursive: true }),
          fs.writeFileString(d, t)
        );
      },
      { concurrency: 1 }
    );
    const e1 = prepareLeanEnv({ lean, env, eh });
    const [rS, rT] = [realpathSync(stg), realpathSync(tmpDir)];
    const oleanStage = yield* makeOleanStage({ fs, prefix: "ps-show-dep-" });
    const { depDir } = oleanStage;
    const extraLeanPaths = external ? [depDir] : [];
    const sEnv = mkSbEnv({ e: e1, s: rS, t: rT, extraLeanPaths });
    const stdAllowedPrefixes =
      policy.metaRoots.size === 0 ? STD_ALLOWED : [...STD_ALLOWED, "Lean"];
    const sharedDrv =
      c.driverCache !== undefined
        ? (DRIVER_CACHES.get(c.driverCache) ?? getProcessBinCache())
        : getProcessBinCache();
    const [[drvDirResolved, drvBin], [inspectDirResolved, inspectBin]] =
      yield* Effect.all(
        [
          compileCachedLeanBin({
            cache: sharedDrv,
            sandboxBin: sb[1],
            s: spawner,
            fs,
            lean,
            env: e1,
            name: "d",
            src: policy.drvSrc,
            timeoutMs: ms,
            opts: { guard: mg },
          }),
          compileCachedLeanBin({
            cache: sharedDrv,
            sandboxBin: sb[1],
            s: spawner,
            fs,
            lean,
            env: e1,
            name: "inspect",
            src: withMetaRoots({
              source: buildStatementInspectorSource(stdAllowedPrefixes),
              metaRoots: policy.metaRoots,
            }),
            timeoutMs: ms,
            opts: { guard: mg },
          }),
        ],
        { concurrency: 2 }
      );
    const run = (lbl: string, command: string, args: Args, o?: StepO) => {
      const inv = buildSandboxInvocation({
        platform: sb[2],
        sandboxBin: sb[1],
        stageDir: rS,
        tmpDir: rT,
        writableStage: o?.rw,
        driverDir: o?.drv,
        extraLeanPaths,
        elanHome: eh,
        env: sEnv,
        command,
        args,
      });
      return execP({
        s: spawner,
        c0: inv.command,
        a0: inv.args,
        o: { cwd: rS, env: inv.env },
        g: mg,
      }).pipe(
        Effect.timeout(Duration.millis(ms)),
        Effect.mapError(afterModules(args)),
        Effect.mapError(
          wrapInspectErr({ mod, lbl, ms, closure: local.closure })
        )
      );
    };
    const rnd = () => randomBytes(8).toString("hex");
    const oleans = external
      ? yield* stageExternalOleans({
          spawner,
          fs,
          lean,
          env: e1,
          sandboxBin: sb[1],
          guard: mg,
          timeoutMs: ms,
          nonce: rnd,
          run,
          stage: oleanStage,
          projectDir: realpathSync(P.resolve(c.projectDir)),
          dirs: searchDirs,
          roots: policy.roots,
          metaRoots: policy.metaRoots,
          seeds: local.externals,
        })
      : [];
    const sc = external
      ? {
          closure: [...Arr.map(oleans, (o) => o.moduleName), ...local.closure],
          specHash: bindSpecHash({ digests: local.digests, oleans }),
        }
      : local;
    yield* sync(() => {
      checkRootPins({ roots: policy.roots, oleans });
      checkSpecPin(sc.specHash);
    });
    const dPre =
      drvBin === ""
        ? [...leanJ, "--run", P.join(drvDirResolved, "d.lean")]
        : [];
    const runWorker = (command: string, workerNonce: string, args: Args) =>
      Effect.flatMap(
        run(
          command === "build" ? "lean build" : "kernel replay",
          drvBin || lean,
          [...dPre, command, workerNonce, ...args],
          { rw: command === "build", drv: drvDirResolved }
        ),
        ({ out, err }) =>
          Str.trim(err) !== ""
            ? mkErr({ m: mod, msg: `Stderr: ${err}`, code: "process-failed" })
            : Effect.succeed(out)
      );
    const parse = (out: string, workerNonce: string) =>
      parseBuildOutput({
        out,
        nonce: workerNonce,
        expectedMods: 1,
        budgetLoc: policy.budgetLoc,
      });
    yield* buildModules({
      closure: local.closure,
      files: local.files,
      stageDir: rS,
      stdRoot: local.stdRoot,
      nonce: rnd,
      run: (workerNonce, args) => runWorker("build", workerNonce, args),
      parse,
    });
    const nonce = rnd();
    const pre =
      inspectBin === ""
        ? [...leanJ, "--run", P.join(inspectDirResolved, "inspect.lean")]
        : [];
    const replay = exactReplay({
      closure: sc.closure,
      nonce: rnd,
      checker: (m) => run("leanchecker", checker, [m]),
      driver: (replayNonce, m) => runWorker("replay", replayNonce, [m]),
    });
    const [, { out, err }] = yield* Effect.all(
      [
        Effect.forEach(sc.closure, replay, { concurrency: 2 }),
        run(
          "statement-inspect",
          inspectBin || lean,
          [
            ...pre,
            nonce,
            req.moduleName,
            String(sc.closure.length),
            ...sc.closure,
            ...(req.includeImports === true ? ["--imports"] : []),
            ...(requestedTheorems ?? []),
          ],
          { drv: inspectDirResolved }
        ),
      ],
      { concurrency: 2 }
    );
    if (Str.trim(err) !== "")
      return yield* mkErr({
        m: mod,
        msg: `Stderr: ${err}`,
        code: "process-failed",
      });
    yield* sync(() => recheckStagedOleans({ stageDir: depDir, oleans }));
    const parsed = parseStatementInspectorOutput({
      output: out,
      nonce,
      expectedVersion: KERNEL_VERSION,
      toolchain: TOOLCHAIN,
      moduleName: req.moduleName,
      specHash: sc.specHash,
      closureModules: sc.closure,
      stdAllowedPrefixes,
      metaRoots: policy.metaRoots,
      expectedAxioms: c.expectedAxioms,
      requestedTheorems,
      includeImports: req.includeImports,
      sandbox: SB_TAG[sb[2]],
      memGuard: mg.kind,
    });
    if (Result.isFailure(parsed))
      return yield* mkErr({
        m: mod,
        msg: parsed.failure.message,
        code: parsed.failure.code,
      });
    return parsed.success;
  }).pipe(Effect.scoped, Effect.mapError(toErr(req.moduleName)));

export const auditOlean = ({
  path,
  sandboxMode = "strict",
}: {
  readonly path: string;
  readonly sandboxMode?: SandboxMode;
}) =>
  Effect.gen(function* () {
    if (sandboxMode === "off")
      return yield* mkErr({
        m: path,
        msg: "OS sandbox cannot be disabled for untrusted olean audit",
        code: "sandbox-unavailable",
      });
    const [s, fs] = [yield* CPS.ChildProcessSpawner, yield* FS.FileSystem];
    const [base, eh] = pickEnv(process.env);
    const stageDir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-olean-" });
    const tmpDir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-tmp-" });
    const sb = yield* resolveSb({
      s,
      c: { projectDir: stageDir, workspaceDir: stageDir, sandboxMode },
      ep: base.PATH,
    });
    if (!sb[0])
      return yield* mkErr({
        m: path,
        msg: "OS sandbox unavailable for untrusted olean audit",
        code: "sandbox-unavailable",
      });
    const bin = P.join(eh, KERNEL_PIN.elanBinDir);
    const rawCommand = P.join(
      bin,
      process.platform === "win32" ? "lean.exe" : "lean"
    );
    const cmdIdent = resolveExecutableIdentity({ command: rawCommand });
    if (Result.isFailure(cmdIdent))
      return yield* mkErr({
        m: path,
        msg: `Missing lean executable: ${rawCommand}`,
        code: "process-failed",
      });
    const command = cmdIdent.success.path;
    const env = mkSbEnv({
      e: { ...base, LEAN_SYSROOT: P.dirname(bin), PATH: bin },
      s: stageDir,
      t: tmpDir,
    });
    const guard = yield* probeMemGuard({
      run: spawnOk(s),
      host: nodeProbeHost(process.env),
      maxMiB: DEFAULT_MEMORY_MAX_MIB,
    });
    const [oDir, oBin] = yield* compileCachedLeanBin({
      cache: getProcessBinCache(),
      sandboxBin: sb[1],
      s,
      fs,
      lean: command,
      env,
      name: "olean",
      src: OLEAN_INSPECTOR,
      timeoutMs: 20_000,
      opts: { guard, extraLeanArgs: OLEAN_ELAB_FLAGS },
    });
    const dest = P.join(stageDir, "input.olean");
    yield* fs.copyFile(path, dest);
    yield* Effect.forEach(
      [".server", ".private"],
      (suffix) =>
        Effect.flatMap(fs.exists(path + suffix), (exists) =>
          exists ? fs.copyFile(path + suffix, dest + suffix) : Effect.void
        ),
      { concurrency: 1 }
    );
    const inv = buildSandboxInvocation({
      platform: sb[2],
      sandboxBin: sb[1],
      stageDir,
      tmpDir,
      driverDir: oDir,
      elanHome: eh,
      env,
      command: oBin !== "" ? oBin : command,
      args:
        oBin !== ""
          ? []
          : [
              ...leanJ,
              ...OLEAN_ELAB_FLAGS,
              "--run",
              P.join(oDir, "olean.lean"),
            ],
    });
    const { out, err } = yield* execP({
      s,
      c0: inv.command,
      a0: inv.args,
      o: { cwd: stageDir, env: inv.env },
      g: guard,
    }).pipe(
      Effect.timeout(Duration.seconds(20)),
      Effect.mapError(wrapErr({ mod: path, lbl: "audit", ms: 20_000 }))
    );
    if (err || Str.trim(out) !== `OK:${KERNEL_VERSION}`)
      return yield* mkErr({
        m: path,
        msg: err || out,
        code: "process-failed",
      });
  }).pipe(Effect.scoped, Effect.mapError(toErr(path)));
