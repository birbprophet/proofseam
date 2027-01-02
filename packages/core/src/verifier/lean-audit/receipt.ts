import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import type { WorkerBuild } from "../module-workers.ts";
import {
  type MetaDeps,
  NO_META_DEPS,
  reusedOleanDigest,
} from "../olean-deps.ts";
import {
  addSet,
  AENEAS_ROOTS,
  type Args,
  axErr,
  badAx,
  type Cfg,
  CONST_SRC,
  type ElaboratedDefInfo,
  type ElaboratedTheoremInfo,
  fail,
  joinCsv,
  KERNEL_PIN,
  type LeanAuditReport,
  LIST_SRC,
  mkSet,
  isLibraryToolchain,
  MOD_RE,
  MOD_TOK,
  type ModuleDeclaration,
  type OleanArtifact,
  ProofZoneDeclKind,
  type RawDef,
  re,
  RES_ROOTS,
  type SetMap,
  sortStr,
  spf,
  splitCsv,
  STD_AX,
  stdTransOk,
  TOOLCHAIN,
  under,
  type VerifyRequest,
} from "../types.ts";
import {
  scanClosure,
  sortUnique,
  auditProofZoneDeclarations,
} from "./closure.ts";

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
