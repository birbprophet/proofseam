import { existsSync, readFileSync, realpathSync } from "node:fs";
import * as P from "node:path";

import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  addSet,
  type Args,
  axErr,
  badAx,
  type Cfg,
  CONST_RE,
  CONST_SRC,
  fail,
  hexHash,
  joinCsv,
  KERNEL_PIN,
  type LeanAuditReport,
  LIST_SRC,
  mkSet,
  MOD_RE,
  MOD_TOK,
  modFile,
  type ModuleDeclaration,
  type Pair,
  ProofZoneDeclKind,
  type ProofZoneViolation,
  type RawDef,
  re,
  RES_ROOTS,
  type SetMap,
  sortStr,
  spf,
  splitCsv,
  STD_AX,
  stdOk,
  stdTransOk,
  TOOLCHAIN,
  under,
  type VerifyRequest,
} from "./types.ts";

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
}: {
  readonly c: Pick<Cfg, "workspaceDir" | "expectedAxioms">;
  readonly dir: string;
  readonly req: VerifyRequest;
}) => {
  const impErr = (msg: string): never =>
    fail({ msg, code: "unaudited-import" });
  const mod = req.moduleName;
  if (!MOD_RE.test(mod) || RES_ROOTS.has(Str.split(".")(mod)[0]))
    fail({ msg: `Invalid module: ${mod}` });
  for (const a of c.expectedAxioms ?? [])
    if (!CONST_RE.test(a) || badAx(a) || /^_private(?:\.|$)/.test(a))
      fail({ msg: `Invalid axiom: ${a}` });
  const realProj = realpathSync(dir);
  const realIn = (p: string, l: string) => {
    const rp = realpathSync(p);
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
  const digests: Array<string> = [hexHash(`tc:${TOOLCHAIN}`)];
  const [visiting, seen] = [mkSet(), mkSet()];
  let stdRoot = false;
  const visit = (m: string) => {
    if (visiting.has(m)) impErr(`Cyclic import: ${m}`);
    if (seen.has(m)) return;
    visiting.add(m);
    const realMod = realIn(modFile({ d: realProj, m }), m);
    const text = readFileSync(realMod, "utf8");
    digests.push(hexHash(`mod:${m}\0${text}`));
    for (const imp of headerImports(text, realMod)) {
      if (imp === "Std") stdRoot = true;
      const local = existsSync(modFile({ d: realProj, m: imp }));
      const root = Str.split(".")(imp)[0];
      if (RES_ROOTS.has(root) && local) impErr(`Shadowing forbidden: ${imp}`);
      if (local) visit(imp);
      else if (root !== "Init" && !stdOk(imp))
        impErr(`Unaudited import: ${imp}`);
    }
    visiting.delete(m);
    seen.add(m);
    files.push([m, text]);
  };
  visit(mod);
  const specHash = C.sha256Digest(Arr.join(sortStr(digests), "\n"));
  return { closure: Arr.map(files, ([m]) => m), files, specHash, stdRoot };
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
}: {
  readonly out: string;
  readonly nonce: string;
  readonly expectedMods: number;
}) => {
  const lines = splitLines(out);
  const pre = `^${nonce}:`;
  const drv = re({
    s: `${pre}${KERNEL_PIN.driverVersionSrc}:(\\d+)$`,
    f: "",
  }).exec(lines.pop() ?? "");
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
  if (tcbLoc > C.DEFAULT_DE_BRUIJN_BUDGET_LOC)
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
    const same = [...(byDigest.get(bodyDigest) ?? [])];
    const dups = sortStr(Arr.filter(same, (x) => x !== name));
    const reason =
      dups.length > 0
        ? `duplicate unproved executable copy of ${joinCsv(dups)}`
        : "unreferenced executable definition";
    let copyStatus: C.CopyEnumStatus = { status: "left-out", reason };
    if (cmp !== undefined) copyStatus = { status: "compared" };
    else if (sup !== undefined) copyStatus = { status: "support" };
    else if (reached.has(name)) copyStatus = { status: "reached" };
    const refs = sortStr([...new Set([...(cmp ?? []), ...(sup ?? [])])]);
    return {
      name,
      moduleName,
      kind,
      bodyDigest,
      referencedByTheorems: refs,
      copyStatus,
      duplicateCopies: dups,
    };
  };
  return Arr.sortWith(Arr.map(defs, mapDef), (e) => e.name, Order.String);
};

export const auditReceipt = ({
  req,
  sc,
  build: { tcbLoc, meta, auxSet },
  cfg,
  strictInternal,
  tags: [out, n, sbTag, memTag],
}: {
  readonly req: VerifyRequest;
  readonly sc: ReturnType<typeof scanClosure>;
  readonly build: ReturnType<typeof parseBuildOutput>;
  readonly cfg: Cfg;
  readonly strictInternal: boolean;
  readonly tags: readonly [string, string, string, string];
}): LeanAuditReport => {
  const lines = splitLines(out);
  if (
    lines[0] !== `${n}:${KERNEL_PIN.startMarker}` ||
    lines.pop() !== `${n}:END`
  )
    spf("Axiom spoofing or bad version");
  const modRe = re({ s: `^${n}:MOD:(${MOD_TOK})$` });
  const rowRe = re({
    s: `^${n}:ROW:(${MOD_TOK}):(theorem|axiom|opaque|def|abbrev|inductive|other):(0|1):(\\d+):'(${CONST_SRC})':'(${CONST_SRC})':(${LIST_SRC}):(${LIST_SRC}):(${LIST_SRC}):([^\\n]*)$`,
  });
  const vacRe = re({
    s: `^${n}:VAC:(${CONST_SRC}):(\\d+):(unconditioned|witnessed|unwitnessed|vacuous):(${CONST_SRC}|)$`,
  });
  const nonVacuityMode: C.NonVacuityMode =
    cfg.nonVacuityMode ?? "refute-vacuous";
  const zones = cfg.proofOnlyModules ?? [];
  const prefixes = [...RES_ROOTS, ...(cfg.internalModulePrefixes ?? [])];
  const exp = cfg.expectedAxioms ?? [];
  const extra = new Set(Arr.filter(exp, (a) => !STD_AX.has(a)));
  const [closureSet, zoneSet] = [new Set(sc.closure), new Set(zones)];
  const [seenMods, bad, seen] = [mkSet(), mkSet(), mkSet()];
  let i = 1;
  for (; i < lines.length; i += 1) {
    const m = modRe.exec(lines[i] ?? "")?.[1];
    if (m === undefined) break;
    if (!closureSet.has(m) && stdTransOk({ m, full: sc.stdRoot })) continue;
    if (!MOD_RE.test(m) || !closureSet.has(m))
      fail({ msg: `Unaudited olean: ${m}`, code: "unaudited-import" });
    seenMods.add(m);
  }
  if (seenMods.size !== closureSet.size) spf("Module closure mismatch");
  const claims: Array<C.SurfaceClaim> = [];
  const decls: Array<ModuleDeclaration> = [];
  const rawDefs: Array<RawDef> = [];
  const vacuity: Array<C.TheoremVacuityOutcome> = [];
  const vacuousTheorems: Array<string> = [];
  const [comparedBy, supportBy]: [SetMap, SetMap] = [new Map(), new Map()];
  const [laundered, intAx]: [Array<string>, Array<string>] = [[], []];
  let [theoremCount, atomicAssumptionCount] = [0, 0];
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
      for (const ref of splitCsv(tr ?? ""))
        addSet({ m: comparedBy, k: ref, v: name });
      for (const ref of splitCsv(vr ?? ""))
        addSet({ m: supportBy, k: ref, v: name });
      if (metric > 0) {
        laundered.push(name);
        atomicAssumptionCount += metric;
      }
      i += 1;
      const vm = vacRe.exec(lines[i] ?? "");
      if (vm === null || vm[1] !== name) spf("Vacuity provenance spoofing");
      const vStatusRaw = vm[3] ?? "";
      if (!Schema.is(C.VacuityStatus)(vStatusRaw))
        spf("Vacuity provenance spoofing");
      const outcome: C.TheoremVacuityOutcome = {
        name,
        hypothesisCount: Number(vm[2]),
        status: vStatusRaw,
        ...(vm[4] ? { witnessTheorem: vm[4] } : {}),
      };
      vacuity.push(outcome);
      const vacReason = C.nonVacuityFailure(outcome, nonVacuityMode);
      if (vacReason !== undefined) vacuousTheorems.push(name);
      const hasExtraAx = Arr.some(axs, (a) => extra.has(a));
      let status: C.SurfaceStatus = hasExtraAx ? "assumed" : "proven";
      if (vacReason !== undefined) status = "inconclusive";
      const base =
        axs.length > 0
          ? `lean4 kernel proof; axioms: ${Arr.join(axs, ",")}`
          : "lean4 kernel: axiom-free proof";
      const vacPart =
        outcome.status === "unconditioned"
          ? ""
          : `; non-vacuity=${outcome.status}`;
      const evidence = `${base}${vacPart}; mem=${memTag}; sandbox=${sbTag}`;
      claims.push({ name, status, evidence });
    } else if ((kind === "def" || kind === "abbrev") && !auxSet.has(name)) {
      if (!body) spf("Malformed DEF row");
      rawDefs.push({
        moduleName: ms,
        kind,
        name,
        calls: splitCsv(vr ?? ""),
        bodyDigest: C.sha256Digest(body),
      });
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
  if (Result.isFailure(pz)) {
    const fmt = (v: ProofZoneViolation) =>
      `${v.moduleName}:${v.kind}:${v.name}`;
    fail({
      msg: `Proof-zone violation: ${joinCsv(Arr.map(pz.failure, fmt))}`,
      code: "proof-zone-violation",
    });
  }
  const intViol = Arr.dedupe(sortStr(intAx));
  if (strictInternal && intViol.length > 0)
    fail({
      msg: `Internal axiom violation: ${joinCsv(intViol)}`,
      code: "internal-axiom",
    });
  if (bad.size > 0)
    axErr(`Unexpected Lean axioms: ${joinCsv(sortStr([...bad]))}`);
  const sortedVacuity = Arr.sortWith(vacuity, (v) => v.name, Order.String);
  const sortedVacuous = sortStr(vacuousTheorems);
  if (strictInternal && sortedVacuous.length > 0) {
    const details = Arr.map(
      Arr.filter(sortedVacuity, (v) => sortedVacuous.includes(v.name)),
      (v) => `${v.name}: ${C.nonVacuityFailure(v, nonVacuityMode) ?? v.status}`
    );
    fail({
      msg: `Vacuous theorem: ${joinCsv(details)}`,
      code: "vacuous-theorem",
    });
  }
  return {
    receipt: {
      moduleName: req.moduleName,
      specHash: sc.specHash,
      backend: "lean4",
      toolchain: TOOLCHAIN,
      tcbLoc,
      deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
      theoremCount,
      claims: Arr.sortWith(claims, (c) => c.name, Order.String),
      mode: strictInternal ? "strict" : "diagnostic",
      vacuity: sortedVacuity,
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
  };
};
