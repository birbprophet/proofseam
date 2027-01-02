import { existsSync } from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import { readUtf8Strict, unlinkedPath } from "../../strict-utf8.ts";
import { forbiddenDigests } from "../forbidden-decls.ts";
import {
  type DepPolicy,
  policyDigests,
  refuseProjectShadow,
} from "../olean-deps.ts";
import {
  type Args,
  auditedToolchainImport,
  badAx,
  type Cfg,
  CONST_RE,
  fail,
  hexHash,
  mkSet,
  isAuditableModuleName,
  MOD_RE,
  modFile,
  type ModuleDeclaration,
  type Pair,
  type ProofZoneViolation,
  RES_ROOTS,
  sortStr,
  TOOLCHAIN,
  type VerifyRequest,
} from "../types.ts";

export const sortUnique = (xs: ReadonlyArray<string>) =>
  Arr.dedupe(sortStr(xs));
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
