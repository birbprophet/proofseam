import * as A from "effect/Array";
import * as Match from "effect/Match";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/String";
import * as Toml from "smol-toml";

import {
  cargoTomlString,
  findCh,
  isStrArr,
  isTomlObj,
  normC,
  normR,
  type OptN,
  type OptS,
  resolveLocalPathDepClosure,
  type SArr,
} from "./rust-crate-toml.ts";
import { extractQualifiedRustFunctionNames } from "./rust-guard.ts";
import { stripRustCfgTestAst } from "./rust-syntax.ts";

const { fail: f, isFailure: bad, succeed: ok } = Result;

export const stripRustCfgTestItems = stripRustCfgTestAst;

const WS_TRIO = ["members", "default-members", "exclude"] as const;
type WsTrioKey = (typeof WS_TRIO)[number];
type TomlAssignment = {
  readonly key: WsTrioKey;
  readonly start: number;
  readonly end: number;
};

const fmtTomlStringArray = (xs: SArr) => {
  const raw = S.trim(Toml.stringify({ a: [...xs] }));
  return S.replace(/^a = \[ ?(.*?) ?\]$/u, "[$1]")(raw);
};

const scanTomlArrayEnd = (src: string, start: number): OptN => {
  let depth = 0;
  let inStr: "" | '"' | "'" = "";
  let i = start;
  while (i < src.length) {
    const c = src[i] ?? "";
    if (inStr !== "") {
      if (inStr === '"' && c === "\\") i += 2;
      else {
        if (c === inStr) inStr = "";
        i += 1;
      }
      continue;
    }
    if (c === "#") {
      const nl = findCh({ src, ch: "\n", start: i });
      if (nl < 0) return undefined;
      i = nl + 1;
      continue;
    }
    if (c === '"' || c === "'") {
      inStr = c;
      i += 1;
      continue;
    }
    if (c === "[") depth += 1;
    else if (c === "]") {
      depth -= 1;
      if (depth < 0) return undefined;
      if (depth === 0) {
        let j = i + 1;
        while (
          j < src.length &&
          (src[j] === " " || src[j] === "\t" || src[j] === "\r")
        )
          j += 1;
        if (j < src.length && src[j] === "#") {
          const nl = findCh({ src, ch: "\n", start: j });
          return nl < 0 ? src.length : nl + 1;
        }
        if (j >= src.length) return src.length;
        if (src[j] === "\n") return j + 1;
        return undefined;
      }
    } else if (c === "\n" && depth === 0) return undefined;
    i += 1;
  }
  return undefined;
};

const findWorkspaceAssignments = (
  toml: string
): ReadonlyMap<WsTrioKey, TomlAssignment> | undefined => {
  const anyH = /^[ \t]*\[\[?[^[\]\r\n]+\]?\]/u;
  const wsH = /^[ \t]*\[[ \t]*workspace[ \t]*\][ \t]*(?:#.*)?\r?$/u;
  const keyR = /^[ \t]*(members|default-members|exclude)[ \t]*=/u;
  const found = new Map<WsTrioKey, TomlAssignment>();
  let inWs = false;
  let pos = 0;
  while (pos < toml.length) {
    const nl = findCh({ src: toml, ch: "\n", start: pos });
    const lineEnd = nl < 0 ? toml.length : nl;
    const nextPos = nl < 0 ? toml.length : nl + 1;
    const line = S.slice(pos, lineEnd)(toml);
    if (anyH.test(line)) {
      if (inWs) break;
      inWs = wsH.test(line);
      pos = nextPos;
      continue;
    }
    if (!inWs) {
      pos = nextPos;
      continue;
    }
    const hit = keyR.exec(line);
    const key = hit?.[1];
    if (key === "members" || key === "default-members" || key === "exclude") {
      if (found.has(key)) return undefined;
      const valueStart = pos + (hit?.[0].length ?? 0);
      const end = scanTomlArrayEnd(toml, valueStart);
      if (end === undefined) return undefined;
      found.set(key, { key, start: pos, end });
      pos = end;
      continue;
    }
    pos = nextPos;
  }
  return inWs ? found : undefined;
};

export const trimCargoWorkspaceToml = (i: {
  readonly toml: string;
  readonly selectedPaths: SArr;
}): OptS => {
  const selected = A.dedupe(A.map(i.selectedPaths, normR));
  if (selected.length === 0) return undefined;
  const parsed = Result.try(() => Toml.parse(i.toml));
  if (bad(parsed)) return undefined;
  const ws = parsed.success["workspace"];
  if (ws === undefined) return i.toml;
  if (!isTomlObj(ws)) return undefined;
  const rawMembers = ws["members"];
  const rawDefaults = ws["default-members"];
  const rawExclude = ws["exclude"];
  if (rawMembers !== undefined && !isStrArr(rawMembers)) return undefined;
  if (rawDefaults !== undefined && !isStrArr(rawDefaults)) return undefined;
  if (rawExclude !== undefined && !isStrArr(rawExclude)) return undefined;
  const rows = findWorkspaceAssignments(i.toml);
  if (rows === undefined) return undefined;
  const valuesByKey = new Map<WsTrioKey, SArr>();
  if (rawMembers !== undefined) valuesByKey.set("members", rawMembers);
  if (rawDefaults !== undefined)
    valuesByKey.set("default-members", rawDefaults);
  if (rawExclude !== undefined) valuesByKey.set("exclude", rawExclude);
  if (rows.size !== valuesByKey.size) return undefined;
  for (const key of valuesByKey.keys()) if (!rows.has(key)) return undefined;
  if (rawMembers === undefined) return i.toml;
  const selectedSet = new Set(selected);
  const omitted = new Set(
    A.filter(A.map(rawMembers, normR), (x) => !selectedSet.has(x))
  );
  const edits: Array<readonly [number, number, string]> = [];
  const put = (key: WsTrioKey, values: SArr, required: boolean) => {
    const row = rows.get(key);
    if (row === undefined) return;
    if (values.length === 0 && !required) {
      edits.push([row.start, row.end, ""]);
      return;
    }
    const hasNl = i.toml[row.end - 1] === "\n";
    edits.push([
      row.start,
      row.end,
      `${key} = ${fmtTomlStringArray(values)}${hasNl ? "\n" : ""}`,
    ]);
  };
  put(
    "members",
    A.filter(selected, (x) => x !== "."),
    true
  );
  if (rawDefaults !== undefined) {
    const kept = A.dedupe(
      A.filter(A.map(rawDefaults, normR), (x) => selectedSet.has(x))
    );
    put("default-members", kept, false);
  }
  if (rawExclude !== undefined) {
    const excluded = A.map(rawExclude, normR);
    if (A.some(excluded, (x) => selectedSet.has(x))) return undefined;
    const kept = A.dedupe(A.filter(excluded, (x) => !omitted.has(x)));
    put("exclude", kept, false);
  }
  let out = i.toml;
  for (const [start, end, text] of A.sort(
    edits,
    Order.mapInput(Order.Number, (x: readonly [number, number, string]) => x[0])
  ).reverse())
    out = `${S.slice(0, start)(out)}${text}${S.slice(end)(out)}`;
  return out;
};

const segsOf = (p: string) =>
  A.filter(S.split("/")(p), (x) => x !== "" && x !== ".");

export const resolveCrateMembers = (i: {
  readonly workspaceRoot: string;
  readonly crateRoot: string;
  readonly trim: boolean;
  readonly excludeCfgTest: boolean;
}): Result.Result<SArr, string> =>
  i.trim
    ? resolveLocalPathDepClosure(i)
    : ok([A.join(segsOf(i.crateRoot), "/") || "."]);

export interface CrateScopeOwner {
  readonly path: string;
  readonly main: boolean;
  readonly packageName: string;
  readonly crateIdent: string;
  readonly prefix: SArr;
}

export interface CrateScopeFile {
  readonly path: string;
  readonly source: string;
  readonly code: string;
  readonly owner: string;
  readonly module: SArr;
  readonly functions: SArr;
}

export interface CrateFunctionOwner {
  readonly id: string;
  readonly ownerPath: string;
  readonly ownerPackage: string;
  readonly ownerCrateIdent: string;
  readonly main: boolean;
  readonly localPath: string;
}

export interface CrateScope {
  readonly crateRoot: string;
  readonly memberPaths: SArr;
  readonly owners: ReadonlyArray<CrateScopeOwner>;
  readonly workspaceToml: OptS;
  readonly workspaceTrimmed: boolean;
  readonly files: ReadonlyArray<CrateScopeFile>;
  readonly qualifiedFunctions: SArr;
  readonly functionOwners: ReadonlyArray<CrateFunctionOwner>;
}

export type CrateScopeFailure =
  | { readonly _tag: "Trim" }
  | { readonly _tag: "CfgTest"; readonly path: string }
  | {
      readonly _tag: "Collision";
      readonly id: string;
      readonly owners: readonly [string, string];
    };

export const crateScopeFailureMessage = (e: CrateScopeFailure): string =>
  Match.valueTags(e, {
    Trim: () => "Workspace trim refused",
    CfgTest: (x) => `cfg(test) strip refused: ${x.path}`,
    Collision: (x) =>
      `Cross-owner function collision: ${x.id} defined by crates ${x.owners[0]} and ${x.owners[1]}`,
  });

type ScopeOwner = CrateScopeOwner & { readonly segs: SArr };

const ownerModule = (
  owners: ReadonlyArray<ScopeOwner>,
  rel: string
): { readonly owner: ScopeOwner; readonly module: SArr } | undefined => {
  const segs = segsOf(rel);
  for (const o of owners) {
    const at = o.segs.length;
    const hit =
      segs.length > at + 1 &&
      A.every(o.segs, (x, k) => segs[k] === x) &&
      segs[at] === "src";
    if (!hit) continue;
    const tail = segs.slice(at + 1);
    const last = tail[tail.length - 1] ?? "";
    if (tail.length === 1 && last === "lib.rs")
      return { owner: o, module: o.prefix };
    const dirs = tail.slice(0, -1);
    if (last === "mod.rs") return { owner: o, module: [...o.prefix, ...dirs] };
    return {
      owner: o,
      module: [...o.prefix, ...dirs, S.replace(/\.rs$/u, "")(last)],
    };
  }
  return undefined;
};

const scopeCode = (
  i: {
    readonly excludeCfgTest: boolean;
    readonly strippedContents?: ReadonlyMap<string, string> | undefined;
  },
  rel: string,
  source: string
): OptS =>
  i.excludeCfgTest
    ? (i.strippedContents?.get(rel) ?? stripRustCfgTestItems(source))
    : source;

const functionOwner = (o: ScopeOwner, id: string): CrateFunctionOwner => ({
  id,
  ownerPath: o.path,
  ownerPackage: o.packageName,
  ownerCrateIdent: o.crateIdent,
  main: o.main,
  localPath: A.join(A.drop(S.split("::")(id), o.prefix.length), "::"),
});

export const resolveCrateScope = (i: {
  readonly crateRoot: string;
  readonly memberPaths: SArr;
  readonly contents: ReadonlyMap<string, string>;
  readonly excludeCfgTest: boolean;
  readonly trim?: boolean | undefined;
  readonly workspaceToml?: string | undefined;
  readonly strippedContents?: ReadonlyMap<string, string> | undefined;
  readonly reuse?: CrateScope | undefined;
}): Result.Result<CrateScope, CrateScopeFailure> => {
  const key = (p: string) => A.join(segsOf(p), "/") || ".";
  const main = key(i.crateRoot);
  const memberPaths = A.sort(
    A.dedupe([main, ...A.map(i.memberPaths, key)]),
    Order.String
  );
  const owners: ReadonlyArray<ScopeOwner> = A.map(memberPaths, (p) => {
    const segs = segsOf(p);
    const toml = i.contents.get(A.join([...segs, "Cargo.toml"], "/")) ?? "";
    const packageName =
      cargoTomlString({ toml, section: "package", key: "name" }) ??
      segs[segs.length - 1] ??
      "crate";
    const isMain = p === main;
    const crateIdent = normC(packageName);
    return {
      path: p,
      segs,
      main: isMain,
      packageName,
      crateIdent,
      prefix: isMain ? [] : [crateIdent],
    };
  });
  const identOwner = new Map<string, string>();
  for (const o of owners) {
    const prev = identOwner.get(o.crateIdent);
    if (prev !== undefined)
      return f({ _tag: "Collision", id: o.crateIdent, owners: [prev, o.path] });
    identOwner.set(o.crateIdent, o.path);
  }
  const byDepth = A.sort(
    owners,
    Order.mapInput(Order.Number, (o: { readonly segs: SArr }) => -o.segs.length)
  );
  const trimmed =
    i.trim === true && i.workspaceToml !== undefined
      ? trimCargoWorkspaceToml({
          toml: i.workspaceToml,
          selectedPaths: memberPaths,
        })
      : i.workspaceToml;
  if (i.workspaceToml !== undefined && trimmed === undefined)
    return f({ _tag: "Trim" });
  const prior = new Map(
    A.map(i.reuse?.files ?? [], (x) => [x.path, x] as const)
  );
  const files: Array<CrateScopeFile> = [];
  const byId = new Map<string, CrateFunctionOwner>();
  for (const rel of A.sort([...i.contents.keys()], Order.String)) {
    if (!S.endsWith(".rs")(rel)) continue;
    const hit = ownerModule(byDepth, rel);
    const source = i.contents.get(rel);
    if (hit === undefined || source === undefined) continue;
    const { owner, module } = hit;
    const was = prior.get(rel);
    const same =
      was !== undefined &&
      was.source === source &&
      was.owner === owner.path &&
      A.join(was.module, "::") === A.join(module, "::");
    const code = same ? was.code : scopeCode(i, rel, source);
    if (code === undefined) return f({ _tag: "CfgTest", path: rel });
    const functions = same
      ? was.functions
      : extractQualifiedRustFunctionNames({ code, modulePath: module });
    files.push({
      path: rel,
      source,
      code,
      owner: owner.path,
      module,
      functions,
    });
    for (const id of functions) {
      const prev = byId.get(id);
      if (prev !== undefined && prev.ownerPath !== owner.path)
        return f({
          _tag: "Collision",
          id,
          owners: [prev.ownerPath, owner.path],
        });
      if (prev === undefined) byId.set(id, functionOwner(owner, id));
    }
  }
  const functionOwners = A.sort(
    [...byId.values()],
    Order.mapInput(Order.String, (o: CrateFunctionOwner) => o.id)
  );
  return ok({
    crateRoot: main,
    memberPaths,
    owners: A.map(owners, (o) => ({
      path: o.path,
      main: o.main,
      packageName: o.packageName,
      crateIdent: o.crateIdent,
      prefix: o.prefix,
    })),
    workspaceToml: trimmed,
    workspaceTrimmed: trimmed !== i.workspaceToml,
    files,
    qualifiedFunctions: A.map(functionOwners, (o) => o.id),
    functionOwners,
  });
};

export interface CrateFunctionPath {
  readonly id: string;
  readonly owner: CrateFunctionOwner;
  readonly rustPath: string;
  readonly leanName: string;
}

export const crateFunctionPaths = (i: {
  readonly scope: CrateScope;
  readonly crateName: string;
  readonly ids: SArr;
}): Result.Result<ReadonlyArray<CrateFunctionPath>, string> => {
  const mainIdent = normC(i.crateName);
  const byId = new Map(
    A.map(i.scope.functionOwners, (o) => [o.id, o] as const)
  );
  const out: Array<CrateFunctionPath> = [];
  for (const id of A.sort(A.dedupe(i.ids), Order.String)) {
    const owner = byId.get(id);
    if (owner === undefined) return f(`Unowned target function: ${id}`);
    const local = S.split("::")(owner.localPath);
    const rust = owner.main
      ? [mainIdent, ...local]
      : [owner.ownerCrateIdent, ...local];
    const lean = owner.main
      ? [mainIdent, ...local]
      : [mainIdent, owner.ownerCrateIdent, ...local];
    out.push({
      id,
      owner,
      rustPath: A.join(rust, "::"),
      leanName: A.join(lean, "."),
    });
  }
  return ok(out);
};

export const charonIncludeArgs = (paths: ReadonlyArray<CrateFunctionPath>) =>
  A.flatMap(paths, (p) => ["--include", p.rustPath]);
