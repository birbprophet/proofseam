import * as A from "effect/Array";
import * as Match from "effect/Match";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/String";
import * as Toml from "smol-toml";

import {
  isStrArr,
  isTomlObj,
  normC,
  normR,
  type OptN,
  type OptS,
  resolveLocalPathDepClosure,
  type SArr,
  tOps,
} from "./rust-crate-toml.ts";
import { extractQualifiedRustFunctionNames } from "./rust-guard.ts";
import { stripRustCfgTestAst } from "./rust-syntax.ts";

const { cargoTomlString, findCh } = tOps;
const { fail: f, isFailure: bad, succeed: ok } = Result;
export const stripRustCfgTestItems = stripRustCfgTestAst;

type WsTrioKey = "members" | "default-members" | "exclude";
type TomlAssignment = {
  readonly key: WsTrioKey;
  readonly start: number;
  readonly end: number;
};

const fmtTomlStringArray = (xs: SArr) =>
  S.replace(
    /^a = \[ ?(.*?) ?\]$/u,
    "[$1]"
  )(S.trim(Toml.stringify({ a: [...xs] })));

const scanTomlArrayEnd = (src: string, start: number): OptN => {
  let [depth, inStr] = [0, "" as "" | '"' | "'"];
  for (let i = start; i < src.length;) {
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
      const nl = findCh(src, "\n", i);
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
      if ((depth -= 1) < 0) return undefined;
      if (depth === 0) {
        let j = i + 1;
        while (
          j < src.length &&
          (src[j] === " " || src[j] === "\t" || src[j] === "\r")
        )
          j += 1;
        if (j < src.length && src[j] === "#") {
          const nl = findCh(src, "\n", j);
          return nl < 0 ? src.length : nl + 1;
        }
        if (j >= src.length) return src.length;
        return src[j] === "\n" ? j + 1 : undefined;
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
  for (let pos = 0; pos < toml.length;) {
    const nl = findCh(toml, "\n", pos);
    const nextPos = nl < 0 ? toml.length : nl + 1;
    const line = S.slice(pos, nl < 0 ? toml.length : nl)(toml);
    if (anyH.test(line)) {
      if (inWs) break;
      inWs = wsH.test(line);
      pos = nextPos;
      continue;
    }
    const hit = inWs ? keyR.exec(line) : null;
    const key = hit?.[1];
    if (key === "members" || key === "default-members" || key === "exclude") {
      const end = found.has(key)
        ? undefined
        : scanTomlArrayEnd(toml, pos + (hit?.[0].length ?? 0));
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
  const [rawM, rawD, rawX] = [
    ws["members"],
    ws["default-members"],
    ws["exclude"],
  ];
  if (
    (rawM !== undefined && !isStrArr(rawM)) ||
    (rawD !== undefined && !isStrArr(rawD)) ||
    (rawX !== undefined && !isStrArr(rawX))
  )
    return undefined;
  const rows = findWorkspaceAssignments(i.toml);
  if (rows === undefined) return undefined;
  const keys: Array<WsTrioKey> = [];
  if (rawM !== undefined) keys.push("members");
  if (rawD !== undefined) keys.push("default-members");
  if (rawX !== undefined) keys.push("exclude");
  if (rows.size !== keys.length || A.some(keys, (k) => !rows.has(k)))
    return undefined;
  if (rawM === undefined) return i.toml;
  const selectedSet = new Set(selected);
  const omitted = new Set(
    A.filter(A.map(rawM, normR), (x) => !selectedSet.has(x))
  );
  const edits: Array<readonly [number, number, string]> = [];
  const put = (key: WsTrioKey, values: SArr, required: boolean) => {
    const row = rows.get(key);
    if (row === undefined) return;
    edits.push([
      row.start,
      row.end,
      values.length === 0 && !required
        ? ""
        : `${key} = ${fmtTomlStringArray(values)}${i.toml[row.end - 1] === "\n" ? "\n" : ""}`,
    ]);
  };
  put(
    "members",
    A.filter(selected, (x) => x !== "."),
    true
  );
  if (rawD !== undefined)
    put(
      "default-members",
      A.dedupe(A.filter(A.map(rawD, normR), (x) => selectedSet.has(x))),
      false
    );
  if (rawX !== undefined) {
    const excluded = A.map(rawX, normR);
    if (A.some(excluded, (x) => selectedSet.has(x))) return undefined;
    put("exclude", A.dedupe(A.filter(excluded, (x) => !omitted.has(x))), false);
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
const ownerModule = (owners: ReadonlyArray<ScopeOwner>, rel: string) => {
  const segs = segsOf(rel);
  for (const o of owners) {
    const at = o.segs.length;
    if (!(
      segs.length > at + 1 &&
      A.every(o.segs, (x, k) => segs[k] === x) &&
      segs[at] === "src"
    ))
      continue;
    const tail = segs.slice(at + 1);
    const last = tail[tail.length - 1] ?? "";
    if (tail.length === 1 && last === "lib.rs")
      return { owner: o, module: o.prefix };
    const mod =
      last === "mod.rs"
        ? [...o.prefix, ...tail.slice(0, -1)]
        : [...o.prefix, ...tail.slice(0, -1), S.replace(/\.rs$/u, "")(last)];
    return { owner: o, module: mod };
  }
  return undefined;
};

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
    const packageName =
      cargoTomlString(
        i.contents.get(A.join([...segs, "Cargo.toml"], "/")) ?? "",
        "package",
        "name"
      ) ??
      segs[segs.length - 1] ??
      "crate";
    const isMain = p === main;
    return {
      path: p,
      segs,
      main: isMain,
      packageName,
      crateIdent: normC(packageName),
      prefix: isMain ? [] : [normC(packageName)],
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
    Order.mapInput(Order.Number, (o: ScopeOwner) => -o.segs.length)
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
    const source = S.endsWith(".rs")(rel) ? i.contents.get(rel) : undefined;
    const hit = source === undefined ? undefined : ownerModule(byDepth, rel);
    if (hit === undefined || source === undefined) continue;
    const { owner, module } = hit;
    const was = prior.get(rel);
    const same =
      was !== undefined &&
      was.source === source &&
      was.owner === owner.path &&
      A.join(was.module, "::") === A.join(module, "::");
    let code: OptS;
    if (same) code = was.code;
    else if (i.excludeCfgTest)
      code = i.strippedContents?.get(rel) ?? stripRustCfgTestItems(source);
    else code = source;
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
      if (prev === undefined)
        byId.set(id, {
          id,
          ownerPath: owner.path,
          ownerPackage: owner.packageName,
          ownerCrateIdent: owner.crateIdent,
          main: owner.main,
          localPath: A.join(
            A.drop(S.split("::")(id), owner.prefix.length),
            "::"
          ),
        });
    }
  }
  const functionOwners = A.sort(
    [...byId.values()],
    Order.mapInput(Order.String, (o: CrateFunctionOwner) => o.id)
  );
  return ok({
    crateRoot: main,
    memberPaths,
    owners: A.map(owners, ({ segs: _segs, ...rest }) => rest),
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
    out.push({
      id,
      owner,
      rustPath: A.join(
        [owner.main ? mainIdent : owner.ownerCrateIdent, ...local],
        "::"
      ),
      leanName: A.join(
        owner.main
          ? [mainIdent, ...local]
          : [mainIdent, owner.ownerCrateIdent, ...local],
        "."
      ),
    });
  }
  return ok(out);
};

export const charonIncludeArgs = (paths: ReadonlyArray<CrateFunctionPath>) =>
  A.flatMap(paths, (p) => ["--include", p.rustPath]);
