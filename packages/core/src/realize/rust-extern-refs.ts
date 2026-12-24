import * as A from "effect/Array";
import * as S from "effect/String";

type Token = {
  readonly text: string;
  readonly start: number;
};

const TOKEN = /'\w+|r#\w+|\w+|::|[-=]>|[^\s\w]/gu;
const IDENT = /^(?:r#)?[A-Za-z_]\w*$/u;
const KEYWORD =
  /^(?:as|async|await|break|const|continue|dyn|else|enum|extern|false|fn|for|if|impl|in|let|loop|match|mod|move|mut|pub|ref|return|static|struct|trait|true|type|unsafe|use|where|while|yield)$/u;
const SYSROOT = /^(?:std|alloc|test|proc_macro)$/u;
const OPEN = /^[([{]$/u;
const CLOSE = /^[)\]}]$/u;

const tokensOf = (masked: string): ReadonlyArray<Token> =>
  A.map([...S.matchAll(TOKEN)(masked)], (m) => ({
    text: m[0],
    start: m.index ?? 0,
  }));
const isName = (t: string | undefined): boolean =>
  t !== undefined && IDENT.test(t) && !KEYWORD.test(t);
const bare = S.replace(/^r#/u, "");

const opaqueUntil = (ts: ReadonlyArray<Token>, at: number): number => {
  const text = (k: number) => ts[k]?.text;
  let open = -1;
  if (text(at) === "#") open = text(at + 1) === "!" ? at + 2 : at + 1;
  else if (text(at) === "!" && isName(text(at - 1)))
    open = isName(text(at + 1)) ? at + 2 : at + 1;
  if (!OPEN.test(text(open) ?? "")) return at;
  let depth = 0;
  for (let k = open; k < ts.length; k += 1) {
    if (OPEN.test(text(k) ?? "")) depth += 1;
    if (CLOSE.test(text(k) ?? "") && (depth -= 1) === 0) return k;
  }
  return ts.length;
};

export const refusedExternReference = (i: {
  readonly masked: string;
  readonly allowed: ReadonlySet<string>;
  readonly devOnly: ReadonlySet<string>;
}): string | undefined => {
  const ts = tokensOf(i.masked);
  const text = (k: number) => ts[k]?.text;
  const modules = new Set(
    A.filter(
      A.map(
        A.filter(
          ts,
          (_, k) => text(k - 1) === "mod" && /^[;{]$/u.test(text(k + 1) ?? "")
        ),
        (t) => bare(t.text)
      ),
      (name) => !SYSROOT.test(name)
    )
  );
  const from = (k: number) =>
    S.trim(
      /^[^{},;()[\]]*/u.exec(S.slice(ts[k]?.start ?? 0)(i.masked))?.[0] ?? ""
    );
  const refusedImport = (k: number, global: boolean) => {
    const name = bare(text(k) ?? "");
    return (
      !IDENT.test(name) ||
      i.devOnly.has(name) ||
      !(i.allowed.has(name) || (!global && modules.has(name)))
    );
  };
  const useTree = (
    at: number
  ): { readonly end: number; readonly bad?: number } => {
    const levels: Array<readonly [boolean, boolean]> = [];
    let [root, global] = [true, false];
    for (let k = at; k < ts.length; k += 1) {
      const t = text(k) ?? "";
      if (t === ";") return { end: k };
      if (t === "{") levels.push([root, global]);
      else if (t === ",")
        [root, global] = levels[levels.length - 1] ?? [true, false];
      else if (CLOSE.test(t)) {
        if (levels.pop() === undefined) return { end: k };
        root = false;
      } else if (t === "::") global ||= root;
      else if (root) {
        if (refusedImport(k, global)) return { end: k, bad: k };
        root = false;
      }
    }
    return { end: ts.length };
  };
  let opaque = -1;
  for (let k = 0; k < ts.length; k += 1) {
    opaque = Math.max(opaque, opaqueUntil(ts, k));
    const t = text(k) ?? "";
    if (t === "use" && text(k + 1) !== "<") {
      const tree = useTree(k + 1);
      if (tree.bad !== undefined) return from(tree.bad);
      if (k >= opaque) k = tree.end;
      continue;
    }
    if (!isName(t)) continue;
    const name = bare(t);
    if (k < opaque && i.devOnly.has(name)) return from(k);
    if (text(k + 1) !== "::" || text(k + 2) === "<") continue;
    const after = text(k - 1) === "::" ? text(k - 2) : undefined;
    if (isName(after)) continue;
    if (i.devOnly.has(name)) return from(k);
    if (text(k - 1) === "::" && after !== ">" && !i.allowed.has(name))
      return from(k);
  }
  return undefined;
};
