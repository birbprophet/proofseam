import * as Arr from "effect/Array";
import { between } from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

declare const Bun:
  | { readonly TOML: { readonly parse: (text: string) => unknown } }
  | undefined;

const blankRange = (out: Array<string>, start: number, end: number): void => {
  for (let i = start; i < end; i += 1) {
    if (out[i] !== "\n") out[i] = " ";
  }
};

const isIdentPart = (char: string | undefined): boolean =>
  char !== undefined && /[\p{Letter}\p{Number}_']/u.test(char);

const stripLeanStrings = (source: string): string => {
  const out = Str.split("")(source);
  const end = source.length;
  const scanRawString = (start: number): number => {
    if (start > 0 && isIdentPart(source[start - 1])) return -1;
    let i = start + 1;
    while (source[i] === "#") i += 1;
    if (source[i] !== '"') return -1;
    const hashes = i - start - 1;
    let cursor = i + 1;
    while (cursor < end) {
      if (source[cursor] === '"') {
        let matched = hashes === 0;
        for (let hash = 0; hash < hashes; hash += 1) {
          matched = source[cursor + 1 + hash] === "#";
          if (!matched) break;
        }
        if (matched) {
          const close = cursor + hashes + 1;
          blankRange(out, start, close);
          return close;
        }
      }
      cursor += 1;
    }
    blankRange(out, start, end);
    return end;
  };
  const scanString = (start: number): number => {
    let i = start + 1;
    let chunkStart = start;
    while (i < end) {
      if (source[i] === "\\") {
        i += 2;
        continue;
      }
      if (source[i] === '"') {
        blankRange(out, chunkStart, i + 1);
        return i + 1;
      }
      if (source[i] === "{" && source[start - 1] === "!") {
        blankRange(out, chunkStart, i + 1);
        const close = scanCode(i + 1, 1);
        blankRange(out, close - 1, close);
        i = close;
        chunkStart = close;
        continue;
      }
      i += 1;
    }
    blankRange(out, chunkStart, end);
    return end;
  };
  const scanCharLiteral = (start: number): number => {
    let i = start + 1;
    if (source[i] === "\\") {
      i += 2;
      while (i < end && /[0-9a-fA-F]/u.test(source[i] ?? "")) i += 1;
    } else if (source[i] !== undefined && source[i] !== "\n") {
      const code = Option.getOrElse(Str.charCodeAt(i)(source), () => 0);
      i += between(code, { minimum: 0xd800, maximum: 0xdbff }) ? 2 : 1;
    }
    if (source[i] !== "'") return start + 1;
    blankRange(out, start, i + 1);
    return i + 1;
  };
  function scanCode(start: number, depth: number): number {
    let level = depth;
    let i = start;
    while (i < end) {
      const char = source[i];
      if (char === "r") {
        const rawEnd = scanRawString(i);
        if (rawEnd >= 0) {
          i = rawEnd;
          continue;
        }
        i += 1;
      } else if (char === '"') {
        i = scanString(i);
        continue;
      } else if (char === "'") {
        i = scanCharLiteral(i);
        continue;
      } else if (char === "{") {
        level += 1;
      } else if (char === "}") {
        level -= 1;
        if (depth > 0 && level === 0) return i + 1;
      }
      i += 1;
    }
    return i;
  }
  scanCode(0, 0);
  return Arr.join(out, "");
};

const forbidden: ReadonlyArray<readonly [RegExp, string]> = [
  [
    /\b(?:sorry|sorryAx|admit|axiom|opaque|unsafe|partial|native_decide|ofReduceBool|trustCompiler)\b/u,
    "soundness escape",
  ],
  [
    /(?:@|\battribute\s*)\[[^\]]*\b(?:extern|implemented_by|init|builtin_init)\b/u,
    "unsafe attribute",
  ],
  [/\bset_option\s+warningAsError\s+false\b/u, "warningAsError disabled"],
  [/\bset_option\s+(?:weak\.)?linter\.[\w.]+\s+false\b/u, "linter disabled"],
  [
    /\bset_option\s+(?:autoImplicit|relaxedAutoImplicit|debug\.skipKernelTC)\s+true\b/u,
    "unsafe option enabled",
  ],
  [/(?<![\w.'])#(?!v\[)[a-zA-Z_]/u, "library hash command"],
  [
    /\b(?:run_cmd|run_elab|run_meta|elab|elab_rules|macro|macro_rules|syntax|addDecl|initialize|builtin_initialize)\b/u,
    "metaprogramming",
  ],
];
const leanImport = [
  /\bimport\s+(?:all\s+)?Lean(?:\s|\.|$)/u,
  "Lean metaprogramming import",
] as const;
export const rootFile = /^lean\/[^/]+\.lean$/u;
const leanIdent = /^[\p{L}_«][\p{L}\p{N}_'.!?«»]*$/u;

export const leanHeader = (source: string) => {
  const tokens = Arr.map(
    Arr.fromIterable(Str.matchAll(stripLeanStrings(source), /\S+/gu)),
    (m) => {
      const start = m.index ?? 0;
      return { text: m[0], start, end: start + m[0].length };
    }
  );
  const imports: Array<{
    readonly name: string;
    readonly start: number;
    readonly meta: boolean;
  }> = [];
  let i = 0;
  let end = 0;
  let prelude = false;
  while (tokens[i]?.text === "prelude" || tokens[i]?.text === "module") {
    prelude ||= tokens[i]?.text === "prelude";
    end = tokens[i]?.end ?? end;
    i += 1;
  }
  for (;;) {
    const first = tokens[i];
    let j = i;
    while (tokens[j]?.text === "public" || tokens[j]?.text === "meta") j += 1;
    if (first === undefined || tokens[j]?.text !== "import") break;
    j += tokens[j + 1]?.text === "all" ? 2 : 1;
    const name = tokens[j];
    if (name === undefined || !leanIdent.test(name.text)) break;
    imports.push({
      name: Str.replaceAll(/[«»]/gu, "")(name.text),
      start: first.start,
      meta: Arr.some(tokens.slice(i, j), ({ text }) => text === "meta"),
    });
    end = name.end;
    i = j + 1;
  }
  return { imports, end, prelude };
};

export const leanAntiSlopFindings = ({
  file,
  source,
  isRoot,
  forbidPlausible,
}: {
  readonly file: string;
  readonly source: string;
  readonly isRoot: boolean;
  readonly forbidPlausible: boolean;
}): Array<string> => {
  const stripped = stripLeanStrings(Str.replaceAll(/[«»]/gu, "")(source));
  const rules = [...forbidden, leanImport];
  const ruleHits = Arr.flatMap(rules, ([pattern, label]) => {
    const match = pattern.exec(stripped);
    if (match === null) return [];
    const line = Str.split("\n")(Str.slice(0, match.index)(stripped)).length;
    return [`${file}:${String(line)}: forbidden ${label}`];
  });
  const headerStripped = stripLeanStrings(source);
  const { imports, end, prelude } = leanHeader(source);
  const lineAt = (index: number) =>
    Str.split("\n")(Str.slice(0, index)(headerStripped)).length;
  const headerHits = Arr.flatMap(imports, ({ name, start, meta }, index) => {
    if (
      Arr.findFirstIndex(
        imports,
        (other) => other.name === name && other.meta === meta
      ).pipe(Option.getOrElse(() => index)) < index
    )
      return [
        `${file}:${String(lineAt(start))}: forbidden duplicate import ${name}`,
      ];
    if (name === "Init" && !prelude)
      return [
        `${file}:${String(lineAt(start))}: forbidden explicit Init import`,
      ];
    if (
      forbidPlausible &&
      (name === "Plausible" || Str.startsWith("Plausible.")(name))
    )
      return [
        `${file}:${String(lineAt(start))}: forbidden Plausible import in verified library`,
      ];
    return [];
  });
  const rest = isRoot ? /\S/u.exec(Str.slice(end)(headerStripped)) : null;
  const rootHits =
    rest === null
      ? []
      : [
          `${file}:${String(lineAt(end + rest.index))}: forbidden declaration in library root`,
        ];
  return [...ruleHits, ...headerHits, ...rootHits];
};

const safeExeSrcDir = /^[a-z0-9]+(?:-[a-z0-9]+)*$/u;

const Lakefile = Schema.Struct({
  lean_lib: Schema.optionalKey(
    Schema.Array(
      Schema.Struct({
        name: Schema.optionalKey(Schema.NonEmptyString),
        roots: Schema.optionalKey(Schema.Array(Schema.NonEmptyString)),
      })
    )
  ),
  lean_exe: Schema.optionalKey(
    Schema.Array(
      Schema.Struct({
        name: Schema.optionalKey(Schema.NonEmptyString),
        srcDir: Schema.optionalKey(Schema.NonEmptyString),
        root: Schema.optionalKey(Schema.NonEmptyString),
      })
    )
  ),
  leanOptions: Schema.optionalKey(Schema.Record(Schema.String, Schema.Json)),
});

export const parseLakefile = (text: string) => {
  const invalid = (error: string) => ({
    roots: [] as ReadonlyArray<string>,
    exeNames: [] as ReadonlyArray<string>,
    exeSrcDirs: [] as ReadonlyArray<string>,
    options: {} as Readonly<Record<string, Schema.Json>>,
    errors: [error] as ReadonlyArray<string>,
  });
  if (typeof Bun === "undefined")
    return invalid("Bun.TOML unavailable; run with bun");
  let parsed: unknown;
  try {
    parsed = Bun.TOML.parse(text);
  } catch (error) {
    return invalid(`invalid TOML: ${String(error)}`);
  }
  const decoded = Schema.decodeUnknownOption(Lakefile)(parsed);
  if (Option.isNone(decoded))
    return invalid("invalid [[lean_lib]], [[lean_exe]], or leanOptions");
  const libs = decoded.value.lean_lib ?? [];
  const exes = decoded.value.lean_exe ?? [];
  const rootGroups = Arr.map(
    libs,
    ({ name, roots: explicit }) =>
      explicit ?? (name === undefined ? [] : [name])
  );
  const roots = Arr.flatten(rootGroups);
  const exeErrors: Array<string> = [];
  const exeNames: Array<string> = [];
  const exeSrcDirs: Array<string> = [];
  for (const exe of exes) {
    if (exe.name === undefined) {
      exeErrors.push("[[lean_exe]] without name");
      continue;
    }
    if (exe.srcDir === undefined || !safeExeSrcDir.test(exe.srcDir)) {
      exeErrors.push(
        `[[lean_exe]] ${exe.name} requires isolated kebab-case srcDir`
      );
      continue;
    }
    if (
      Arr.some(
        roots,
        (r) => r === exe.srcDir || Str.startsWith(`${exe.srcDir}.`)(r)
      )
    ) {
      exeErrors.push(
        `[[lean_exe]] ${exe.name} srcDir overlaps [[lean_lib]] root ${exe.srcDir}`
      );
      continue;
    }
    exeNames.push(exe.name);
    exeSrcDirs.push(exe.srcDir);
  }
  return {
    roots,
    exeNames,
    exeSrcDirs,
    options: decoded.value.leanOptions ?? {},
    errors: [
      ...(Arr.some(rootGroups, (names) => names.length === 0)
        ? ["[[lean_lib]] without name or roots"]
        : []),
      ...exeErrors,
    ],
  };
};

const orphanModules = (
  roots: ReadonlyArray<string>,
  graph: ReadonlyMap<string, ReadonlyArray<string>>
): Array<string> => {
  const reached = new Set<string>();
  const queue = Arr.filter(roots, (name) => graph.has(name));
  for (let name = queue.pop(); name !== undefined; name = queue.pop()) {
    if (reached.has(name)) continue;
    reached.add(name);
    queue.push(...Arr.filter(graph.get(name) ?? [], (dep) => graph.has(dep)));
  }
  return Arr.sort(
    Arr.filter(Arr.fromIterable(graph.keys()), (name) => !reached.has(name)),
    Order.String
  );
};

export const leanCheckStaticOps = {
  orphanModules,
};
