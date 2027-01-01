import { validateRustCrateScope } from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  maskRustSource,
  prepareRustSyntax,
  type RustNode,
  withRustTree,
} from "../../../core/src/realize/rust-syntax.ts";
import { readBodies } from "./llbc.ts";
import {
  CRATE,
  KCHECK_REALIZE_CONTRACT,
  memoLast,
  MODULES,
  PURE_MODULES,
  PURE_SUBMODULES,
  type RealizeCheck,
  type RealizeContract,
  type RealizeEvidence,
  type RealizeReport,
  realizeUtilOps,
  repeated,
  sorted,
  SOURCE_ENTRIES,
} from "./realize-contract.ts";
import { realizeExtractOps } from "./realize-extract.ts";
import {
  COMPILER_ITEM,
  decodeJson,
  decodeLlbc,
  DEFINITION_KINDS,
  FILE_SECTIONS,
  isNameNode,
  isShared,
  LEAN_CHAR_RE,
  LEAN_RAW_RE,
  LEAN_SCOPE_RE,
  type LeanDeclaration,
  type LeanScope,
  type LlbcInventory,
  namespaceOf,
  partName,
  realizeSupportOps,
  type SourceFunction,
  splitName,
  typeText,
} from "./realize-support.ts";

export {
  KCHECK_REALIZE_CONTRACT,
  PURE_MODULES,
  type RealizeContract,
  type RealizeEvidence,
  type RealizeReport,
  SUPPORT_MODULES,
} from "./realize-contract.ts";
export { readPureSources } from "./realize-extract.ts";

await Effect.runPromise(prepareRustSyntax());

const without = (
  xs: ReadonlyArray<string>,
  ys: ReadonlyArray<string>
): ReadonlyArray<string> => realizeUtilOps.without(xs, ys);

const emptyCheck = (
  name: string,
  bad: ReadonlyArray<string>
): RealizeCheck => ({
  name,
  ok: bad.length === 0,
  detail: bad.length === 0 ? "clean" : Arr.join(bad, ", "),
});
const reportOf = (checks: ReadonlyArray<RealizeCheck>): RealizeReport => ({
  ok: checks.length > 0 && Arr.every(checks, (c) => c.ok),
  checks,
});

const scanItems = (module: string, source: string, file = module) =>
  withRustTree({
    src: source,
    fn: (tree) => {
      const functions: Array<SourceFunction> = [];
      const constructors = realizeSupportOps.collectConstructors(
        file,
        tree.rootNode
      );
      const itemModule = Str.replaceAll("/", "::")(file);
      const itemLean = Str.replaceAll("/", ".")(file);
      const addFunction = (node: RustNode, owner: RustNode | undefined) => {
        const name = node.childForFieldName("name")?.text ?? COMPILER_ITEM;
        const self = typeText(owner?.childForFieldName("type") ?? null);
        const trait = owner?.childForFieldName("trait") ?? null;
        const nested = owner !== undefined && owner.type !== "impl_item";
        const base = {
          ...realizeSupportOps.nodeSpan(file, node),
          text: node.text,
          arity: Arr.filter(
            node.childForFieldName("parameters")?.namedChildren ?? [],
            (child) =>
              child.type === "parameter" || child.type === "self_parameter"
          ).length,
          leanName: undefined,
          leanDoc: undefined,
        };
        if (nested)
          functions.push({
            ...base,
            key: `${itemModule}::<${owner.type} ${typeText(owner.childForFieldName("name"))}>::${name}`,
            llbcPath: COMPILER_ITEM,
          });
        else if (trait !== null)
          functions.push({
            ...base,
            key: `${module}::<${self} as ${typeText(trait)}>::${name}`,
            llbcPath: `${itemModule}::{trait}::${name}`,
          });
        else if (owner === undefined)
          functions.push({
            ...base,
            key: `${itemModule}::${name}`,
            llbcPath: `${itemModule}::${name}`,
            leanName: `${itemLean}.${name}`,
            leanDoc: `[${CRATE}::${itemModule}::${name}]:`,
          });
        else
          functions.push({
            ...base,
            key: `${module}::${self}::${name}`,
            llbcPath: `${itemModule}::{type}::${name}`,
            leanName: `${module}.${self}.${name}`,
            leanDoc: `[${CRATE}::${module}::{${CRATE}::${module}::${self}}::${name}]:`,
          });
      };
      const generated = realizeSupportOps.walkScanTree({
        module: file,
        rootNode: tree.rootNode,
        addFunction,
      });
      return { functions, constructors, generated };
    },
  });

const scanModule = (module: string, source: string, file = module) =>
  realizeSupportOps.scanModule({ module, file, source, scanItems });

const pureScans = (sources: ReadonlyMap<string, string>) =>
  Arr.flatMap(PURE_MODULES, (module) => {
    const root = scanModule(module, sources.get(module) ?? "", module);
    if (!root.present) return [root];
    return [
      root,
      ...Arr.map(PURE_SUBMODULES.get(module) ?? [], (sub) => {
        const file = `${module}/${sub}`;
        return scanModule(module, sources.get(file) ?? "", file);
      }),
    ];
  });

export const sourceFunctions = (
  sources: ReadonlyMap<string, string>
): ReadonlyArray<SourceFunction> =>
  Arr.flatMap(pureScans(sources), (scan) => scan.functions);

export const checkPureModules = (input: {
  readonly sources: ReadonlyMap<string, string>;
  readonly contract?: RealizeContract | undefined;
}): RealizeReport => {
  const contract = input.contract ?? KCHECK_REALIZE_CONTRACT;
  const lib = input.sources.get("lib") ?? "";
  const scanned = Arr.map(SOURCE_ENTRIES, (entry) => ({
    module: entry.file,
    parent: entry.parent,
    declName: entry.declName,
    scan: scanModule(
      entry.module,
      input.sources.get(entry.file) ?? "",
      entry.file
    ),
  }));
  const inventory = Arr.flatMap(pureScans(input.sources), (scan) =>
    Arr.map(scan.functions, (fn) => fn.key)
  );
  const functions = sorted(inventory);
  const claimed = [...contract.translated, ...contract.extractedOnly];
  const scopeError = validateRustCrateScope({ code: lib });
  const libCode = maskRustSource({ src: lib }) ?? "";
  const parentCode = new Map<string, string>([
    ["lib", libCode],
    ...Arr.map(scanned, ({ module, scan }) => [module, scan.code] as const),
  ]);
  return reportOf([
    {
      name: "crate-scope",
      ok: scopeError === undefined,
      detail: scopeError ?? "clean",
    },
    emptyCheck(
      "modules-present",
      sorted([
        ...Arr.map(
          Arr.filter(
            scanned,
            ({ declName, parent, scan }) =>
              !scan.present ||
              !new RegExp(`\\bmod\\s+${declName}\\s*;`, "u").test(
                parentCode.get(parent) ?? ""
              )
          ),
          ({ module }) => module
        ),
        ...Arr.flatMap(scanned, ({ module, scan }) =>
          Arr.map(
            without(scan.submods, PURE_SUBMODULES.get(module) ?? []),
            (sub) => `${module}/${sub}`
          )
        ),
      ])
    ),
    emptyCheck(
      "pure-tokens",
      Arr.flatMap(scanned, ({ module, scan }) =>
        Arr.map(scan.impure, (token) => `${module}: ${token}`)
      )
    ),
    emptyCheck(
      "dependency-closure",
      Arr.flatMap(scanned, ({ module, scan }) =>
        Arr.map(
          without(scan.refs, MODULES),
          (target) => `${module} -> ${target}`
        )
      )
    ),
    emptyCheck("colliding-functions", repeated(inventory)),
    emptyCheck("undisclosed-functions", without(functions, claimed)),
    emptyCheck("missing-functions", without(claimed, functions)),
    {
      name: "translated-per-module",
      ok: Arr.every(PURE_MODULES, (module) =>
        Arr.some(contract.translated, Str.startsWith(`${module}::`))
      ),
      detail: `${String(contract.translated.length)} translated, ${String(contract.extractedOnly.length)} extracted only`,
    },
    emptyCheck(
      "ambiguous-functions",
      Arr.filter(contract.translated, (name) =>
        Arr.contains(contract.extractedOnly, name)
      )
    ),
  ]);
};

const makeNameReader = () => {
  const seen = new Map<number, string>();
  const read = (name: unknown): string => {
    if (name === null) return "";
    if (isShared(name)) return seen.get(name.Deduplicated) ?? "?";
    if (!isNameNode(name)) return COMPILER_ITEM;
    const [id, { elem, parent }] = name.Value;
    const prefix = read(parent);
    const path =
      prefix === "" ? partName(elem) : `${prefix}::${partName(elem)}`;
    seen.set(id, path);
    return path;
  };
  return read;
};

export const readLlbcInventory = (input: {
  readonly llbc: string;
  readonly sources: ReadonlyMap<string, string>;
}): LlbcInventory | undefined => {
  const json = decodeJson(input.llbc);
  if (Result.isFailure(json)) return undefined;
  const decoded = decodeLlbc(json.success);
  if (Result.isFailure(decoded)) return undefined;
  const bodies = readBodies(json.success);
  if (bodies === undefined) return undefined;
  const { has_errors: hasErrors, translated } = decoded.success;
  if (hasErrors || translated.crate_name !== CRATE) return undefined;
  const ctx = realizeSupportOps.prepareLlbcContext({
    translated,
    readName: makeNameReader(),
    scans: pureScans(input.sources),
  });
  if (ctx === undefined) return undefined;
  const { constructors, decls, functions, generated, locate } = ctx;
  const constructed = new Set<string>();
  const extracted: Array<string> = [];
  const unexpected: Array<string> = [];
  for (const decl of decls) {
    const { label, path, pure, span } = locate(decl);
    const body = bodies.get(decl.def_id) ?? "malformed";
    if (!pure && body !== "malformed") continue;
    const arity = decl.signature.inputs.length;
    if (
      !decl.item_meta.is_local ||
      decl.item_meta.has_errors ||
      typeof body === "string" ||
      body.arity !== arity
    ) {
      unexpected.push(label);
      continue;
    }
    const constructor = decl.src === "AdtConstructor";
    const match = Arr.filter(
      constructor ? constructors : functions,
      (fn) =>
        `${CRATE}::${fn.llbcPath}` === path &&
        fn.file === span.file &&
        fn.at === span.at &&
        fn.arity === arity &&
        fn.text === decl.item_meta.source_text
    );
    if (constructor) {
      if (match.length !== 1 || constructed.has(path)) unexpected.push(label);
      else constructed.add(path);
      continue;
    }
    if (match[0] !== undefined) {
      extracted.push(match[0].key);
      continue;
    }
    const terminal = Str.split("::")(path).at(-1) ?? COMPILER_ITEM;
    if (
      !Arr.some(
        generated,
        (origin) =>
          realizeSupportOps.inside(origin, span) &&
          Arr.contains(origin.names, terminal)
      )
    )
      unexpected.push(label);
  }
  return {
    extracted: sorted(extracted),
    unexpected: sorted([
      ...unexpected,
      ...Arr.map(repeated(extracted), (key) => `duplicate ${key}`),
    ]),
  };
};

const maskLean = (lean: string) => {
  const docs: Array<{ readonly end: number; readonly text: string }> = [];
  let code = "";
  for (let i = 0; i < lean.length;) {
    let end = i + 1;
    const fresh = !/[\w.'!?»]/u.test(lean[i - 1] ?? "");
    const rest = fresh && /['r]/u.test(lean[i] ?? "") ? Str.slice(i)(lean) : "";
    const rawString = LEAN_RAW_RE.exec(rest)?.[1];
    const character = LEAN_CHAR_RE.exec(rest)?.[0];
    if (Str.startsWith("--")(Str.slice(i, i + 2)(lean))) {
      while (end < lean.length && lean[end] !== "\n") end += 1;
    } else if (Str.slice(i, i + 2)(lean) === "/-") {
      let depth = 1;
      end = i + 2;
      while (end < lean.length && depth > 0) {
        const pair = Str.slice(end, end + 2)(lean);
        if (pair === "/-" || pair === "-/") {
          depth += pair === "/-" ? 1 : -1;
          end += 2;
        } else end += 1;
      }
      if (lean[i + 2] === "-")
        docs.push({ end, text: Str.trim(Str.slice(i + 3, end - 2)(lean)) });
    } else if (lean[i] === "«") {
      while (end < lean.length && lean[end] !== "»") end += 1;
      end += 1;
      const inner = Str.replaceAll(/[^\n]/gu, "«")(Str.slice(i, end - 1)(lean));
      code += lean[end - 1] === "»" ? `${inner}»` : inner;
      i = end;
      continue;
    } else if (rawString !== undefined) {
      const searchStart = i + rawString.length + 2;
      const closeOffset = Str.indexOf(`"${Str.repeat(rawString.length)("#")}`)(
        Str.slice(searchStart)(lean)
      );
      end = Option.isNone(closeOffset)
        ? lean.length
        : searchStart + closeOffset.value + rawString.length + 1;
    } else if (lean[i] === '"') {
      while (end < lean.length && lean[end] !== '"')
        end += lean[end] === "\\" ? 2 : 1;
      end += 1;
    } else if (character !== undefined) {
      end = i + character.length;
    } else {
      code += lean[i] ?? "";
      i += 1;
      continue;
    }
    code += Str.replaceAll(/[^\n]/gu, " ")(Str.slice(i, end)(lean));
    i = end;
  }
  return { code, docs };
};

const isFilePreamble = (stack: ReadonlyArray<LeanScope>): boolean =>
  stack.length === FILE_SECTIONS.length &&
  Arr.every(
    stack,
    (scope, i) =>
      scope.kind === "section" &&
      scope.name === "" &&
      scope.opening === FILE_SECTIONS[i]
  );

const closeScopes = (
  stack: ReadonlyArray<LeanScope>,
  name: string
): ReadonlyArray<LeanScope> | undefined => {
  const closing = splitName(name);
  const kept = Arr.dropRight(stack, closing.length);
  const popped = Arr.drop(stack, kept.length);
  return popped.length === closing.length &&
    Arr.every(popped, (scope, i) => scope.name === closing[i])
    ? kept
    : undefined;
};

const readLeanScopes = (code: string) => {
  let stack: ReadonlyArray<LeanScope> = [];
  let preamble: ReadonlyArray<LeanScope> | undefined;
  const faults: Array<string> = [];
  const changes = Arr.map(
    Arr.fromIterable(Str.matchAll(LEAN_SCOPE_RE)(code)),
    (hit) => {
      const word = hit[1] ?? hit[3] ?? "";
      const name = hit[2] ?? hit[4] ?? "";
      const at = hit.index ?? 0;
      if (Str.includes("«")(name)) faults.push(`escaped scope ${word}`);
      if (word === "end") {
        const kept = closeScopes(stack, name);
        if (kept === undefined) faults.push(Str.trim(`unmatched end ${name}`));
        stack = kept ?? stack;
      } else if (word === "namespace" || word === "section") {
        if (word === "namespace") preamble ??= stack;
        stack = [
          ...stack,
          ...Arr.map(splitName(name), (part): LeanScope => ({
            kind: word,
            name: part,
            opening: realizeSupportOps.openingOf(code, at, word),
          })),
        ];
      } else
        stack = [
          ...stack,
          {
            kind: "mutual",
            name: "",
            opening: realizeSupportOps.openingOf(code, at, word),
          },
        ];
      return { at, scope: namespaceOf(stack) };
    }
  );
  const opened = preamble ?? [];
  if (!isFilePreamble(opened)) faults.push("unexpected file-level scopes");
  const kept = Arr.takeWhile(stack, (scope, i) => scope === opened[i]);
  if (kept.length < opened.length) faults.push("closed file-level section");
  for (const scope of Arr.drop(stack, kept.length))
    faults.push(Str.trim(`unclosed ${scope.kind} ${scope.name}`));
  return {
    faults,
    scopeAt: (position: number): string => {
      const last = Arr.findLast(changes, (change) => change.at < position);
      return last._tag === "Some" ? last.value.scope : "";
    },
  };
};

const reconcileLean = (input: {
  readonly lean: string;
  readonly sources: ReadonlyMap<string, string>;
  readonly contract: RealizeContract;
}) => {
  const { contract } = input;
  const masked = maskLean(input.lean);
  const { faults, scopeAt } = readLeanScopes(masked.code);
  const declarations = realizeSupportOps.readLeanDeclarations(masked, scopeAt);
  const functions = new Map(
    Arr.flatMap(pureScans(input.sources), (scan) =>
      Arr.map(scan.functions, (fn) => [fn.key, fn] as const)
    )
  );
  const scopes = Arr.map(
    Arr.fromIterable(
      Str.matchAll(/(?<![\w.])namespace\s+(\S+)/gu)(masked.code)
    ),
    (hit) => hit[1] ?? ""
  );
  const translated = new Set<LeanDeclaration>();
  const definitions = Arr.filter(contract.translated, (key) => {
    const fn = functions.get(key);
    const name = contract.leanNames[key] ?? fn?.leanName;
    if (fn?.leanDoc === undefined || name === undefined) return false;
    const hits = Arr.filter(
      declarations,
      (decl) =>
        decl.kind === "def" &&
        decl.scope === CRATE &&
        decl.name === name &&
        decl.doc === fn.leanDoc &&
        decl.source === `Source: '${fn.file}', lines ${fn.at}`
    );
    for (const hit of hits) translated.add(hit);
    return hits.length === 1;
  });
  const others = Arr.filter(declarations, (decl) => !translated.has(decl));
  const isAuxiliary = (decl: LeanDeclaration) =>
    Arr.contains(DEFINITION_KINDS, decl.kind);
  const axiomDecls = Arr.filter(others, (decl) => decl.kind === "axiom");
  const total = axiomDecls.length;
  const documented = Arr.filter(axiomDecls, (decl) => decl.doc !== "");
  const auxiliary = Arr.map(
    Arr.filter(others, isAuxiliary),
    (decl) => decl.name
  );
  return {
    definitions,
    misplaced: sorted([
      ...faults,
      ...Arr.flatMap(declarations, (decl) =>
        decl.scope === CRATE
          ? []
          : [`${decl.name} in ${decl.scope === "" ? "root" : decl.scope}`]
      ),
    ]),
    scoped: scopes.length === 1 && scopes[0] === CRATE,
    axioms: sorted([
      ...Arr.map(axiomDecls, (decl) => decl.name),
      ...(documented.length === total ? [] : ["unattributed axiom"]),
    ]),
    auxiliary,
    forbidden: sorted(
      Arr.map(
        Arr.filter(
          others,
          (decl) => decl.kind !== "axiom" && !isAuxiliary(decl)
        ),
        (decl) => Str.trim(`${decl.kind} ${decl.name}`)
      )
    ),
    repeatedNames: repeated(Arr.map(declarations, (decl) => decl.name)),
  };
};

const lastInventory = memoLast(
  (llbc: string, sources: ReadonlyMap<string, string>) =>
    readLlbcInventory({ llbc, sources })
);
const lastReconciled = memoLast(
  (
    lean: string,
    sources: ReadonlyMap<string, string>,
    contract: RealizeContract
  ) => reconcileLean({ lean, sources, contract })
);

export const evaluateRealizeEvidence = (input: {
  readonly evidence: RealizeEvidence;
  readonly contract?: RealizeContract | undefined;
}): RealizeReport => {
  const { evidence } = input;
  const contract = input.contract ?? KCHECK_REALIZE_CONTRACT;
  const inventory = lastInventory(evidence.llbc, evidence.sources);
  const lean = lastReconciled(evidence.lean, evidence.sources, contract);
  const claimed = [...contract.translated, ...contract.extractedOnly];
  const exit = (name: string, code: number): RealizeCheck => ({
    name,
    ok: code === 0,
    detail: `exit ${String(code)}`,
  });
  return reportOf([
    exit("charon-extraction", evidence.charonCode),
    exit("aeneas-translation", evidence.aeneasCode),
    exit("lean-kernel", evidence.leanCode),
    {
      name: "llbc-complete",
      ok: inventory !== undefined && inventory.extracted.length > 0,
      detail:
        inventory === undefined
          ? "malformed or erroneous LLBC"
          : `${String(inventory.extracted.length)} source functions`,
    },
    emptyCheck(
      "unextracted-functions",
      without(claimed, inventory?.extracted ?? [])
    ),
    emptyCheck(
      "unexpected-extractions",
      sorted([
        ...(inventory?.unexpected ?? []),
        ...without(inventory?.extracted ?? [], claimed),
      ])
    ),
    emptyCheck(
      "untranslated-functions",
      without(contract.translated, lean.definitions)
    ),
    {
      name: "lean-namespace",
      ok: lean.scoped,
      detail: lean.scoped ? CRATE : "unexpected namespace",
    },
    emptyCheck("lean-scopes", lean.misplaced),
    emptyCheck(
      "unexpected-translations",
      sorted([
        ...without(lean.auxiliary, contract.auxiliary),
        ...lean.forbidden,
        ...Arr.map(lean.repeatedNames, (name) => `duplicate ${name}`),
      ])
    ),
    emptyCheck(
      "stale-translations",
      without(contract.auxiliary, lean.auxiliary)
    ),
    emptyCheck(
      "undisclosed-axioms",
      without(lean.axioms, contract.externalAxioms)
    ),
    emptyCheck("stale-axioms", without(contract.externalAxioms, lean.axioms)),
    {
      name: "contract-nonempty",
      ok: contract.translated.length > 0,
      detail: `${String(contract.translated.length)} functions`,
    },
  ]);
};

export const extractPureModules = (input: {
  readonly rootDir: string;
  readonly contract?: RealizeContract | undefined;
}): Effect.Effect<RealizeReport> =>
  realizeExtractOps.extractPureModules({
    ...input,
    reportOf,
    evaluateRealizeEvidence,
  });
