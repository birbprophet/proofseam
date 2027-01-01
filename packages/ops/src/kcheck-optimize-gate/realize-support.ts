import { stripRustCfgTestItems } from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  maskRustSource,
  type RustNode,
} from "../../../core/src/realize/rust-syntax.ts";
import {
  CRATE,
  PURE_FILES,
  PURE_MODULES,
  repeated,
  sorted,
} from "./realize-contract.ts";

const IMPURE_RE =
  /(?<!')\b(?:unsafe|extern|static|super|dyn|async|macro_rules|asm|global_asm|include|transmute|UnsafeCell|RefCell|OnceCell|Cell|Rc|Arc|Mutex|Atomic\w*)\b|\*\s*(?:const|mut)\b|\bcfg(?:_attr)?\b|\b(?:core|alloc)\s*::\s*(?:arch|cell|ffi|intrinsics|ptr|rc|sync|task)\b|\bstd\s*::/gu;
const CRATE_REF_RE = /\bcrate\s*::\s*(\{|\w+)/gu;
const MOD_DECL_RE = /\bmod\s+(\w+)\s*;/gu;

const crateRefs = (code: string): ReadonlyArray<string> =>
  Arr.map(
    Arr.fromIterable(Str.matchAll(CRATE_REF_RE)(code)),
    (hit) => hit[1] ?? ""
  );

const modDecls = (code: string): ReadonlyArray<string> =>
  Arr.map(
    Arr.fromIterable(Str.matchAll(MOD_DECL_RE)(code)),
    (hit) => hit[1] ?? ""
  );

interface SourceSpan {
  readonly file: string;
  readonly at: string;
  readonly from: readonly [number, number];
  readonly to: readonly [number, number];
}

interface SourceCallable extends SourceSpan {
  readonly key: string;
  readonly text: string;
  readonly arity: number;
  readonly llbcPath: string;
}

export interface SourceFunction extends SourceCallable {
  readonly leanName: string | undefined;
  readonly leanDoc: string | undefined;
}

interface GeneratedOrigin extends SourceSpan {
  readonly names: ReadonlyArray<string>;
}

interface ModuleScan {
  readonly functions: ReadonlyArray<SourceFunction>;
  readonly constructors: ReadonlyArray<SourceCallable>;
  readonly generated: ReadonlyArray<GeneratedOrigin>;
  readonly impure: ReadonlyArray<string>;
  readonly refs: ReadonlyArray<string>;
  readonly submods: ReadonlyArray<string>;
  readonly code: string;
  readonly present: boolean;
}

const CLOSURE_CALLS = ["call", "call_mut", "call_once"] as const;
const DERIVED = [
  "assert_fields_are_eq",
  "clone",
  "cmp",
  "default",
  "eq",
  "fmt",
  "hash",
  "partial_cmp",
] as const;
export const COMPILER_ITEM = "?";

const spanText = (
  from: readonly [number, number],
  to: readonly [number, number]
): string =>
  Arr.join(
    Arr.map([from, to], ([line, col]) => `${String(line)}:${String(col)}`),
    "-"
  );

const nodeSpan = (module: string, node: RustNode): SourceSpan => {
  const from = [node.startPosition.row + 1, node.startPosition.column] as const;
  const to = [node.endPosition.row + 1, node.endPosition.column] as const;
  return {
    file: `proofseam-kcheck-core/src/${module}.rs`,
    at: spanText(from, to),
    from,
    to,
  };
};

export const typeText = (node: RustNode | null): string =>
  Str.replaceAll(/\s+/gu, " ")(node?.text ?? COMPILER_ITEM);

const Index = Schema.Int.check(Schema.isGreaterThanOrEqualTo(0));
const Point = Schema.Struct({ line: Index, col: Index });
const SourceRange = Schema.Struct({ file_id: Index, beg: Point, end: Point });
const Llbc = Schema.Struct({
  has_errors: Schema.Boolean,
  translated: Schema.Struct({
    crate_name: Schema.String,
    files: Schema.Array(
      Schema.Struct({ id: Schema.Finite, name: Schema.Unknown })
    ),
    item_names: Schema.Array(
      Schema.Struct({ key: Schema.Unknown, value: Schema.Unknown })
    ),
    fun_decls: Schema.Array(
      Schema.NullOr(
        Schema.Struct({
          def_id: Schema.Finite,
          src: Schema.Unknown,
          item_meta: Schema.Struct({
            is_local: Schema.Boolean,
            has_errors: Schema.Boolean,
            source_text: Schema.NullOr(Schema.String),
            span: Schema.Struct({
              Untagged: Schema.Struct({
                data: SourceRange,
              }),
            }),
          }),
          signature: Schema.Struct({ inputs: Schema.Array(Schema.Unknown) }),
          body: Schema.Unknown,
        })
      )
    ),
  }),
});
export const decodeLlbc = Schema.decodeUnknownResult(Llbc);
export const decodeJson = Schema.decodeUnknownResult(
  Schema.fromJsonString(Schema.Unknown)
);
const isFunKey = Schema.is(Schema.Struct({ Fun: Schema.Finite }));
const isLocalFile = Schema.is(Schema.Struct({ Local: Schema.String }));
const isIdent = Schema.is(
  Schema.Struct({ Ident: Schema.Tuple([Schema.String, Schema.Finite]) })
);
const isTypeImpl = Schema.is(
  Schema.Struct({ Impl: Schema.Struct({ Ty: Schema.Unknown }) })
);
const isTraitImpl = Schema.is(
  Schema.Struct({ Impl: Schema.Struct({ Trait: Schema.Unknown }) })
);
export const isShared = Schema.is(
  Schema.Struct({ Deduplicated: Schema.Finite })
);
export const isNameNode = Schema.is(
  Schema.Struct({
    Value: Schema.Tuple([
      Schema.Finite,
      Schema.Struct({ parent: Schema.Unknown, elem: Schema.Unknown }),
    ]),
  })
);

export const partName = (part: unknown): string => {
  if (isIdent(part)) {
    const [name] = part.Ident;
    return name === "" || Str.includes("::")(name) ? "!" : name;
  }
  if (isTypeImpl(part)) return "{type}";
  return isTraitImpl(part) ? "{trait}" : COMPILER_ITEM;
};

type Decoded = Extract<
  ReturnType<typeof decodeLlbc>,
  { readonly _tag: "Success" }
>["success"];
type FunDecl = NonNullable<Decoded["translated"]["fun_decls"][number]>;

const before = (
  a: readonly [number, number],
  b: readonly [number, number]
): boolean => a[0] < b[0] || (a[0] === b[0] && a[1] <= b[1]);

export interface LlbcInventory {
  readonly extracted: ReadonlyArray<string>;
  readonly unexpected: ReadonlyArray<string>;
}

export interface LeanDeclaration {
  readonly kind: string;
  readonly name: string;
  readonly doc: string;
  readonly source: string;
  readonly scope: string;
}

export interface LeanScope {
  readonly kind: "namespace" | "section" | "mutual";
  readonly name: string;
  readonly opening: string;
}

const LEAN_DECL_RE =
  /(?<![\w.'«])(def|axiom|theorem|lemma|opaque|abbrev|instance|example|inductive|structure|class|impl_def|macro|macro_rules|syntax|elab|elab_rules|notation|infixl?|infixr|prefix|postfix|initialize|builtin_initialize|constant|unsafe|partial|extern|sorry|admit|native_decide|alias|export|attribute|run_cmd|run_elab|run_meta)(?![\w.'])(?:[ \t\n]+([^\s({[:]+))?/gu;
export const DEFINITION_KINDS = [
  "def",
  "structure",
  "inductive",
  "impl_def",
] as const;
const LEAN_HEAD_RE = /^\s*(?:@\[[^\]]*\]\s*|(?:noncomputable|public)\s+)*$/u;
export const LEAN_RAW_RE = /^r(#*)"/u;
export const LEAN_CHAR_RE =
  /^'(?:\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|.)|[^\\'])'/u;
export const LEAN_SCOPE_RE =
  /(?<![\w.'«])(?:(namespace)(?![\w.'])\s*([^\s]*)|(section|mutual|end)(?![\w.'])[ \t]*([^\s]*))/gu;
export const FILE_SECTIONS = [
  "@[expose] public section",
  "noncomputable section",
] as const;

export const splitName = (name: string): ReadonlyArray<string> =>
  name === "" ? [""] : Str.split(".")(name);

export const namespaceOf = (stack: ReadonlyArray<LeanScope>): string =>
  Arr.join(
    Arr.flatMap(stack, (scope) =>
      scope.kind === "namespace" ? [scope.name] : []
    ),
    "."
  );

const scans = new Map<string, ModuleScan>();

export const realizeSupportOps = {
  nodeSpan,
  scanModule: (input: {
    readonly module: string;
    readonly file?: string | undefined;
    readonly source: string;
    readonly scanItems: (
      module: string,
      source: string,
      file?: string
    ) => {
      readonly functions: ReadonlyArray<SourceFunction>;
      readonly constructors: ReadonlyArray<SourceCallable>;
      readonly generated: ReadonlyArray<GeneratedOrigin>;
    };
  }): ModuleScan => {
    const file = input.file ?? input.module;
    const key = `${input.module}\0${file}\0${input.source}`;
    const known = scans.get(key);
    if (known !== undefined) return known;
    const stripped = stripRustCfgTestItems(input.source) ?? "";
    const code = maskRustSource({ src: stripped }) ?? "";
    const scan: ModuleScan = {
      ...input.scanItems(input.module, stripped, file),
      impure: sorted(
        Arr.map(
          Arr.fromIterable(Str.matchAll(IMPURE_RE)(code)),
          (hit) => hit[0]
        )
      ),
      refs: crateRefs(code),
      submods: modDecls(code),
      code,
      present: Str.trim(code) !== "",
    };
    scans.set(key, scan);
    return scan;
  },
  prepareLlbcContext: (input: {
    readonly translated: Decoded["translated"];
    readonly readName: (name: unknown) => string;
    readonly scans: ReadonlyArray<ModuleScan>;
  }) => {
    const { readName, scans: pureModuleScans, translated } = input;
    const files = new Map(
      Arr.flatMap(translated.files, ({ id, name }) =>
        isLocalFile(name) ? [[id, name.Local] as const] : []
      )
    );
    const names = new Map<number, string>();
    for (const { key, value } of translated.item_names) {
      const name = readName(value);
      if (!isFunKey(key)) continue;
      if (names.has(key.Fun)) return undefined;
      names.set(key.Fun, name);
    }
    const decls = Arr.filter(translated.fun_decls, (decl) => decl !== null);
    if (repeated(Arr.map(decls, (decl) => String(decl.def_id))).length > 0)
      return undefined;
    const functions = Arr.flatMap(pureModuleScans, (scan) => scan.functions);
    const constructors = Arr.flatMap(
      pureModuleScans,
      (scan) => scan.constructors
    );
    const generated = Arr.flatMap(pureModuleScans, (scan) => scan.generated);
    const pureFiles = new Set(
      Arr.map(PURE_FILES, (file) => `proofseam-kcheck-core/src/${file}.rs`)
    );
    const locate = (decl: FunDecl) => {
      const span = realizeSupportOps.declSpan(decl, files);
      const path = names.get(decl.def_id) ?? COMPILER_ITEM;
      const pure =
        pureFiles.has(span.file) ||
        Arr.some(PURE_MODULES, (module) =>
          Str.startsWith(`${CRATE}::${module}::`)(path)
        );
      return { span, path, pure, label: `${path} at ${span.file}:${span.at}` };
    };
    return { decls, functions, constructors, generated, locate };
  },
  collectConstructors: (
    module: string,
    rootNode: RustNode
  ): Array<SourceCallable> => {
    const constructors: Array<SourceCallable> = [];
    const itemModule = Str.replaceAll("/", "::")(module);
    for (const item of rootNode.namedChildren) {
      if (item.type !== "enum_item" || item.hasError) continue;
      const name = item.childForFieldName("name")?.text;
      const body = item.childForFieldName("body");
      if (name === undefined || body === null) continue;
      for (const variant of body.namedChildren) {
        if (variant.type !== "enum_variant") continue;
        const tag = variant.childForFieldName("name")?.text;
        const fields = variant.childForFieldName("body");
        if (
          tag === undefined ||
          fields?.type !== "ordered_field_declaration_list"
        )
          continue;
        const arity = fields.childrenForFieldName("type").length;
        if (arity === 0) continue;
        const key = `${itemModule}::${name}::${tag}`;
        constructors.push({
          ...nodeSpan(module, variant),
          key,
          llbcPath: key,
          text: variant.text,
          arity,
        });
      }
    }
    return constructors;
  },
  walkScanTree: (input: {
    readonly module: string;
    readonly rootNode: RustNode;
    readonly addFunction: (node: RustNode, owner: RustNode | undefined) => void;
  }): Array<GeneratedOrigin> => {
    const generated: Array<GeneratedOrigin> = [];
    const walk = (node: RustNode, owner: RustNode | undefined): void => {
      let inner = owner;
      const name = node.childForFieldName("name")?.text ?? "";
      const origin = nodeSpan(input.module, node);
      if (
        node.type === "function_item" ||
        node.type === "function_signature_item"
      ) {
        input.addFunction(node, owner);
        generated.push({
          ...origin,
          names: [...CLOSURE_CALLS, COMPILER_ITEM],
        });
        inner = node;
      } else if (
        node.type === "impl_item" ||
        node.type === "trait_item" ||
        node.type === "mod_item"
      )
        inner = node;
      else if (node.type === "const_item")
        generated.push({ ...origin, names: [name] });
      else if (node.type === "struct_item" || node.type === "enum_item")
        generated.push({
          ...origin,
          names: [name, ...CLOSURE_CALLS, COMPILER_ITEM],
        });
      else if (
        node.type === "attribute_item" &&
        Str.startsWith("#[derive(")(node.text)
      )
        generated.push({ ...origin, names: DERIVED });
      for (const child of node.namedChildren) walk(child, inner);
    };
    walk(input.rootNode, undefined);
    return generated;
  },
  declSpan: (decl: FunDecl, files: ReadonlyMap<number, string>): SourceSpan => {
    const { beg, end, file_id: file } = decl.item_meta.span.Untagged.data;
    const from = [beg.line, beg.col] as const;
    const to = [end.line, end.col] as const;
    return {
      file: files.get(file) ?? COMPILER_ITEM,
      at: spanText(from, to),
      from,
      to,
    };
  },
  inside: (outer: SourceSpan, inner: SourceSpan): boolean =>
    outer.file === inner.file &&
    before(outer.from, inner.from) &&
    before(inner.to, outer.to),
  openingOf: (code: string, at: number, kind: string): string => {
    const prior = Str.slice(0, at)(code);
    const nl = Option.getOrElse(Str.lastIndexOf("\n")(prior), () => -1);
    return Str.trim(`${Str.slice(nl + 1)(prior)}${kind}`);
  },
  readLeanDeclarations: (
    masked: {
      readonly code: string;
      readonly docs: ReadonlyArray<{
        readonly end: number;
        readonly text: string;
      }>;
    },
    scopeAt: (position: number) => string
  ): ReadonlyArray<LeanDeclaration> =>
    Arr.map(
      Arr.fromIterable(Str.matchAll(LEAN_DECL_RE)(masked.code)),
      (hit) => {
        const start = hit.index ?? 0;
        const near = Arr.findLast(masked.docs, (doc) => doc.end <= start);
        const doc =
          near._tag === "Some" &&
          LEAN_HEAD_RE.test(Str.slice(near.value.end, start)(masked.code))
            ? near.value.text
            : "";
        const [head, source = ""] = Str.split("\n")(doc);
        return {
          kind: hit[1] ?? "",
          name: hit[2] ?? "",
          doc: Str.trim(head),
          source: Str.trim(source),
          scope: scopeAt(start),
        };
      }
    ),
};
