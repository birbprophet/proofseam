import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

import * as L from "../kcheck-optimize-gate/llbc.ts";
import * as M from "../kcheck-optimize-gate/realize.ts";
import {
  CONTRACT,
  CRATE,
  failing,
  FUNCTIONS,
  LEAN_NAMES,
  type SourceFn,
  SOURCES,
} from "./core.fake.ts";
import {
  type Definition,
  llbcBodyOps,
  localsOf,
  makeSharedName,
  NO_PARAMS,
  PRELUDE,
  preludeNames,
  RANGE,
  ref,
  ROOT_NAME,
  TYPE,
} from "./llbc-body.fake.ts";

const { structuredOf } = llbcBodyOps;

export interface DeclSeed {
  readonly path: string;
  readonly fn: SourceFn;
  readonly body?: unknown;
  readonly src?: unknown;
  readonly text?: string;
  readonly line?: number;
  readonly broken?: boolean;
  readonly foreign?: boolean;
  readonly id?: number;
  readonly inputs?: number;
}
export const fileModuleOf = (file: string): string =>
  Str.replaceAll(
    "/",
    "::"
  )(Str.replace(/^proofseam-kcheck-core\/src\/|\.rs$/gu, "")(file));
const charonPathOf = (fn: SourceFn): string => {
  const itemModule = fileModuleOf(fn.file);
  const name = Str.split("::")(fn.key).at(-1) ?? "";
  if (Str.includes("::<")(fn.key)) return `${itemModule}::{trait}::${name}`;
  if (fn.key === `${itemModule}::${name}`) return `${itemModule}::${name}`;
  return `${itemModule}::{type}::${name}`;
};
const seedOf = (fn: SourceFn): DeclSeed => ({ path: charonPathOf(fn), fn });
export const SEEDS = Arr.map(FUNCTIONS, seedOf);
const FILES = Arr.dedupe(Arr.map(FUNCTIONS, (fn) => fn.file));
export const ATTRIBUTES = {
  attributes: [
    { DocComment: "note" },
    { Builtin: { Inline: "Hint" } },
    { Unknown: { path: "default", args: null } },
  ],
  inline: "Hint",
  rename: null,
  public: true,
  exported: false,
};
const metaOf = (
  text: string | null,
  data: unknown,
  flags: { readonly is_local: boolean; readonly has_errors: boolean }
) => ({
  name: ref(ROOT_NAME),
  span: { Untagged: { data, generated_from_span: null } },
  source_text: text,
  attr_info: ATTRIBUTES,
  is_local: flags.is_local,
  started_from: true,
  is_extern: false,
  opacity: "Transparent",
  lang_item: null,
  diagnostic_item: null,
  has_errors: flags.has_errors,
});
export const META = metaOf(null, RANGE, { is_local: false, has_errors: false });
export const signatureOf = (inputs: number) => ({
  is_unsafe: false,
  abi: "Rust",
  is_variadic: false,
  inputs: inputs === 0 ? [] : Arr.makeBy(inputs, () => TYPE),
  output: TYPE,
});
interface CrateItems {
  readonly type_decls?: ReadonlyArray<unknown>;
  readonly fun_decls?: ReadonlyArray<unknown>;
  readonly global_decls?: ReadonlyArray<unknown>;
  readonly trait_decls?: ReadonlyArray<unknown>;
  readonly trait_impls?: ReadonlyArray<unknown>;
  readonly target_information?: ReadonlyArray<unknown>;
}

interface CrateParts {
  readonly names: ReadonlyArray<unknown>;
  readonly functions: ReadonlyArray<unknown>;
  readonly prelude?: ReadonlyArray<Definition>;
  readonly items?: CrateItems;
  readonly crate?: string;
  readonly hasErrors?: boolean;
}
export const crateOf = (input: CrateParts) => ({
  charon_version: "0.1.0",
  translated: {
    crate_name: input.crate ?? CRATE,
    preset: "Aeneas",
    target_information: [{ key: "target", value: { arch: "X86_64" } }],
    runtime_checks: {
      ub_checks: true,
      overflow_checks: true,
      contract_checks: false,
    },
    files: Arr.map(FILES, (Local, id) => ({
      id,
      name: { Local },
      crate_name: CRATE,
      contents: null,
    })),
    item_names: [
      ...Arr.map(preludeNames(input.prelude ?? PRELUDE), (value, id) => ({
        key: { TraitImpl: id },
        value,
      })),
      ...input.names,
    ],
    assoc_item_names: [null, { types: ["Output"], methods: [], consts: [] }],
    short_names: [{ key: { Fun: 0 }, value: ref(ROOT_NAME) }],
    type_decls: [null],
    fun_decls: [null, ...input.functions],
    global_decls: [null],
    trait_decls: [null],
    trait_impls: [null],
    entry_point: null,
    ordered_decls: [
      { Fun: { NonRec: 0 } },
      { Mixed: { Rec: [{ Fun: 0 }, { Global: 0 }] } },
    ],
    ...input.items,
  },
  has_errors: input.hasErrors ?? false,
});
const functionOf = (id: number, body: unknown, inputs = 0) => ({
  def_id: id,
  item_meta: META,
  generics: NO_PARAMS,
  signature: signatureOf(inputs),
  src: "Normal",
  body,
});
export const goodBody = (arity: number) =>
  structuredOf(["Return"], localsOf(arity));
export const llbcOf = (
  input: Omit<CrateParts, "names" | "functions"> & {
    readonly seeds: ReadonlyArray<DeclSeed>;
    readonly nameOf?: (name: unknown) => unknown;
  }
) => {
  const share = makeSharedName();
  const nameOf = input.nameOf ?? ((name: unknown) => name);
  return JSON.stringify(
    crateOf({
      ...input,
      names: Arr.map(input.seeds, ({ path }, id) => ({
        key: { Fun: id },
        value: nameOf(share(Str.split("::")(`${CRATE}::${path}`))),
      })),
      functions: Arr.map(input.seeds, (seed, id) => ({
        ...functionOf(
          seed.id ?? id,
          "body" in seed ? seed.body : goodBody(seed.fn.arity),
          seed.inputs ?? seed.fn.arity
        ),
        src: seed.src ?? "Normal",
        item_meta: metaOf(
          seed.text ?? seed.fn.text,
          {
            file_id: FILES.indexOf(seed.fn.file),
            beg: {
              line: seed.fn.from[0] + (seed.line ?? 0),
              col: seed.fn.from[1],
            },
            end: { line: seed.fn.to[0], col: seed.fn.to[1] },
          },
          {
            is_local: seed.foreign !== true,
            has_errors: seed.broken === true,
          }
        ),
      })),
    })
  );
};
export interface LeanSeed {
  readonly kind: string;
  readonly name: string;
  readonly doc: string;
  readonly source: string;
}
export const leanSeed = (key: string): LeanSeed => {
  const [fn] = Arr.filter(FUNCTIONS, (each) => each.key === key);
  return {
    kind: "def",
    name: LEAN_NAMES.get(key) ?? "",
    doc: fn?.leanDoc ?? "",
    source: `Source: '${fn?.file ?? ""}', lines ${fn?.at ?? ""}`,
  };
};
const plainSeed = (kind: string, name: string): LeanSeed => ({
  kind,
  name,
  doc: `[external::${name}]`,
  source: "Source: '/rustc/library/core/src/lib.rs', lines 1:0-1:1",
});
export const leanItem = (seed: LeanSeed) =>
  `/-- ${seed.doc}\n    ${seed.source}\n    Visibility: public -/\n@[rust_fun "{[@T]}::def"]\n${seed.kind} ${seed.name} : Nat\n`;
const leanOf = (
  seeds: ReadonlyArray<LeanSeed>,
  opening = `namespace ${CRATE}`,
  closing = `end ${CRATE}`
): string =>
  Arr.join(
    [
      `-- def generated\n/- axiom note /- nested -/ -/\n@[expose] public section\nnoncomputable section\n${opening}\n`,
      ...Arr.map(seeds, leanItem),
      `${closing}\n`,
    ],
    "\n"
  );
export const LEAN_SEEDS = [
  ...Arr.map(CONTRACT.externalAxioms, (name) => plainSeed("axiom", name)),
  ...Arr.map(CONTRACT.auxiliary, (name) => plainSeed("def", name)),
  ...Arr.map(CONTRACT.translated, leanSeed),
];
export const GOOD: M.RealizeEvidence = {
  charonCode: 0,
  aeneasCode: 0,
  leanCode: 0,
  llbc: llbcOf({ seeds: SEEDS }),
  lean: leanOf(LEAN_SEEDS),
  sources: SOURCES,
};
const failsWith = (change: Partial<M.RealizeEvidence>, check: string) => {
  const report = M.evaluateRealizeEvidence({
    evidence: { ...GOOD, ...change },
  });
  assert.isFalse(report.ok, check);
  assert.include(failing(report), check);
};

const readOne = (
  body: unknown,
  options: {
    readonly prelude?: ReadonlyArray<Definition>;
    readonly nameOf?: (name: unknown) => unknown;
  } = {}
) => {
  const fn = FUNCTIONS[0];
  assert.isDefined(fn);
  return {
    key: fn.key,
    inventory: M.readLlbcInventory({
      llbc: llbcOf({ seeds: [{ ...seedOf(fn), body }], ...options }),
      sources: SOURCES,
    }),
  };
};
const accepts = (
  body: unknown,
  prelude: ReadonlyArray<Definition> = PRELUDE
): void => {
  const { inventory, key } = readOne(body, { prelude });
  assert.deepStrictEqual(
    inventory,
    { extracted: [key], unexpected: [] },
    JSON.stringify(body)
  );
};
const refuses = (body: unknown, shown: string): void => {
  const { inventory } = readOne(body);
  assert.deepStrictEqual(inventory?.extracted, [], shown);
  assert.strictEqual(inventory?.unexpected.length, 1, shown);
};

const statusOf = (body: unknown, parts: Partial<CrateParts> = {}) =>
  L.readBodies(
    crateOf({ names: [], functions: [functionOf(5, body)], ...parts })
  )?.get(5);
export const isValid = (body: unknown): boolean =>
  typeof statusOf(body) === "object";

export const llbcCrateOps = {
  accepts,
  failsWith,
  functionOf,
  leanOf,
  metaOf,
  plainSeed,
  readOne,
  refuses,
  statusOf,
};
