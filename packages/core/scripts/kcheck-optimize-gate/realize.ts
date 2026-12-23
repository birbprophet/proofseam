import { existsSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { delimiter, join } from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  stripRustCfgTestItems,
  validateRustCrateScope,
} from "../../src/realize/index.ts";
import { type ProcResult, runProcSafe } from "../../src/realize/proc.ts";
import {
  compileLeanAsync,
  listLeanFiles,
} from "../../src/realize/rust-crate-lean.ts";
import { elanBin, isolatedTempRoot } from "../../src/realize/rust-guard.ts";
import {
  maskRustSource,
  type RustNode,
  withRustTree,
} from "../../src/realize/rust-syntax.ts";
import { findAeneasTools } from "../../src/realize/rust-toolchain.ts";

const CRATE = "proofseam_kcheck_core";
const CRATE_DIR = "rust/proofseam-kcheck-core";
const STEP_TIMEOUT_MS = 90_000;

export const PURE_MODULES = ["level", "policy", "nat"] as const;
export const SUPPORT_MODULES = ["limits", "table"] as const;
const MODULES: ReadonlyArray<string> = [...PURE_MODULES, ...SUPPORT_MODULES];

export interface RealizeContract {
  readonly translated: ReadonlyArray<string>;
  readonly extractedOnly: ReadonlyArray<string>;
  readonly leanNames: Readonly<Record<string, string>>;
  readonly auxiliary: ReadonlyArray<string>;
  readonly externalAxioms: ReadonlyArray<string>;
}

export const KCHECK_REALIZE_CONTRACT: RealizeContract = {
  translated: [
    "level::LevelArena::all_params_declared",
    "level::LevelArena::burn",
    "level::LevelArena::covers",
    "level::LevelArena::exhausted",
    "level::LevelArena::get",
    "level::LevelArena::get_meta",
    "level::LevelArena::is_always_zero",
    "level::LevelArena::is_empty",
    "level::LevelArena::is_nonzero",
    "level::LevelArena::len",
    "level::LevelArena::node_meta",
    "level::LevelArena::refuel",
    "level::LevelArena::struct_eq",
    "level::LevelArena::zero",
    "level::NameTable::is_empty",
    "level::NameTable::len",
    "level::hash_level",
    "nat::Nat::as_limbs",
    "nat::Nat::bit_len",
    "nat::Nat::from_u64",
    "nat::Nat::is_zero",
    "nat::Nat::to_u64",
    "nat::NatOp::cost",
    "nat::NatOp::named",
    "nat::decimal_parse_cost",
    "nat::division_cost",
    "nat::quotient_limbs",
    "nat::split_u128",
    "policy::AxiomPolicy::standard",
    "policy::AxiomPolicy::strict",
  ],
  extractedOnly: [
    "level::<LevelArena as Default>::default",
    "level::<NameTable as Default>::default",
    "level::LevelArena::imax",
    "level::LevelArena::intern_node",
    "level::LevelArena::is_equiv",
    "level::LevelArena::is_zero_equiv",
    "level::LevelArena::leq",
    "level::LevelArena::leq_normalized",
    "level::LevelArena::leq_offset",
    "level::LevelArena::max",
    "level::LevelArena::mk_imax",
    "level::LevelArena::mk_imax_normalized",
    "level::LevelArena::mk_max",
    "level::LevelArena::mk_max_normalized",
    "level::LevelArena::new",
    "level::LevelArena::normalize",
    "level::LevelArena::normalize_node",
    "level::LevelArena::param",
    "level::LevelArena::rollback",
    "level::LevelArena::subst_params",
    "level::LevelArena::succ",
    "level::LevelArena::with_limits",
    "level::NameTable::get",
    "level::NameTable::intern",
    "level::NameTable::intern_name",
    "level::NameTable::lookup",
    "level::NameTable::new",
    "level::NameTable::with_max_bytes",
    "level::hash_name",
    "nat::<Nat as Default>::default",
    "nat::<Nat as From<u64>>::from",
    "nat::<Nat as Ord>::cmp",
    "nat::<Nat as PartialOrd>::partial_cmp",
    "nat::<Nat as fmt::Display>::fmt",
    "nat::<NatError as fmt::Display>::fmt",
    "nat::Nat::add",
    "nat::Nat::div_rem",
    "nat::Nat::div_rem_u64",
    "nat::Nat::exact_log2",
    "nat::Nat::from_limbs",
    "nat::Nat::mul",
    "nat::Nat::parse_decimal",
    "nat::Nat::parse_decimal_canonical",
    "nat::Nat::pred",
    "nat::Nat::shl",
    "nat::Nat::shl1_with_bit",
    "nat::Nat::shr",
    "nat::Nat::sub",
    "nat::Nat::succ",
    "nat::parse_validated_digits",
    "nat::trim_leading_zeros",
    "policy::<PolicyError as fmt::Display>::fmt",
    "policy::AxiomPolicy::allows_subset_of",
    "policy::AxiomPolicy::check_axiom",
    "policy::AxiomPolicy::custom",
    "policy::AxiomPolicy::is_allowed",
    "policy::AxiomPolicy::with_allowed",
  ],
  leanNames: {
    "level::LevelArena::exhausted": "level.LevelArena.impl.exhausted",
  },
  auxiliary: [
    "alloc.alloc.Global.Insts.CoreAllocAllocatorClone",
    "core.alloc.AllocatorClone",
    "level.Level",
    "level.Level.Insts.CoreCloneClone",
    "level.Level.Insts.CoreCloneClone.clone",
    "level.Level.Insts.CoreMarkerCopy",
    "level.LevelArena",
    "level.LevelArena.all_params_declared_loop",
    "level.LevelArena.all_params_declared_loop.body",
    "level.LevelArena.covers.closure",
    "level.LevelArena.covers.closure.Insts.CoreOpsFunctionFnOnceTupleBool",
    "level.LevelArena.covers.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once",
    "level.LevelArena.covers.closure_1",
    "level.LevelArena.covers.closure_1.Insts.CoreOpsFunctionFnOnceTupleNameIdBool",
    "level.LevelArena.covers.closure_1.Insts.CoreOpsFunctionFnOnceTupleNameIdBool.call_once",
    "level.LevelArena.is_always_zero.closure",
    "level.LevelArena.is_always_zero.closure.Insts.CoreOpsFunctionFnOnceTupleLevelMetaBool",
    "level.LevelArena.is_always_zero.closure.Insts.CoreOpsFunctionFnOnceTupleLevelMetaBool.call_once",
    "level.LevelArena.is_nonzero.closure",
    "level.LevelArena.is_nonzero.closure.Insts.CoreOpsFunctionFnOnceTupleLevelMetaBool",
    "level.LevelArena.is_nonzero.closure.Insts.CoreOpsFunctionFnOnceTupleLevelMetaBool.call_once",
    "level.LevelId",
    "level.LevelId.Insts.CoreCmpEq",
    "level.LevelId.Insts.CoreCmpEq.assert_fields_are_eq",
    "level.LevelId.Insts.CoreCmpOrd",
    "level.LevelId.Insts.CoreCmpOrd.cmp",
    "level.LevelId.Insts.CoreCmpPartialEqLevelId",
    "level.LevelId.Insts.CoreCmpPartialEqLevelId.eq",
    "level.LevelId.Insts.CoreCmpPartialOrdLevelId",
    "level.LevelId.Insts.CoreCmpPartialOrdLevelId.partial_cmp",
    "level.LevelMeta",
    "level.LevelMeta.Insts.CoreCloneClone",
    "level.LevelMeta.Insts.CoreCloneClone.clone",
    "level.LevelMeta.Insts.CoreMarkerCopy",
    "level.NameId",
    "level.NameId.Insts.CoreCmpPartialEqNameId",
    "level.NameId.Insts.CoreCmpPartialEqNameId.eq",
    "level.NameTable",
    "nat.DECIMAL_CHUNK_DIGITS",
    "nat.Nat",
    "nat.NatOp",
    "nat.Repr",
    "policy.AxiomPolicy",
    "table.InternTable",
    "table.SETTLE",
    "table.SPREAD",
    "table.hash_words",
    "table.pair_key",
    "table.settle",
  ],
  externalAxioms: [
    "Str.Insts.CoreCmpPartialEqStr.eq",
    "U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from",
    "Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from",
    "alloc.collections.btree.set.BTreeSet",
    "alloc.collections.btree.set.BTreeSet.insert",
    "alloc.collections.btree.set.BTreeSetTGlobal.new",
    "alloc.vec.Vec.as_slice",
    "alloc.vec.Vec.pop",
    "core.mem.maybe_uninit.MaybeUninit",
    "core.num.U64.div_euclid",
    "core.num.U64.saturating_mul",
    "core.num.Usize.saturating_mul",
    "core.option.Option.Insts.CoreCmpPartialEqOption.eq",
    "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual",
    "core.option.Option.Insts.CoreOpsTry_traitTry.branch",
    "core.option.Option.map_or_else",
    "core.option.OptionShared0T.copied",
    "core.result.Result.ok",
    "core.slice.Slice.last",
    "core.slice.raw.from_ref",
  ],
};

interface RealizeCheck {
  readonly name: string;
  readonly ok: boolean;
  readonly detail: string;
}

export interface RealizeReport {
  readonly ok: boolean;
  readonly checks: ReadonlyArray<RealizeCheck>;
}

const sorted = (xs: Iterable<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe(Arr.fromIterable(xs)), Order.String);
const repeated = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  sorted(Arr.filter(xs, (x, index) => xs.indexOf(x) !== index));
const memoLast = <K extends ReadonlyArray<unknown>, V>(
  compute: (...key: K) => V
): ((...key: K) => V) => {
  let last: { readonly key: K; readonly value: V } | undefined;
  return (...key) => {
    const known = last;
    if (
      known !== undefined &&
      Arr.every(key, (part, i) => part === known.key[i])
    )
      return known.value;
    const value = compute(...key);
    last = { key, value };
    return value;
  };
};
const without = (
  xs: ReadonlyArray<string>,
  ys: ReadonlyArray<string>
): ReadonlyArray<string> => {
  const drop = new Set(ys);
  return sorted(Arr.filter(xs, (x) => !drop.has(x)));
};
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

const IMPURE_RE =
  /(?<!')\b(?:unsafe|extern|static|super|dyn|async|macro_rules|asm|global_asm|include|transmute|UnsafeCell|RefCell|OnceCell|Cell|Rc|Arc|Mutex|Atomic\w*)\b|\*\s*(?:const|mut)\b|\bcfg(?:_attr)?\b|\b(?:core|alloc)\s*::\s*(?:arch|cell|ffi|intrinsics|ptr|rc|sync|task)\b|\bstd\s*::/gu;
const CRATE_REF_RE = /\bcrate\s*::\s*(\{|\w+)/gu;

const crateRefs = (code: string): ReadonlyArray<string> =>
  Arr.map(
    Arr.fromIterable(Str.matchAll(CRATE_REF_RE)(code)),
    (hit) => hit[1] ?? ""
  );

interface SourceSpan {
  readonly file: string;
  readonly at: string;
  readonly from: readonly [number, number];
  readonly to: readonly [number, number];
}

interface SourceFunction extends SourceSpan {
  readonly key: string;
  readonly text: string;
  readonly llbcPath: string;
  readonly leanName: string | undefined;
  readonly leanDoc: string | undefined;
}

interface GeneratedOrigin extends SourceSpan {
  readonly names: ReadonlyArray<string>;
}

interface ModuleScan {
  readonly functions: ReadonlyArray<SourceFunction>;
  readonly generated: ReadonlyArray<GeneratedOrigin>;
  readonly impure: ReadonlyArray<string>;
  readonly refs: ReadonlyArray<string>;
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
const COMPILER_ITEM = "?";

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

const typeText = (node: RustNode | null): string =>
  Str.replaceAll(/\s+/gu, " ")(node?.text ?? COMPILER_ITEM);

const scanItems = (module: string, source: string) =>
  withRustTree({
    src: source,
    fn: (tree) => {
      const functions: Array<SourceFunction> = [];
      const generated: Array<GeneratedOrigin> = [];
      const addFunction = (node: RustNode, owner: RustNode | undefined) => {
        const name = node.childForFieldName("name")?.text ?? COMPILER_ITEM;
        const self = typeText(owner?.childForFieldName("type") ?? null);
        const trait = owner?.childForFieldName("trait") ?? null;
        const nested = owner !== undefined && owner.type !== "impl_item";
        const base = {
          ...nodeSpan(module, node),
          text: node.text,
          leanName: undefined,
          leanDoc: undefined,
        };
        if (nested)
          functions.push({
            ...base,
            key: `${module}::<${owner.type} ${typeText(owner.childForFieldName("name"))}>::${name}`,
            llbcPath: COMPILER_ITEM,
          });
        else if (trait !== null)
          functions.push({
            ...base,
            key: `${module}::<${self} as ${typeText(trait)}>::${name}`,
            llbcPath: `${module}::{trait}::${name}`,
          });
        else if (owner === undefined)
          functions.push({
            ...base,
            key: `${module}::${name}`,
            llbcPath: `${module}::${name}`,
            leanName: `${module}.${name}`,
            leanDoc: `[${CRATE}::${module}::${name}]:`,
          });
        else
          functions.push({
            ...base,
            key: `${module}::${self}::${name}`,
            llbcPath: `${module}::{type}::${name}`,
            leanName: `${module}.${self}.${name}`,
            leanDoc: `[${CRATE}::${module}::{${CRATE}::${module}::${self}}::${name}]:`,
          });
      };
      const walk = (node: RustNode, owner: RustNode | undefined): void => {
        let inner = owner;
        const name = node.childForFieldName("name")?.text ?? "";
        const origin = nodeSpan(module, node);
        if (
          node.type === "function_item" ||
          node.type === "function_signature_item"
        ) {
          addFunction(node, owner);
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
          node.text.startsWith("#[derive(")
        )
          generated.push({ ...origin, names: DERIVED });
        for (const child of node.namedChildren) walk(child, inner);
      };
      walk(tree.rootNode, undefined);
      return { functions, generated };
    },
  });

const scans = new Map<string, ModuleScan>();

const scanModule = (module: string, source: string): ModuleScan => {
  const key = `${module}\0${source}`;
  const known = scans.get(key);
  if (known !== undefined) return known;
  const stripped = stripRustCfgTestItems(source) ?? "";
  const code = maskRustSource({ src: stripped }) ?? "";
  const scan: ModuleScan = {
    ...scanItems(module, stripped),
    impure: sorted(
      Arr.map(Arr.fromIterable(Str.matchAll(IMPURE_RE)(code)), (hit) => hit[0])
    ),
    refs: crateRefs(code),
    present: Str.trim(code) !== "",
  };
  scans.set(key, scan);
  return scan;
};

const pureScans = (sources: ReadonlyMap<string, string>) =>
  Arr.map(PURE_MODULES, (module) =>
    scanModule(module, sources.get(module) ?? "")
  );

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
  const scanned = Arr.map(MODULES, (module) => ({
    module,
    scan: scanModule(module, input.sources.get(module) ?? ""),
  }));
  const inventory = Arr.flatMap(pureScans(input.sources), (scan) =>
    Arr.map(scan.functions, (fn) => fn.key)
  );
  const functions = sorted(inventory);
  const claimed = [...contract.translated, ...contract.extractedOnly];
  const scopeError = validateRustCrateScope({ code: lib });
  const libCode = maskRustSource({ src: lib }) ?? "";
  return reportOf([
    {
      name: "crate-scope",
      ok: scopeError === undefined,
      detail: scopeError ?? "clean",
    },
    emptyCheck(
      "modules-present",
      Arr.map(
        Arr.filter(
          scanned,
          ({ module, scan }) =>
            !scan.present ||
            !new RegExp(`\\bmod\\s+${module}\\s*;`, "u").test(libCode)
        ),
        ({ module }) => module
      )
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

const Index = Schema.Int.check(Schema.isGreaterThanOrEqualTo(0));
const Point = Schema.Struct({ line: Index, col: Index });
const SourceRange = Schema.Struct({ file_id: Index, beg: Point, end: Point });
const isFilled = (value: unknown): boolean => {
  if (typeof value === "object")
    return value !== null && Object.keys(value).length > 0;
  return value !== undefined && value !== "";
};
const Filled = Schema.Unknown.check(Schema.makeFilter(isFilled));
const Tagged = Schema.Record(Schema.String, Filled).check(
  Schema.makeFilter(
    (value) => !Array.isArray(value) && Object.keys(value).length === 1
  )
);
const Tag = Schema.Union([Schema.NonEmptyString, Tagged]);
const Shared = Schema.Struct({ Deduplicated: Index });
const Span = Schema.Union([
  Shared,
  Schema.Struct({
    Value: Schema.Tuple([
      Index,
      Schema.Struct({
        data: SourceRange,
        generated_from_span: Schema.NullOr(SourceRange),
      }),
    ]),
  }),
]);
const Ty = Schema.Union([
  Shared,
  Schema.Struct({ Value: Schema.Tuple([Index, Tag]) }),
]);
const Place = Schema.Struct({ kind: Tag, ty: Ty });
const Local = Schema.Struct({
  index: Index,
  name: Schema.NullOr(Schema.String),
  span: Span,
  ty: Ty,
  mutable: Schema.Boolean,
});
const Locals = Schema.Struct({
  arg_count: Index,
  locals: Schema.NonEmptyArray(Local),
}).check(
  Schema.makeFilter(({ locals }) =>
    Arr.every(locals, (local, position) => local.index === position)
  )
);
const Callee = Schema.Struct({
  func: Tagged,
  args: Schema.Array(Tagged),
  safety: Schema.NonEmptyString,
});
const Dropped = {
  place: Place,
  fn_ptr: Schema.Struct({ kind: Tag, generics: Filled }),
  kind: Schema.NonEmptyString,
};
const SwitchData = Schema.Struct({
  scrutinee: Tagged,
  branches: Schema.Array(Schema.Tuple([Filled, Index])),
  fallback: Schema.NullOr(Index),
});
const Unwinding = Schema.Struct({
  UnwindTerminate: Schema.Tuple([Schema.NonEmptyString, Filled]),
});
const Exit = Schema.Literals(["Return", "UnwindResume", "UndefinedBehavior"]);
const PLAIN_KINDS = [
  Schema.Struct({ StorageLive: Index }),
  Schema.Struct({ StorageDead: Index }),
  Schema.Struct({ Assign: Schema.Tuple([Place, Tagged]) }),
  Schema.Struct({ Borrowck: Tagged }),
  Schema.Struct({ PlaceMention: Place }),
] as const;
const statementOf = <K extends Schema.Constraint>(kind: K) =>
  Schema.Struct({
    span: Span,
    kind,
    comments_before: Schema.Array(Schema.String),
  });

interface Block {
  readonly id: number;
  readonly span: typeof Span.Type;
  readonly statements: ReadonlyArray<{
    readonly id: number;
    readonly span: typeof Span.Type;
    readonly kind: unknown;
  }>;
}
const Nested: Schema.Codec<Block> = Schema.suspend(() => StructuredBlock);
const StructuredStatement = Schema.Struct({
  ...statementOf(
    Schema.Union([
      ...PLAIN_KINDS,
      Exit,
      Unwinding,
      Schema.Struct({
        Call: Schema.Struct({ call: Callee, dest: Place, on_unwind: Nested }),
      }),
      Schema.Struct({ Drop: Schema.Struct({ ...Dropped, on_unwind: Nested }) }),
      Schema.Struct({
        Switch: Schema.Struct({
          data: SwitchData,
          branches: Schema.NonEmptyArray(Nested),
        }),
      }),
      Schema.Struct({ Loop: Nested }),
      Schema.Struct({ Break: Index }),
      Schema.Struct({ Continue: Index }),
    ])
  ).fields,
  id: Index,
});
const StructuredBlock = Schema.Struct({
  id: Index,
  span: Span,
  statements: Schema.Array(StructuredStatement),
});
const Terminator = statementOf(
  Schema.Union([
    Exit,
    Unwinding,
    Schema.Struct({ Goto: Schema.Struct({ target: Index }) }),
    Schema.Struct({
      Call: Schema.Struct({
        call: Callee,
        dest: Place,
        target: Index,
        on_unwind: Index,
      }),
    }),
    Schema.Struct({
      Drop: Schema.Struct({ ...Dropped, target: Index, on_unwind: Index }),
    }),
    Schema.Struct({
      Switch: Schema.Struct({
        data: SwitchData,
        branches: Schema.NonEmptyArray(Index),
      }),
    }),
  ])
);
const FlatBlock = Schema.Struct({
  statements: Schema.Array(statementOf(Schema.Union(PLAIN_KINDS))),
  terminator: Terminator,
});
const Body = Schema.Union([
  Schema.Struct({
    Structured: Schema.Struct({
      span: Span,
      locals: Locals,
      body: Schema.Struct({
        ...StructuredBlock.fields,
        statements: Schema.NonEmptyArray(StructuredStatement),
      }),
    }),
  }),
  Schema.Struct({
    Unstructured: Schema.Struct({
      span: Span,
      locals: Locals,
      body: Schema.NonEmptyArray(FlatBlock),
    }),
  }),
]);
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
const decodeLlbc = Schema.decodeUnknownResult(Llbc);
const decodeJson = Schema.decodeUnknownResult(
  Schema.fromJsonString(Schema.Unknown)
);
const isInlineSpan = Schema.is(Span.members[1]);
const isInline = Schema.is(
  Schema.Struct({ Value: Schema.Tuple([Index, Filled]) })
);
const isBody = Schema.is(Body);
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
const isShared = Schema.is(Schema.Struct({ Deduplicated: Schema.Finite }));
const isNameNode = Schema.is(
  Schema.Struct({
    Value: Schema.Tuple([
      Schema.Finite,
      Schema.Struct({ parent: Schema.Unknown, elem: Schema.Unknown }),
    ]),
  })
);

const partName = (part: unknown): string => {
  if (isIdent(part)) return part.Ident[0];
  if (isTypeImpl(part)) return "{type}";
  return isTraitImpl(part) ? "{trait}" : COMPILER_ITEM;
};

const makeNameReader = () => {
  const seen = new Map<number, string>();
  const read = (name: unknown): string => {
    if (Array.isArray(name)) return Arr.join(Arr.map(name, partName), "::");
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

const hasArity = (body: typeof Body.Type, arity: number): boolean => {
  const { locals } = "Structured" in body ? body.Structured : body.Unstructured;
  return locals.arg_count === arity && locals.locals.length > arity;
};

interface SharedNodes {
  readonly spans: Set<number>;
  readonly others: Set<number>;
}

const visit = (
  value: unknown,
  enter: (field: string, value: unknown) => void
): void => {
  if (typeof value !== "object" || value === null) return;
  for (const [field, child] of Object.entries(value)) {
    enter(field, child);
    visit(child, enter);
  }
};

const sharedNodes = (root: unknown): SharedNodes => {
  const nodes: SharedNodes = { spans: new Set(), others: new Set() };
  visit(root, (_, value) => {
    if (typeof value !== "object" || value === null || !("Value" in value))
      return;
    if (isInlineSpan(value)) nodes.spans.add(value.Value[0]);
    else if (isInline(value)) nodes.others.add(value.Value[0]);
  });
  return nodes;
};

const danglingReferences = (body: unknown, nodes: SharedNodes): boolean => {
  let dangling = false;
  visit(body, (field, value) => {
    if (field !== "span" && field !== "ty") return;
    const known = field === "span" ? nodes.spans : nodes.others;
    if (isShared(value) && !known.has(value.Deduplicated)) dangling = true;
  });
  return dangling;
};

type Decoded = Extract<
  ReturnType<typeof decodeLlbc>,
  { readonly _tag: "Success" }
>["success"];
type FunDecl = NonNullable<Decoded["translated"]["fun_decls"][number]>;

const declSpan = (
  decl: FunDecl,
  files: ReadonlyMap<number, string>
): SourceSpan => {
  const { beg, end, file_id: file } = decl.item_meta.span.Untagged.data;
  const from = [beg.line, beg.col] as const;
  const to = [end.line, end.col] as const;
  return {
    file: files.get(file) ?? COMPILER_ITEM,
    at: spanText(from, to),
    from,
    to,
  };
};

const before = (
  a: readonly [number, number],
  b: readonly [number, number]
): boolean => a[0] < b[0] || (a[0] === b[0] && a[1] <= b[1]);

const inside = (outer: SourceSpan, inner: SourceSpan): boolean =>
  outer.file === inner.file &&
  before(outer.from, inner.from) &&
  before(inner.to, outer.to);

interface LlbcInventory {
  readonly extracted: ReadonlyArray<string>;
  readonly unexpected: ReadonlyArray<string>;
}

export const readLlbcInventory = (input: {
  readonly llbc: string;
  readonly sources: ReadonlyMap<string, string>;
}): LlbcInventory | undefined => {
  const json = decodeJson(input.llbc);
  if (Result.isFailure(json)) return undefined;
  const decoded = decodeLlbc(json.success);
  if (Result.isFailure(decoded)) return undefined;
  const nodes = sharedNodes(json.success);
  const { has_errors: hasErrors, translated } = decoded.success;
  if (hasErrors || translated.crate_name !== CRATE) return undefined;
  const files = new Map(
    Arr.flatMap(translated.files, ({ id, name }) =>
      isLocalFile(name) ? [[id, name.Local] as const] : []
    )
  );
  const read = makeNameReader();
  const names = new Map<number, string>();
  for (const { key, value } of translated.item_names) {
    const name = read(value);
    if (!isFunKey(key)) continue;
    if (names.has(key.Fun)) return undefined;
    names.set(key.Fun, name);
  }
  const refused: Array<FunDecl> = [];
  const decls = Arr.flatMap(translated.fun_decls, (decl) => {
    if (decl === null || decl.item_meta.has_errors || !isBody(decl.body)) {
      if (decl !== null) refused.push(decl);
      return [];
    }
    return [{ decl, body: decl.body }];
  });
  if (
    repeated(
      Arr.map([...refused, ...Arr.map(decls, ({ decl }) => decl)], (decl) =>
        String(decl.def_id)
      )
    ).length > 0
  )
    return undefined;
  const scans = pureScans(input.sources);
  const functions = Arr.flatMap(scans, (scan) => scan.functions);
  const generated = Arr.flatMap(scans, (scan) => scan.generated);
  const pureFiles = new Set(
    Arr.map(PURE_MODULES, (module) => `proofseam-kcheck-core/src/${module}.rs`)
  );
  const extracted: Array<string> = [];
  const unexpected: Array<string> = [];
  const locate = (decl: FunDecl) => {
    const span = declSpan(decl, files);
    const path = names.get(decl.def_id) ?? COMPILER_ITEM;
    const pure =
      pureFiles.has(span.file) ||
      Arr.some(PURE_MODULES, (module) =>
        Str.startsWith(`${CRATE}::${module}::`)(path)
      );
    return { span, path, pure, label: `${path} at ${span.file}:${span.at}` };
  };
  for (const decl of refused) {
    const { label, pure } = locate(decl);
    if (pure) unexpected.push(label);
  }
  for (const { body, decl } of decls) {
    const { label, path, pure, span } = locate(decl);
    if (!pure) continue;
    if (
      !decl.item_meta.is_local ||
      !hasArity(body, decl.signature.inputs.length) ||
      danglingReferences(body, nodes)
    ) {
      unexpected.push(label);
      continue;
    }
    const match = Arr.filter(
      functions,
      (fn) =>
        `${CRATE}::${fn.llbcPath}` === path &&
        fn.file === span.file &&
        fn.at === span.at &&
        fn.text === decl.item_meta.source_text
    );
    if (match[0] !== undefined) {
      extracted.push(match[0].key);
      continue;
    }
    const terminal = Str.split("::")(path).at(-1) ?? COMPILER_ITEM;
    if (
      !Arr.some(
        generated,
        (origin) => inside(origin, span) && Arr.contains(origin.names, terminal)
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

interface LeanDeclaration {
  readonly kind: string;
  readonly name: string;
  readonly doc: string;
  readonly source: string;
  readonly scope: string;
}

interface LeanScope {
  readonly kind: "namespace" | "section" | "mutual";
  readonly name: string;
}

const LEAN_DECL_RE =
  /(?<![\w.'«])(def|axiom|theorem|lemma|opaque|abbrev|instance|example|inductive|structure|class|impl_def|macro|macro_rules|syntax|elab|elab_rules|notation|infixl?|infixr|prefix|postfix|initialize|builtin_initialize|constant|unsafe|partial|extern|sorry|admit|native_decide|alias|export|attribute|run_cmd|run_elab|run_meta)(?![\w.'])(?:[ \t\n]+([^\s({[:]+))?/gu;
const DEFINITION_KINDS = ["def", "structure", "inductive", "impl_def"] as const;
const LEAN_HEAD_RE = /^\s*(?:@\[[^\]]*\]\s*|(?:noncomputable|public)\s+)*$/u;

const maskLean = (lean: string) => {
  const docs: Array<{ readonly end: number; readonly text: string }> = [];
  let code = "";
  for (let i = 0; i < lean.length;) {
    let end = i + 1;
    if (Str.startsWith("--")(lean.slice(i, i + 2))) {
      while (end < lean.length && lean[end] !== "\n") end += 1;
    } else if (lean.slice(i, i + 2) === "/-") {
      let depth = 1;
      end = i + 2;
      while (end < lean.length && depth > 0) {
        const pair = lean.slice(end, end + 2);
        if (pair === "/-" || pair === "-/") {
          depth += pair === "/-" ? 1 : -1;
          end += 2;
        } else end += 1;
      }
      if (lean[i + 2] === "-")
        docs.push({ end, text: Str.trim(lean.slice(i + 3, end - 2)) });
    } else if (lean[i] === '"') {
      while (end < lean.length && lean[end] !== '"')
        end += lean[end] === "\\" ? 2 : 1;
      end += 1;
    } else {
      code += lean[i] ?? "";
      i += 1;
      continue;
    }
    code += Str.replaceAll(/[^\n]/gu, " ")(lean.slice(i, end));
    i = end;
  }
  return { code, docs };
};

const LEAN_SCOPE_RE =
  /(?<![\w.'«])(?:(namespace)(?![\w.'])\s*([^\s]*)|(section|mutual|end)(?![\w.'])[ \t]*([^\s]*))/gu;

const splitName = (name: string): ReadonlyArray<string> =>
  name === "" ? [""] : Str.split(".")(name);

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

const namespaceOf = (stack: ReadonlyArray<LeanScope>): string =>
  Arr.join(
    Arr.flatMap(stack, (scope) =>
      scope.kind === "namespace" ? [scope.name] : []
    ),
    "."
  );

const readLeanScopes = (code: string) => {
  let stack: ReadonlyArray<LeanScope> = [];
  const faults: Array<string> = [];
  const changes = Arr.map(
    Arr.fromIterable(Str.matchAll(LEAN_SCOPE_RE)(code)),
    (hit) => {
      const word = hit[1] ?? hit[3] ?? "";
      const name = hit[2] ?? hit[4] ?? "";
      if (word === "end") {
        const kept = closeScopes(stack, name);
        if (kept === undefined) faults.push(Str.trim(`unmatched end ${name}`));
        stack = kept ?? [];
      } else if (word === "namespace" || word === "section") {
        if (word === "namespace" && name === "")
          faults.push("unnamed namespace");
        stack = [
          ...stack,
          ...Arr.map(splitName(name), (part): LeanScope => ({
            kind: word,
            name: part,
          })),
        ];
      } else stack = [...stack, { kind: "mutual", name: "" }];
      return { at: hit.index ?? 0, scope: namespaceOf(stack) };
    }
  );
  if (namespaceOf(stack) !== "") faults.push("unclosed namespace");
  return {
    faults,
    scopeAt: (position: number): string => {
      const last = Arr.findLast(changes, ({ at }) => at < position);
      return last._tag === "Some" ? last.value.scope : "";
    },
  };
};

const readLeanDeclarations = (
  { code, docs }: ReturnType<typeof maskLean>,
  scopeAt: (position: number) => string
): ReadonlyArray<LeanDeclaration> =>
  Arr.map(Arr.fromIterable(Str.matchAll(LEAN_DECL_RE)(code)), (hit) => {
    const start = hit.index ?? 0;
    const near = Arr.findLast(docs, (doc) => doc.end <= start);
    const doc =
      near._tag === "Some" &&
      LEAN_HEAD_RE.test(code.slice(near.value.end, start))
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
  });

const reconcileLean = (input: {
  readonly lean: string;
  readonly sources: ReadonlyMap<string, string>;
  readonly contract: RealizeContract;
}) => {
  const { contract } = input;
  const masked = maskLean(input.lean);
  const { faults, scopeAt } = readLeanScopes(masked.code);
  const declarations = readLeanDeclarations(masked, scopeAt);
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

export interface RealizeEvidence {
  readonly charonCode: number;
  readonly aeneasCode: number;
  readonly leanCode: number;
  readonly llbc: string;
  readonly lean: string;
  readonly sources: ReadonlyMap<string, string>;
}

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

export const readPureSources = (
  rootDir: string
): ReadonlyMap<string, string> => {
  const srcDir = join(rootDir, CRATE_DIR, "src");
  return new Map(
    Arr.flatMap(["lib", ...MODULES], (module) => {
      const file = join(srcDir, `${module}.rs`);
      return existsSync(file)
        ? [[module, readFileSync(file, "utf8")] as const]
        : [];
    })
  );
};

const charonPattern = (name: string): string => `${CRATE}::${name}`;

const readIf = (file: string): string =>
  existsSync(file) ? readFileSync(file, "utf8") : "";

const failure = (name: string, result: ProcResult): RealizeCheck => ({
  name,
  ok: false,
  detail: Str.takeRight(400)(Str.trim(`${result.stderr}\n${result.stdout}`)),
});

export const extractPureModules = (input: {
  readonly rootDir: string;
  readonly contract?: RealizeContract | undefined;
}): Effect.Effect<RealizeReport> => {
  const contract = input.contract ?? KCHECK_REALIZE_CONTRACT;
  const sources = readPureSources(input.rootDir);
  const tools = findAeneasTools({ workspaceRoot: input.rootDir });
  if (tools === undefined)
    return Effect.succeed(
      reportOf([
        {
          name: "toolchain",
          ok: false,
          detail: "Charon/Aeneas toolchain unavailable",
        },
      ])
    );
  const extract = (
    stage: string,
    label: string,
    starts: ReadonlyArray<string>,
    extra: ReadonlyArray<string>
  ) => {
    const llbc = join(stage, `${label}.llbc`);
    return runProcSafe({
      cmd: tools.charon,
      args: [
        "cargo",
        "--preset=aeneas",
        `--dest-file=${llbc}`,
        ...Arr.flatMap(starts, (start) => ["--start-from", start]),
        ...extra,
        "--",
        "--locked",
        "--manifest-path",
        join(input.rootDir, CRATE_DIR, "Cargo.toml"),
        "--lib",
      ],
      cwd: stage,
      env: { CARGO_TARGET_DIR: join(stage, `target-${label}`) },
      timeoutMs: STEP_TIMEOUT_MS,
    }).pipe(Effect.map((result) => ({ llbc, result })));
  };
  return Effect.acquireUseRelease(
    Effect.sync(() =>
      mkdtempSync(join(isolatedTempRoot(), "proofseam-kcheck-realize-"))
    ),
    (stage) =>
      Effect.gen(function* () {
        const [whole, subset] = yield* Effect.all(
          [
            extract(
              stage,
              "whole",
              Arr.map(PURE_MODULES, (module) => `${CRATE}::${module}`),
              []
            ),
            extract(
              stage,
              "subset",
              Arr.map(contract.translated, charonPattern),
              Arr.flatMap(
                ["core::hash::Hash", "core::fmt::Debug", "core::fmt::Display"],
                (path) => ["--exclude", `{impl ${path} for _}`]
              )
            ),
          ],
          { concurrency: 2 }
        );
        if (whole.result.code !== 0 || subset.result.code !== 0)
          return reportOf([
            failure(
              "charon-extraction",
              whole.result.code !== 0 ? whole.result : subset.result
            ),
          ]);
        const leanDir = join(stage, "lean");
        const aeneas = yield* runProcSafe({
          cmd: tools.aeneas,
          args: ["-backend", "lean", "-dest", leanDir, subset.llbc],
          cwd: stage,
          timeoutMs: STEP_TIMEOUT_MS,
        });
        if (aeneas.code !== 0)
          return reportOf([failure("aeneas-translation", aeneas)]);
        const files = existsSync(leanDir) ? listLeanFiles(leanDir) : [];
        const [file] = files;
        if (file === undefined || files.length !== 1)
          return reportOf([
            {
              name: "aeneas-translation",
              ok: false,
              detail: `expected one Lean file, got ${String(files.length)}`,
            },
          ]);
        const lean = yield* compileLeanAsync({
          lean: elanBin("lean"),
          src: file,
          outOlean: join(stage, "kcheck.olean"),
          cwd: leanDir,
          leanPath: Arr.join(tools.leanPaths, delimiter),
        });
        if (lean.code !== 0) return reportOf([failure("lean-kernel", lean)]);
        return evaluateRealizeEvidence({
          contract,
          evidence: {
            charonCode: whole.result.code,
            aeneasCode: aeneas.code,
            leanCode: lean.code,
            llbc: readIf(whole.llbc),
            lean: readIf(file),
            sources,
          },
        });
      }),
    (stage) =>
      Effect.sync(() => rmSync(stage, { recursive: true, force: true }))
  );
};
