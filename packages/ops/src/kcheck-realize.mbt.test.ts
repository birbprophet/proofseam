import { fileURLToPath } from "node:url";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import * as B from "./kcheck-optimize-gate/boundaries.ts";
import * as L from "./kcheck-optimize-gate/llbc.ts";
import * as M from "./kcheck-optimize-gate/realize.ts";

const ROOT = fileURLToPath(new URL("../../../", import.meta.url));
const SOURCES = M.readPureSources(ROOT);
const CONTRACT = M.KCHECK_REALIZE_CONTRACT;
const CLAIMED = [...CONTRACT.translated, ...CONTRACT.extractedOnly];
const MODULES = [...M.PURE_MODULES, ...M.SUPPORT_MODULES] as const;
const CRATE = "proofseam_kcheck_core";

const FUNCTIONS = M.sourceFunctions(SOURCES);
const LEAN_NAMES = new Map(
  Arr.map(FUNCTIONS, (fn) => [
    fn.key,
    CONTRACT.leanNames[fn.key] ?? fn.leanName ?? "",
  ])
);

const failing = (report: M.RealizeReport): ReadonlyArray<string> =>
  Arr.map(
    Arr.filter(report.checks, (c) => !c.ok),
    (c) => c.name
  );
const edit = (module: string, change: (source: string) => string) =>
  new Map([...SOURCES, [module, change(SOURCES.get(module) ?? "")] as const]);

const IMPURE = [
  "const fn raw(value: &u8) -> u8 { unsafe { *core::ptr::from_ref(value) } }",
  "static COUNTER: u64 = 0;",
  "struct Shared(core::cell::Cell<u64>);",
  "struct Counted(alloc::rc::Rc<u64>);",
  "struct Open(alloc::boxed::Box<dyn Fn()>);",
  "macro_rules! hidden { () => {}; }",
  "#[cfg(debug_assertions)]\nconst HIDDEN: u8 = 0;",
  "struct Pointer(*const u8);",
  "use super::check::KernelError;",
] as const;
const ESCAPES = [
  "use crate::check::KernelError;",
  "use crate::{expr::ExprId, limits::Limits};",
  "const LEAK: usize = crate::subst::LIMIT;",
] as const;
const BENIGN = [
  "// unsafe static dyn crate::check",
  "/* extern crate::expr */",
  'const NOTE: &str = "unsafe static crate::check";',
  "#[cfg(test)]\nmod extra { use crate::check::KernelError; fn probe() { unsafe {} } }",
] as const;

it.effect(
  "verifies only when tools, structure, and extraction all hold",
  () =>
    Effect.gen(function* () {
      const report = (ok: boolean): M.RealizeReport => ({
        ok,
        checks: [{ name: "probe", ok, detail: "probe" }],
      });
      const toolsVerdict = yield* exhaustive({
        axes: {
          hasCharon: [true, false],
          hasAeneas: [true, false],
          hasLeanPath: [true, false],
        },
        prop: ({ hasCharon, hasAeneas, hasLeanPath }) =>
          Effect.sync(() => {
            const tools = B.evaluateRealizeStatus({
              charonPath: hasCharon ? "/opt/bin/charon" : undefined,
              aeneasPath: hasAeneas ? "/opt/bin/aeneas" : undefined,
              leanPaths: hasLeanPath ? ["/opt/lean"] : [],
            });
            assert.isFalse(tools.ok);
            assert.strictEqual(
              tools.status,
              hasCharon && hasAeneas && hasLeanPath
                ? "unverified"
                : "unavailable"
            );
          }),
      });
      assert.strictEqual(
        toolsVerdict._tag,
        "Passed",
        JSON.stringify(toolsVerdict)
      );
      const verdict = yield* exhaustive({
        axes: {
          tooled: [true, false],
          structured: [true, false],
          extracted: ["absent", "bad", "good"],
        },
        prop: ({ extracted, structured, tooled }) =>
          Effect.sync(() => {
            const result = B.settleRealizeResult({
              tools: B.evaluateRealizeStatus({
                charonPath: tooled ? "/opt/bin/charon" : undefined,
                aeneasPath: tooled ? "/opt/bin/aeneas" : undefined,
                leanPaths: tooled ? ["/opt/lean"] : [],
              }),
              structure: report(structured),
              extraction:
                extracted === "absent"
                  ? undefined
                  : report(extracted === "good"),
            });
            const expected = tooled && structured && extracted === "good";
            assert.strictEqual(result.ok, expected);
            assert.strictEqual(result.status === "verified", expected);
            if (!structured || (tooled && extracted === "bad"))
              assert.strictEqual(result.status, "rejected");
            else if (!tooled) assert.strictEqual(result.status, "unavailable");
            else if (extracted === "absent")
              assert.strictEqual(result.status, "unverified");
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);

type SourceFn = (typeof FUNCTIONS)[number];
const partOf = (part: string) => {
  if (part === "{type}")
    return {
      Impl: { Ty: { ...PAYLOADS.header, skip_binder: TYPE } },
    };
  return part === "{trait}"
    ? {
        Impl: {
          Trait: {
            impl_id: 0,
            impl_trait: ref(ONLY.header),
            is_negative: false,
          },
        },
      }
    : { Ident: [part, 0] };
};
const makeSharedName = () => {
  const seen = new Map<string, number>();
  const share = (parts: ReadonlyArray<string>): unknown => {
    const last = parts.at(-1);
    if (last === undefined) return null;
    const key = Arr.join(parts, "::");
    const known = seen.get(key);
    if (known !== undefined) return { Deduplicated: known };
    const parent = share(Arr.dropRight(parts, 1));
    seen.set(key, seen.size);
    return { Value: [seen.size - 1, { parent, elem: partOf(last) }] };
  };
  return share;
};
const RANGE = {
  file_id: 0,
  beg: { line: 1, col: 0 },
  end: { line: 2, col: 1 },
};
const COMMON = 2;
const ONLY = {
  span: 70,
  type: 90,
  constant: 30,
  trait: 40,
  header: 50,
  name: 1,
} as const;
const ref = (id: number) => ({ Deduplicated: id });
const SPAN = ref(ONLY.span);
const TYPE = ref(ONLY.type);
const CONSTANT = ref(ONLY.constant);
const TRAIT = ref(ONLY.trait);
const NO_GENERICS = {
  regions: [],
  types: [],
  const_generics: [],
  trait_refs: [],
};
const DECLARATION = { id: 0, generics: NO_GENERICS };
const EMPTY_BINDER = { regions: [], outlives: [] };
const NO_PARAMS = {
  regions: [],
  types: [],
  const_generics: [],
  trait_clauses: [],
  outlives: [],
  trait_type_constraints: [],
};
const PAYLOADS = {
  span: { data: RANGE, generated_from_span: null },
  type: { Scalar: "Bool" },
  constant: { kind: { Bool: true }, ty: TYPE },
  trait: { kind: "SelfId", trait_decl_ref: DECLARATION },
  header: { params: NO_PARAMS, skip_binder: DECLARATION, kind: "Dyn" },
} as const;
interface Definition {
  readonly category: keyof typeof PAYLOADS;
  readonly id: number;
  readonly payload: unknown;
}
const PRELUDE: ReadonlyArray<Definition> = [
  { category: "type", id: COMMON, payload: PAYLOADS.type },
  { category: "type", id: ONLY.type, payload: "Never" },
  ...Arr.flatMap(["span", "constant", "trait", "header"] as const, (category) =>
    Arr.map([ONLY[category], COMMON], (id) => ({
      category,
      id,
      payload: PAYLOADS[category],
    }))
  ),
];
const define = ({ id, payload }: Pick<Definition, "id" | "payload">) => ({
  Value: [id, payload],
});
const ROOT_NAME = 600;
const nameNode = (id: number, elem: unknown) =>
  define({ id, payload: { parent: null, elem } });
const preludeNames = (
  prelude: ReadonlyArray<Definition>
): ReadonlyArray<unknown> => {
  const only = (category: Definition["category"]) =>
    Arr.filter(prelude, (each) => each.category === category);
  return [
    nameNode(ROOT_NAME, {
      Impl: {
        Ty: {
          params: {
            ...NO_PARAMS,
            const_generics: Arr.map(only("type"), (each, index) => ({
              index,
              name: "N",
              ty: define(each),
            })),
            trait_clauses: Arr.map(only("span"), (each, clause) => ({
              clause_id: clause,
              span: define(each),
              origin: "Dyn",
              trait_: { ...EMPTY_BINDER, skip_binder: DECLARATION },
            })),
            trait_type_constraints: Arr.map(only("trait"), (each) => ({
              ...EMPTY_BINDER,
              skip_binder: { trait_ref: define(each), type_id: 0, ty: TYPE },
            })),
          },
          skip_binder: define({
            id: 700,
            payload: {
              Adt: {
                id: 0,
                generics: {
                  ...NO_GENERICS,
                  const_generics: Arr.map(only("constant"), define),
                },
                builtin: null,
              },
            },
          }),
          kind: "Other",
        },
      },
    }),
    ...Arr.map(only("header"), (each, i) =>
      nameNode(ROOT_NAME + 1 + i, {
        Impl: {
          Trait: { impl_id: 0, impl_trait: define(each), is_negative: false },
        },
      })
    ),
  ];
};
const inlined = (from: number, payloads: ReadonlyArray<unknown>) =>
  Arr.map(payloads, (payload, i) => ({ Value: [from + i, payload] }));

const REGION_PARAM = {
  index: 0,
  name: "a",
  variance: "Covariant",
  mutability: "Shared",
  late_bound: true,
};
const OUTLIVES = {
  regions: [],
  outlives: [],
  skip_binder: ["Static", { Llo: TYPE }],
};
const bound = (inner: unknown) => ({
  regions: [REGION_PARAM],
  outlives: [OUTLIVES],
  skip_binder: inner,
});
const GENERICS = {
  regions: ["Erased", { Body: 0 }, { Var: { Bound: [0, 0] } }],
  types: [TYPE],
  const_generics: [CONSTANT],
  trait_refs: [bound(TRAIT)],
};
const TYPE_DECLARATION = { id: 1, generics: GENERICS, builtin: "Tuple" };
const POINTER = { kind: { Fun: 1 }, generics: GENERICS };
const METHOD = { kind: { Trait: [TRAIT, 0] }, generics: NO_GENERICS };
const PARAMS = {
  regions: [REGION_PARAM],
  types: [{ index: 0, name: "T", variance: "Invariant" }],
  const_generics: [{ index: 0, name: "N", ty: TYPE }],
  trait_clauses: [
    { clause_id: 0, span: SPAN, origin: "Dyn", trait_: bound(DECLARATION) },
    {
      clause_id: 1,
      span: SPAN,
      origin: { TraitItem: 0 },
      trait_: bound(DECLARATION),
    },
  ],
  outlives: [OUTLIVES],
  trait_type_constraints: [bound({ trait_ref: TRAIT, type_id: 0, ty: TYPE })],
};
const binderOf = (kind: unknown) => ({
  params: PARAMS,
  skip_binder: TYPE,
  kind,
});
const TYPES = inlined(100, [
  { Scalar: { Integer: { Signed: "I8" } } },
  { Scalar: { Integer: { Unsigned: "U64" } } },
  { Scalar: { Float: "F64" } },
  { Array: [TYPE, CONSTANT, TRAIT] },
  { Slice: [TYPE, TRAIT] },
  { Adt: TYPE_DECLARATION },
  { Ref: [{ Var: { Free: 0 } }, TYPE, "Mut"] },
  { RawPtr: [TYPE, "Shared"] },
  { FnDef: bound(METHOD) },
  { DynTrait: { binder: binderOf("Dyn") } },
  { DynTrait: { binder: binderOf({ TraitType: [0, 0] }) } },
  { DynTrait: { binder: binderOf({ TraitMethod: [0, 0] }) } },
  { TypeVar: { Free: 0 } },
  { TraitType: [TRAIT, 0, GENERICS] },
]);
const PLACE_REF = {
  kind: { Global: { Global: DECLARATION } },
  ty: TYPE,
};
const CONSTANTS = inlined(200, [
  { kind: { Integer: { Signed: ["I32", "-4"] } }, ty: TYPE },
  { kind: { Integer: { Unsigned: ["U8", "4"] } }, ty: TYPE },
  { kind: { Adt: [0, [CONSTANT]] }, ty: TYPE },
  { kind: { Ref: [PLACE_REF, { Length: CONSTANT }] }, ty: TYPE },
  {
    kind: { Ref: [PLACE_REF, { VTable: [bound(TRAIT), CONSTANT] }] },
    ty: TYPE,
  },
  { kind: { Str: "text" }, ty: TYPE },
  { kind: { FnDef: POINTER }, ty: TYPE },
  { kind: { Var: { Free: 0 } }, ty: TYPE },
  { kind: { Discriminant: [TYPE_DECLARATION, 0] }, ty: TYPE },
]);
const TRAITS = inlined(
  300,
  Arr.map(
    [
      { TraitImpl: DECLARATION },
      { Clause: [{ Free: 0 }, { regions: ["Erased"] }] },
      { ParentClause: [TRAIT, 0, { regions: [] }] },
      {
        BuiltinOrAuto: {
          builtin_data: "Copy",
          parent_trait_refs: [bound(TRAIT)],
          types: [{ value: TYPE, implied_trait_refs: [bound(TRAIT)] }],
          vtable: DECLARATION,
        },
      },
    ],
    (kind) => ({ kind, trait_decl_ref: DECLARATION })
  )
);
const PLACE = { kind: { Local: 0 }, ty: TYPE };
const projected = (projection: unknown) => ({
  kind: { Projection: [PLACE, projection] },
  ty: TYPE,
});
const localOf = (index: number, ty: unknown = TYPE) => ({
  index,
  name: null,
  span: SPAN,
  ty,
  mutable: true,
  borrowck_constraints: [],
  drop_flag_for: null,
});
const LOCAL = localOf(0);
const RICH_LOCALS = {
  arg_count: 0,
  locals: [
    {
      ...LOCAL,
      name: "named",
      span: {
        Value: [400, { data: RANGE, generated_from_span: RANGE }],
      },
      borrowck_constraints: [{ place: PLACE, ty: TYPE, variance: "Unknown" }],
      drop_flag_for: PLACE,
    },
    ...Arr.map(TYPES, (ty, i) => localOf(i + 1, ty)),
  ],
};
const statement = (kind: unknown) => ({
  id: 1,
  span: SPAN,
  kind,
  comments_before: ["note"],
});
const flat = (kind: unknown) => ({
  span: SPAN,
  kind,
  comments_before: ["note"],
});
const block = (kinds: ReadonlyArray<unknown>) => ({
  id: 0,
  span: SPAN,
  statements: Arr.map(kinds, statement),
});
const MOVE = { Move: PLACE };
const use = (operand: unknown) => ({ Use: [operand, "Yes"] });
const cast = (kind: unknown) => ({ UnaryOp: [{ Cast: kind }, MOVE] });
const RVALUES = [
  use(MOVE),
  use({ Read: projected("Deref") }),
  use({ Move: projected({ Field: [0, 1] }) }),
  use({ Move: projected({ Index: { offset: MOVE, from_end: false } }) }),
  use({ Move: { kind: { Global: DECLARATION }, ty: TYPE } }),
  ...Arr.map(TRAITS, (trait) => use({ Copy: [PLACE, trait] })),
  ...Arr.map(CONSTANTS, (Const) => use({ Const })),
  { Ref: { place: PLACE, kind: "Shared", ptr_metadata: MOVE } },
  { BinaryOp: ["BitXor", MOVE, MOVE] },
  { BinaryOp: [{ Shl: "Panic" }, MOVE, MOVE] },
  { UnaryOp: ["Not", MOVE] },
  { UnaryOp: [{ Neg: "Wrap" }, MOVE] },
  cast({ Scalar: { Integer: { Unsigned: "U8" } } }),
  cast({ Unsize: [TYPE, { Length: CONSTANT }, [0]] }),
  { Discriminant: PLACE },
  { Aggregate: [{ Adt: [TYPE_DECLARATION, 0, 0] }, [MOVE]] },
  { Aggregate: [{ Array: [TYPE, CONSTANT, TRAIT] }, [MOVE]] },
];
const PLAIN = [
  { StorageLive: 0 },
  { StorageDead: 0 },
  { Borrowck: { FakeRead: PLACE } },
  { Borrowck: { SetOutlives: ["Static", { Body: 0 }] } },
  { PlaceMention: PLACE },
  { Assign: [PLACE, use(MOVE)] },
];
const CALLEE = {
  func: { Regular: POINTER },
  args: [MOVE],
  safety: "Inherit",
};
const DROPPED = { place: PLACE, fn_ptr: METHOD, kind: "Precise" };
const SWITCH = {
  scrutinee: { Value: MOVE },
  branches: [[CONSTANT, 0]],
  fallback: 1,
};
const LEAVE = { UnwindTerminate: ["Abi", DECLARATION] };
const localsOf = (arity: number) => ({
  arg_count: arity,
  locals: Arr.makeBy(arity + 1, (i) => localOf(i)),
});
const LOCALS = localsOf(0);
const bodyWith = (locals: unknown, body: unknown) => ({
  span: SPAN,
  bound_body_regions: 0,
  locals,
  body,
  comments: [[0, ["note"]]],
});
const structuredOf = (
  kinds: ReadonlyArray<unknown>,
  locals: unknown = LOCALS
) => ({ Structured: bodyWith(locals, block(kinds)) });
const flatOf = (
  terminators: ReadonlyArray<unknown>,
  locals: unknown = LOCALS
) => ({
  Unstructured: bodyWith(
    locals,
    Arr.map(terminators, (kind) => ({
      statements: Arr.map(PLAIN, flat),
      terminator: flat(kind),
      kind: "Regular",
    }))
  ),
});
const GOOD_BODY = structuredOf(["Return"]);
const FLAT_BODY = flatOf(["Return"]);
const RICH_BODIES = [
  structuredOf(
    [
      ...PLAIN,
      ...Arr.map(RVALUES, (rvalue) => ({ Assign: [PLACE, rvalue] })),
      { Loop: block([{ Break: 0 }, { Loop: block([{ Continue: 1 }]) }]) },
      {
        Switch: {
          data: SWITCH,
          branches: [block(["UndefinedBehavior"]), block([])],
        },
      },
      {
        Switch: {
          data: { ...SWITCH, scrutinee: { Discriminant: PLACE } },
          branches: [block([]), block([])],
        },
      },
      {
        Call: { call: CALLEE, dest: PLACE, on_unwind: block(["UnwindResume"]) },
      },
      { Drop: { ...DROPPED, on_unwind: block([LEAVE]) } },
      "Return",
    ],
    RICH_LOCALS
  ),
  flatOf([
    { Goto: { target: 1 } },
    { Switch: { data: SWITCH, branches: [1, 2] } },
    { Call: { call: CALLEE, dest: PLACE, target: 1, on_unwind: 2 } },
    { Drop: { ...DROPPED, target: 1, on_unwind: 2 } },
    LEAVE,
    "UnwindResume",
  ]),
] as const;
type Path = ReadonlyArray<string>;
interface Located {
  readonly path: Path;
  readonly node: unknown;
}
const isObject = (value: unknown): value is Readonly<Record<string, unknown>> =>
  typeof value === "object" && value !== null;
const nodesOf = (node: unknown, path: Path = []): ReadonlyArray<Located> => [
  { path, node },
  ...(isObject(node)
    ? Arr.flatMap(Rec.toEntries(node), ([key, child]) =>
        nodesOf(child, [...path, key])
      )
    : []),
];
const replaceAt = (value: unknown, path: Path, next: unknown): unknown => {
  const [key, ...rest] = path;
  if (key === undefined) return next;
  if (Arr.isArray(value))
    return Arr.map(value, (child: unknown, i) =>
      String(i) === key ? replaceAt(child, rest, next) : child
    );
  return Rec.fromEntries(
    Arr.map(
      Rec.toEntries(isObject(value) ? value : {}),
      ([name, child]) =>
        [name, name === key ? replaceAt(child, rest, next) : child] as const
    )
  );
};
const without = (value: Readonly<Record<string, unknown>>, key: string) =>
  Rec.fromEntries(Arr.filter(Rec.toEntries(value), ([name]) => name !== key));
const NULLABLE = [
  "generated_from_span",
  "vtable",
  "drop_flag_for",
  "trait_clauses.0.span",
  "trait_clauses.1.span",
  "BuiltinOrAuto.types.0",
  "Array.2",
  "Slice.1",
  "kind.Ref.1",
] as const;
const FREE_TEXT = ["name", "Str", "comments_before.0", "1.0"] as const;
const endsWithAny = (path: Path, tails: ReadonlyArray<string>): boolean =>
  Arr.some(tails, (tail) =>
    Str.endsWith(`.${tail}`)(`.${Arr.join(path, ".")}`)
  );
const JUNK = { junk: true };
const corruptions = ({ node, path }: Located): ReadonlyArray<unknown> => {
  if (node === null) return [JUNK];
  if (typeof node === "string")
    return [JUNK, 17, ...(endsWithAny(path, FREE_TEXT) ? [] : ["Junk"])];
  if (typeof node === "number") return [JUNK, -1, 0.5, "0", 1_000_000];
  if (typeof node === "boolean") return [JUNK, "true", null];
  if (Arr.isArray(node)) return [JUNK, "junk", null, [...node, JUNK]];
  if (!isObject(node)) return [];
  return [
    JUNK,
    {},
    "junk",
    ...(endsWithAny(path, NULLABLE) ? [] : [null]),
    { ...node, junk: true },
    ...Arr.map(Rec.keys(node), (key) => without(node, key)),
    ...Arr.map(Rec.keys(node), (key) => ({ ...node, [key]: JUNK })),
  ];
};
const UNBOUNDED = [
  "id",
  "index",
  "line",
  "col",
  "file_id",
  "clause_id",
  "type_id",
  "bound_body_regions",
  "Free",
  "Body",
  "Fun",
  "TraitItem",
  "comments.0.0",
] as const;
const isRef = (node: unknown): node is { readonly Deduplicated: number } =>
  isObject(node) && "Deduplicated" in node;
const corruptedAt = (body: unknown) => (located: Located) =>
  Arr.map(corruptions(located), (next) => ({
    path: located.path,
    next,
    body: replaceAt(body, located.path, next),
  }));
const isLargeIndex = (path: Path, next: unknown): boolean =>
  next === 1_000_000 &&
  (endsWithAny(path, UNBOUNDED) || /^\d+$/u.test(path.at(-1) ?? ""));
const MALFORMED = Arr.flatMap(RICH_BODIES, (body) =>
  Arr.filter(
    Arr.flatMap(nodesOf(body), corruptedAt(body)),
    ({ next, path }) => !isLargeIndex(path, next)
  )
);
const REFERENCES = Arr.flatMap(RICH_BODIES, (body) =>
  Arr.flatMap(nodesOf(body), ({ node, path }) =>
    isRef(node) ? [{ body, path, id: node.Deduplicated }] : []
  )
);
const ALIASED = Arr.flatMap(REFERENCES, ({ body, id, path }) =>
  Arr.map(
    Arr.filter([...Rec.values(ONLY), 999], (other) => other !== id),
    (other) => ({
      path,
      next: other,
      body: replaceAt(body, path, ref(other)),
    })
  )
);
const isInline = (
  node: unknown
): node is { readonly Value: readonly [number, unknown] } =>
  isObject(node) && Arr.isArray(node["Value"]);
const MISFILED = Arr.flatMap(RICH_BODIES, (body) =>
  Arr.flatMap(nodesOf(body), ({ node, path }) =>
    isInline(node)
      ? Arr.map(
          Arr.filter(
            Rec.toEntries(PAYLOADS),
            ([category]) =>
              category !==
              (["type", "constant", "trait", "span"] as const)[
                Math.floor(node.Value[0] / 100) - 1
              ]
          ),
          ([category, payload]) => ({
            path,
            next: category,
            body: replaceAt(body, path, { Value: [node.Value[0], payload] }),
          })
        )
      : []
  )
);
const SPAN_AT = ["Structured", "span"];
const TYPE_AT = ["Structured", "locals", "locals", "0", "ty"];
const LOCAL_AT = ["Structured", "locals", "locals", "0", "index"];
const assigned = (place: unknown, rvalue: unknown) =>
  structuredOf([{ Assign: [place, rvalue] }, "Return"]);
const switched = (data: unknown) =>
  structuredOf([{ Switch: { data, branches: [block([]), block([])] } }]);
const MISMATCHED = [
  replaceAt(GOOD_BODY, SPAN_AT, ref(999)),
  replaceAt(GOOD_BODY, SPAN_AT, ref(ONLY.type)),
  replaceAt(GOOD_BODY, TYPE_AT, ref(999)),
  replaceAt(GOOD_BODY, TYPE_AT, ref(ONLY.name)),
  replaceAt(GOOD_BODY, TYPE_AT, ref(ONLY.span)),
  replaceAt(GOOD_BODY, TYPE_AT, { Value: [9, JUNK] }),
  replaceAt(GOOD_BODY, TYPE_AT, { Value: [9, { Constant: CONSTANT }] }),
  replaceAt(GOOD_BODY, LOCAL_AT, 1),
  replaceAt(GOOD_BODY, LOCAL_AT, -1),
  structuredOf(["Return"], { arg_count: 0, locals: [LOCAL, LOCAL] }),
  structuredOf([]),
  structuredOf([{ Error: "unsupported" }]),
  structuredOf(["Unknown"]),
  structuredOf([{ Goto: { target: 0 } }]),
  structuredOf([{ Break: 0 }]),
  structuredOf([{ Loop: block([{ Continue: 1 }]) }]),
  assigned({ kind: { Local: 1 }, ty: TYPE }, use(MOVE)),
  assigned({ kind: { Upvar: 0 }, ty: TYPE }, use(MOVE)),
  assigned(PLACE, { Use: [{ Move: 0 }, "Yes"] }),
  assigned(PLACE, { Use: MOVE }),
  assigned(
    PLACE,
    use({
      Const: {
        Value: [9, { kind: { Integer: { Unsigned: ["U8", "-4"] } }, ty: TYPE }],
      },
    })
  ),
  assigned(PLACE, { Guess: MOVE }),
  switched({ ...SWITCH, branches: [[CONSTANT, 2]] }),
  switched({ ...SWITCH, fallback: 2 }),
  flatOf([]),
  flatOf([{ Loop: block(["Return"]) }]),
  flatOf([{ Goto: { target: 1 } }]),
];
const BAD_BODIES: ReadonlyArray<unknown> = [
  null,
  "Opaque",
  {},
  { Structured: null },
  { Structured: {} },
  { Structured: "body" },
  { Unstructured: null },
  ...MISMATCHED,
];
interface DeclSeed {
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
const seedOf = (fn: SourceFn): DeclSeed => ({ path: fn.llbcPath, fn });
const SEEDS = Arr.map(FUNCTIONS, seedOf);
const FILES = Arr.dedupe(Arr.map(FUNCTIONS, (fn) => fn.file));
const ATTRIBUTES = {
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
const META = metaOf(null, RANGE, { is_local: false, has_errors: false });
const signatureOf = (inputs: number) => ({
  is_unsafe: false,
  abi: "Rust",
  is_variadic: false,
  inputs: inputs === 0 ? [] : Arr.makeBy(inputs, () => TYPE),
  output: TYPE,
});
interface CrateParts {
  readonly names: ReadonlyArray<unknown>;
  readonly functions: ReadonlyArray<unknown>;
  readonly prelude?: ReadonlyArray<Definition>;
  readonly items?: Readonly<Record<string, unknown>>;
  readonly crate?: string;
  readonly hasErrors?: boolean;
}
const crateOf = (input: CrateParts) => ({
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
const goodBody = (arity: number) => structuredOf(["Return"], localsOf(arity));
const llbcOf = (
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
interface LeanSeed {
  readonly kind: string;
  readonly name: string;
  readonly doc: string;
  readonly source: string;
}
const leanSeed = (key: string): LeanSeed => {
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
const leanItem = (seed: LeanSeed) =>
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
const LEAN_SEEDS = [
  ...Arr.map(CONTRACT.externalAxioms, (name) => plainSeed("axiom", name)),
  ...Arr.map(CONTRACT.auxiliary, (name) => plainSeed("def", name)),
  ...Arr.map(CONTRACT.translated, leanSeed),
];
const GOOD: M.RealizeEvidence = {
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

it.effect(
  "tracks Lean scopes through every open and close",
  () =>
    Effect.gen(function* () {
      const insertBefore = (at: number, text: string, closing?: string) =>
        Arr.reduce(
          [leanItem(leanSeed(CONTRACT.translated[at] ?? ""))],
          leanOf(LEAN_SEEDS, undefined, closing),
          (lean, item) => Str.replace(item, `${text}\n${item}`)(lean)
        );
      const evaluate = (lean: string) =>
        M.evaluateRealizeEvidence({ evidence: { ...GOOD, lean } });
      const verdict = yield* exhaustive({
        axes: {
          at: [0, 9, 19, CONTRACT.translated.length - 1],
          fault: [
            "premature end",
            "other namespace",
            "nested namespace",
            "dotted namespace",
          ],
        },
        prop: ({ at, fault }) =>
          Effect.sync(() => {
            const { before, closing } = SCOPE_FAULTS[fault];
            const report = evaluate(insertBefore(at, before, closing));
            assert.isFalse(report.ok);
            assert.include(failing(report), "lean-scopes");
            assert.include(failing(report), "untranslated-functions");
            const find = (name: string) =>
              Arr.join(
                Arr.map(
                  Arr.filter(report.checks, (c) => c.name === name),
                  (c) => c.detail
                ),
                ""
              );
            assert.include(
              find("lean-scopes"),
              LEAN_NAMES.get(CONTRACT.translated[at] ?? "") ?? "missing"
            );
            assert.include(
              find("untranslated-functions"),
              CONTRACT.translated[at] ?? "missing"
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const [fault, closing] of Rec.toEntries(CLOSING_FAULTS)) {
        const names = failing(evaluate(leanOf(LEAN_SEEDS, undefined, closing)));
        assert.include(names, "lean-scopes", fault);
        assert.notInclude(names, "untranslated-functions", fault);
      }
      for (const [fault, opening] of Rec.toEntries(FILE_FAULTS))
        assert.deepStrictEqual(
          failing(evaluate(leanOf(LEAN_SEEDS, opening))),
          ["lean-scopes"],
          fault
        );
      for (const [fault, closing] of Rec.toEntries(ESCAPED_FAULTS))
        assert.include(
          failing(evaluate(leanOf(LEAN_SEEDS, undefined, closing))),
          "lean-scopes",
          fault
        );
      for (const text of BALANCED)
        assert.deepStrictEqual(
          failing(evaluate(insertBefore(9, text))),
          [],
          text
        );
      for (const text of NESTED_NAMESPACES)
        assert.deepStrictEqual(
          failing(evaluate(insertBefore(9, text))),
          ["lean-namespace"],
          text
        );
      assert.include(
        failing(evaluate(insertBefore(9, `end ${CRATE}\nnamespace ${CRATE}`))),
        "lean-namespace"
      );
    }),
  60_000
);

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
const isValid = (body: unknown): boolean => typeof statusOf(body) === "object";

it.effect(
  "keeps shared identifiers inside their own category",
  () =>
    Effect.gen(function* () {
      for (const { body, path } of REFERENCES)
        assert.isTrue(isValid(replaceAt(body, path, ref(COMMON))));
      accepts(
        replaceAt(GOOD_BODY, TYPE_AT, ref(ONLY.type)),
        redefined(ONLY.type, { Slice: [ref(COMMON), null] })
      );
      for (const payload of UNTYPED) {
        const prelude = redefined(ONLY.type, payload);
        assert.isUndefined(
          readOne(GOOD_BODY, { prelude }).inventory,
          JSON.stringify(payload)
        );
      }
      const verdict = yield* exhaustive({
        axes: {
          category: ["span", "type", "constant", "trait", "header"],
          form: ["twice", "again"],
        },
        prop: ({ category, form }) =>
          Effect.sync(() => {
            const id = form === "twice" ? COMMON : ONLY[category];
            const { inventory } = readOne(GOOD_BODY, {
              prelude: [
                ...PRELUDE,
                { category, id, payload: PAYLOADS[category] },
              ],
            });
            assert.isUndefined(inventory, `${category} ${form}`);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const names: ReadonlyArray<(name: unknown) => unknown> = [
        () => [partOf("level")],
        () => null,
        () => ref(ONLY.type),
        () => ({ Value: [500, PAYLOADS.type] }),
        (name) => ({ ...(isObject(name) ? name : {}), junk: true }),
        (name) => replaceAt(name, ["Value", "1", "elem"], { Ident: ["x"] }),
        (name) => replaceAt(name, ["Value", "1", "parent"], ref(999)),
      ];
      for (const nameOf of names)
        assert.isUndefined(readOne(GOOD_BODY, { nameOf }).inventory);
    }),
  60_000
);

const redefined = (id: number, payload: unknown): ReadonlyArray<Definition> =>
  Arr.map(PRELUDE, (each) => (each.id === id ? { ...each, payload } : each));
const UNTYPED = [
  JUNK,
  { Scalar: "Junk" },
  { Constant: CONSTANT },
  { AtLeast: ref(COMMON) },
  { Slice: [ref(ONLY.type), null] },
  { Slice: [ref(ONLY.name), null] },
  { Slice: [ref(999), null] },
  { parent: null, elem: { Ident: ["level", 0] } },
  "True",
] as const;

it.effect(
  "reconciles Lean declarations with the contract both ways",
  () =>
    Effect.gen(function* () {
      assert.deepStrictEqual(
        failing(M.evaluateRealizeEvidence({ evidence: GOOD })),
        []
      );
      assert.isFalse(
        M.evaluateRealizeEvidence({
          evidence: GOOD,
          contract: { ...CONTRACT, translated: [] },
        }).ok
      );
      let completed = 0;
      const verdict = yield* checkTape({
        seed: 0x6a_7e32,
        runs: 12,
        gen: (t) => ({
          at: t.int(0, CONTRACT.translated.length - 1),
          step: t.int(1, CONTRACT.translated.length - 1),
          auxiliary: t.pick(CONTRACT.auxiliary) ?? "",
          axiom: t.pick(CONTRACT.externalAxioms) ?? "",
          phase:
            t.pick(["charonCode", "aeneasCode", "leanCode"] as const) ??
            "charonCode",
          code: t.pick([1, 2, 101, 124, -1] as const) ?? 1,
          escape:
            t.pick(["sorry", "admit", "native_decide"] as const) ?? "sorry",
          kind:
            t.pick([
              "theorem",
              "opaque",
              "abbrev",
              "instance",
              "alias",
            ] as const) ?? "theorem",
          added: `level.probe_${String(t.int(1, 9999))}`,
        }),
        prop: (d) =>
          Effect.sync(() => {
            const phases = {
              charonCode: "charon-extraction",
              aeneasCode: "aeneas-translation",
              leanCode: "lean-kernel",
            } as const;
            failsWith({ [d.phase]: d.code }, phases[d.phase]);
            failsWith({ llbc: "" }, "llbc-complete");
            failsWith(
              { llbc: llbcOf({ seeds: SEEDS, hasErrors: true }) },
              "llbc-complete"
            );
            failsWith(
              { llbc: llbcOf({ seeds: SEEDS, crate: "other" }) },
              "llbc-complete"
            );
            const key = CONTRACT.translated[d.at] ?? "";
            const name = LEAN_NAMES.get(key) ?? "";
            const other = leanSeed(
              CONTRACT.translated[
                (d.at + d.step) % CONTRACT.translated.length
              ] ?? ""
            );
            const change = (target: string, next: Partial<LeanSeed>) =>
              leanOf(
                Arr.map(LEAN_SEEDS, (seed) =>
                  seed.name === target ? { ...seed, ...next } : seed
                )
              );
            const drop = (target: string) =>
              leanOf(Arr.filter(LEAN_SEEDS, (seed) => seed.name !== target));
            failsWith({ lean: drop(name) }, "untranslated-functions");
            for (const next of [
              { name: d.added },
              { doc: other.doc },
              { doc: "" },
              { source: other.source },
            ]) {
              const lean = change(name, next);
              failsWith({ lean }, "untranslated-functions");
              failsWith({ lean }, "unexpected-translations");
            }
            failsWith(
              { lean: change(name, { kind: "axiom" }) },
              "untranslated-functions"
            );
            failsWith(
              { lean: change(name, { kind: "axiom" }) },
              "undisclosed-axioms"
            );
            const extra = (seed: LeanSeed) => leanOf([...LEAN_SEEDS, seed]);
            failsWith(
              { lean: extra(plainSeed("def", d.added)) },
              "unexpected-translations"
            );
            failsWith(
              { lean: extra(leanSeed(key)) },
              "unexpected-translations"
            );
            failsWith(
              { lean: extra(plainSeed("def", d.auxiliary)) },
              "unexpected-translations"
            );
            failsWith(
              { lean: extra(plainSeed(d.kind, d.added)) },
              "unexpected-translations"
            );
            failsWith(
              { lean: `${GOOD.lean}\n  by ${d.escape}` },
              "unexpected-translations"
            );
            failsWith({ lean: drop(d.auxiliary) }, "stale-translations");
            failsWith({ lean: drop(d.axiom) }, "stale-axioms");
            failsWith(
              { lean: extra(plainSeed("axiom", d.added)) },
              "undisclosed-axioms"
            );
            failsWith(
              {
                lean: Str.replace(
                  leanItem(plainSeed("axiom", d.axiom)),
                  `axiom ${d.axiom} : Nat\n`
                )(GOOD.lean),
              },
              "undisclosed-axioms"
            );
            for (const namespace of [
              "",
              "namespace other",
              `namespace ${CRATE}\nnamespace inner`,
            ])
              failsWith(
                { lean: leanOf(LEAN_SEEDS, namespace) },
                "lean-namespace"
              );
            completed += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(completed, 12);
    }),
  60_000
);

const LAYOUT = {
  size: {
    chosen: define({ id: 1, payload: { Constant: CONSTANT } }),
    guarantee: define({
      id: 2,
      payload: {
        AtLeast: define({
          id: 3,
          payload: { AlignTo: { base: ref(1), target_align: ref(1) } },
        }),
      },
    }),
  },
  align: {
    chosen: define({
      id: 4,
      payload: {
        Max: [define({ id: 5, payload: { Plus: [ref(1), ref(3)] } })],
      },
    }),
    guarantee: define({ id: 6, payload: { FromMetadata: "DynAlign" } }),
  },
  discriminator: {
    Branch: {
      offset: { guarantee: { GuaranteedAlignment: ref(1) }, chosen: 0 },
      int_ty: { Signed: "I8" },
      children: [
        [
          {
            start: { Signed: ["I8", "0"] },
            end: { Unsigned: ["U8", "1"] },
          },
          { Known: 0 },
        ],
      ],
      fallback: "Invalid",
    },
  },
  inhabited: define({
    id: 1,
    payload: {
      Or: [
        define({ id: 2, payload: "True" }),
        define({ id: 3, payload: { And: [ref(2)] } }),
        define({ id: 4, payload: { GenericType: TYPE } }),
      ],
    },
  }),
  variant_layouts: [
    {
      field_offsets: [{ guarantee: { AtOffset: ref(1) }, chosen: 0 }],
      inhabited: ref(2),
      tagger: [[0, { Signed: ["I8", "0"] }]],
    },
  ],
  union_chunks: [[0, 1]],
  repr: {
    repr_algo: "Rust",
    align_modif: { Align: 8 },
    transparent: false,
    explicit_discr_type: { Unsigned: "U8" },
  },
};
const FIELD = {
  span: META.span,
  attr_info: ATTRIBUTES,
  name: "field",
  is_positional: false,
  ty: TYPE,
};
const typeDeclOf = (src: unknown, kind: unknown, metadata: unknown) => ({
  def_id: 0,
  item_meta: META,
  generics: PARAMS,
  src,
  kind,
  layout: [],
  monomorphic_layouts: [{ key: GENERICS, value: [] }],
  ptr_metadata: metadata,
  marker_traits: null,
});
const PREDICATE = { binder: binderOf("Dyn") };
const IMPLEMENTED = {
  impl_ref: DECLARATION,
  trait_ref: DECLARATION,
  item_id: 0,
  reuses_default: false,
};
const DEFAULTED = { trait_ref: DECLARATION, item_id: 0 };
const ASSOCIATED = { value: TYPE, implied_trait_refs: [bound(TRAIT)] };
const boundItem = (inner: unknown) => ({
  params: NO_PARAMS,
  skip_binder: inner,
  kind: "Other",
});
const globalOf = (src: unknown, kind: unknown) => ({
  def_id: 0,
  item_meta: META,
  generics: NO_PARAMS,
  ty: TYPE,
  size: { chosen: ref(1), guarantee: null },
  align: { chosen: ref(1), guarantee: null },
  ptr_metadata: CONSTANT,
  src,
  global_kind: kind,
  value: CONSTANT,
});
const RICH_ITEMS = {
  type_decls: [
    {
      ...typeDeclOf("Normal", { Struct: [FIELD] }, "None"),
      layout: [{ key: "target", value: LAYOUT }],
      marker_traits: {
        is_sized: true,
        is_send: true,
        is_sync: true,
        is_freeze: true,
        is_unpin: true,
      },
    },
    typeDeclOf(
      {
        Closure: {
          info: {
            kind: "Fn",
            closure_body: DECLARATION,
            fn_once_impl: bound(DECLARATION),
            fn_mut_impl: bound(DECLARATION),
            fn_impl: bound(DECLARATION),
            signature: bound(signatureOf(1)),
          },
        },
      },
      {
        Enum: [
          {
            id: 0,
            span: META.span,
            attr_info: ATTRIBUTES,
            name: "Case",
            fields: [FIELD],
            discriminant: { Signed: ["Isize", "0"] },
          },
        ],
      },
      { VTable: TYPE_DECLARATION }
    ),
    typeDeclOf(
      {
        VTable: {
          dyn_predicate: PREDICATE,
          field_map: ["Size", { Method: [0, [0]] }, { SuperTrait: 0 }],
          supertrait_map: [0],
        },
      },
      { Alias: TYPE },
      { InheritFrom: TYPE }
    ),
    typeDeclOf({ Builtin: "Box" }, "Opaque", "Length"),
  ],
  fun_decls: Arr.map(
    [
      "Normal",
      { InherentImpl: { self_ty: TYPE } },
      { TraitDefault: DEFAULTED },
      { TraitImpl: IMPLEMENTED },
      { GlobalInitializer: DECLARATION },
    ],
    (src, id) => ({
      ...functionOf(id, "Opaque", 1),
      generics: PARAMS,
      src,
      body:
        id === 0
          ? {
              Intrinsic: {
                name: "unreachable",
                arg_names: ["v"],
                fallback: DECLARATION,
                fallback_is_spec: false,
              },
            }
          : "Opaque",
    })
  ),
  global_decls: [
    globalOf("Normal", "AnonConst"),
    globalOf(
      { TraitImpl: IMPLEMENTED },
      { Static: { is_mut: false, is_safe: true, is_thread_local: false } }
    ),
    globalOf(
      {
        VTableInstance: {
          self_ty: TYPE,
          dyn_ty: PREDICATE,
          trait_ref: DECLARATION,
          impl_ref: DECLARATION,
        },
      },
      "VTable"
    ),
  ],
  trait_decls: [
    {
      def_id: 0,
      item_meta: META,
      src: "Normal",
      is_unsafe: false,
      is_auto: false,
      impl_restriction: { Restricted: ref(ROOT_NAME) },
      generics: PARAMS,
      implied_clauses: PARAMS.trait_clauses,
      consts: [
        {
          name: "LIMIT",
          attr_info: ATTRIBUTES,
          ty: TYPE,
          default: DECLARATION,
        },
      ],
      types: [
        boundItem({
          name: "Output",
          attr_info: ATTRIBUTES,
          default: ASSOCIATED,
          implied_clauses: PARAMS.trait_clauses,
        }),
      ],
      methods: [
        boundItem({
          name: "call",
          item_meta: META,
          signature: signatureOf(1),
          default: DECLARATION,
        }),
      ],
      vtable: TYPE_DECLARATION,
    },
  ],
  trait_impls: [
    {
      def_id: 0,
      item_meta: META,
      src: "Builtin",
      impl_trait: DECLARATION,
      is_negative: false,
      is_unsafe: false,
      generics: PARAMS,
      implied_trait_refs: [bound(TRAIT)],
      consts: [DECLARATION],
      types: [boundItem(ASSOCIATED)],
      methods: [boundItem(DECLARATION)],
      vtable: { VTable: DECLARATION },
    },
  ],
};
const RICH_CRATE = crateOf({ names: [], functions: [], items: RICH_ITEMS });
const isHealthy = (crate: unknown): boolean => {
  const bodies = L.readBodies(crate);
  return (
    bodies !== undefined &&
    !Arr.contains(Arr.fromIterable(bodies.values()), "malformed")
  );
};
const CRATE_TEXT = [
  ...FREE_TEXT,
  "charon_version",
  "crate_name",
  "Local",
  "key",
  "DocComment",
  "types.0",
  "arg_names.0",
] as const;
const CRATE_NULLABLE = [
  ...NULLABLE,
  "guarantee",
  "chosen",
  "discriminator",
  "variant_layouts.0",
  "union_chunks",
  "align_modif",
  "explicit_discr_type",
  "marker_traits",
  "fn_mut_impl",
  "fn_impl",
  "impl_ref",
  "default",
  "fallback",
  "assoc_item_names.1",
  ...Arr.flatMap(["type", "fun", "global", "trait"], (kind) =>
    Arr.makeBy(5, (i) => `${kind}_decls.${String(i)}`)
  ),
  "trait_impls.0",
  "consts.0",
  "implied_clauses.0.span",
  "implied_clauses.1.span",
  "methods.0",
  "types.0",
] as const;
const INERT_AT =
  /\.(?:target_information\.0\.value|attributes\.\d+\.(?:Builtin|Unknown))(?:\.|$)/u;
const INERT_TAGS = [{ Builtin: JUNK }, { Unknown: JUNK }] as const;
const isFreeEdit = ({ node, path }: Located, next: unknown): boolean =>
  INERT_AT.test(`.${Arr.join(path, ".")}`) ||
  Arr.some(INERT_TAGS, (tag) => JSON.stringify(tag) === JSON.stringify(next)) ||
  (path.at(-2) === "target_information" &&
    isObject(next) &&
    next["value"] === JUNK) ||
  (next === "Junk" && endsWithAny(path, CRATE_TEXT)) ||
  (next === null && endsWithAny(path, CRATE_NULLABLE)) ||
  (next === 1_000_000 && typeof node === "number");
const CORRUPT_CRATES = Arr.flatMap(nodesOf(RICH_CRATE), (located) =>
  Arr.filter(
    corruptedAt(RICH_CRATE)(located),
    ({ next }) => !isFreeEdit(located, next)
  )
);
const HIDDEN = 800;
const HIDDEN_BODY = replaceAt(GOOD_BODY, TYPE_AT, ref(HIDDEN));
const SMUGGLED = define({ id: HIDDEN, payload: PAYLOADS.type });
const HOST_CRATE = crateOf({
  names: [],
  functions: [functionOf(5, HIDDEN_BODY)],
});
const hosts = ({ node, path }: Located): ReadonlyArray<unknown> => {
  if (Arr.isArray(node))
    return path.at(-1) === "inputs" || endsWithAny(path, ["generics.types"])
      ? []
      : [replaceAt(HOST_CRATE, path, [SMUGGLED, ...node])];
  if (isObject(node))
    return "Deduplicated" in node
      ? []
      : [
          replaceAt(HOST_CRATE, path, { extra: SMUGGLED, ...node }),
          replaceAt(HOST_CRATE, path, { ...node, extra: SMUGGLED }),
        ];
  return [
    replaceAt(HOST_CRATE, path, SMUGGLED),
    replaceAt(HOST_CRATE, path, { nested: [SMUGGLED] }),
  ];
};
const ARITIES = {
  "level::LevelArena::new": 0,
  "level::LevelArena::len": 1,
  "level::LevelArena::get": 2,
  "level::hash_level": 1,
  "nat::Nat::is_zero": 1,
  "nat::Nat::from_u64": 1,
  "nat::<Nat as Ord>::cmp": 2,
};

it.effect(
  "refuses every malformed or unresolved LLBC body",
  () =>
    Effect.gen(function* () {
      for (const body of [...RICH_BODIES, GOOD_BODY, FLAT_BODY]) {
        accepts(body);
        assert.isTrue(isValid(body));
      }
      for (const body of BAD_BODIES) refuses(body, JSON.stringify(body));
      assert.isAbove(MALFORMED.length, 5000);
      const singleKeyed = Arr.filter(
        MALFORMED,
        ({ path }) => path.at(-1) === "Scalar" || path.at(-1) === "Local"
      );
      assert.isAbove(singleKeyed.length, 20);
      const sweeps = {
        malformed: MALFORMED,
        aliased: ALIASED,
        misfiled: MISFILED,
      } as const;
      const verdict = yield* exhaustive({
        axes: { sweep: ["malformed", "aliased", "misfiled"] },
        prop: ({ sweep }) =>
          Effect.sync(() => {
            assert.isNotEmpty(sweeps[sweep]);
            for (const { body, next, path } of sweeps[sweep])
              assert.isFalse(
                isValid(body),
                `${sweep} ${Arr.join(path, ".")} = ${JSON.stringify(next)}`
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);

const SCOPE_FAULTS = {
  "premature end": { before: `end ${CRATE}`, closing: "" },
  "other namespace": {
    before: `end ${CRATE}\nnamespace other`,
    closing: "end other",
  },
  "nested namespace": {
    before: "namespace inner",
    closing: `end inner\nend ${CRATE}`,
  },
  "dotted namespace": {
    before: `namespace a.b\nend b`,
    closing: `end a\nend ${CRATE}`,
  },
} as const;
const CLOSING_FAULTS = {
  unclosed: "",
  "wrong name": "end other",
  "bare end": "end",
  "extra end": `end ${CRATE}\nend ${CRATE}`,
  "extra bare end": `end ${CRATE}\nend\nend\nend`,
  "partial name": `end inner.${CRATE}`,
  "unmatched section": `section a\nend b\nend ${CRATE}`,
  "section left open": `section a\nend ${CRATE}`,
  "unnamed namespace": `end ${CRATE}\nnamespace`,
  "mutual left open": `mutual\nend ${CRATE}`,
  "mutual after close": `end ${CRATE}\nmutual`,
  "nested mutual after close": `end ${CRATE}\nmutual\nmutual\nend`,
  "section after close": `end ${CRATE}\nsection`,
  "named section after close": `end ${CRATE}\nsection a`,
  "file section after close": `end ${CRATE}\nnoncomputable section`,
  "file section closed": `end ${CRATE}\nend`,
  "file section reopened": `end ${CRATE}\nend\nnoncomputable section`,
} as const;
const ESCAPED_FAULTS = {
  "escaped end": `section extra\nopen «x end extra y»\nend ${CRATE}`,
  "escaped end lines": `section extra\nopen «x\nend extra\ny»\nend ${CRATE}`,
  "dotted escaped end": `section extra\nopen a.«end extra».b\nend ${CRATE}`,
  "opening after escape": `open «x»mutual\nend ${CRATE}`,
  "quote in escape": `open «"»\nmutual\nopen «"»\nend ${CRATE}`,
  "comment in escape": `open «/-»\nmutual\nopen «-/»\nend ${CRATE}`,
  "escaped scope name": `section «a b»\nend «c d»\nend ${CRATE}`,
  "unterminated escape": `open «x\nend ${CRATE}`,
  "quote character": `#check '"'\nmutual\n#check '"'\nend ${CRATE}`,
  "escaped quote character": `#check '\\"'\nmutual\n#check '\\"'\nend ${CRATE}`,
  "raw string": `#check r"\\"\nmutual\n-- "\nend ${CRATE}`,
  "hashed raw string": `#check r#"""#\nmutual\n-- "\nend ${CRATE}`,
} as const;
const FILE_FAULTS = {
  "extra section": `section\nnamespace ${CRATE}`,
  "extra file section": `noncomputable section\nnamespace ${CRATE}`,
  "named section": `section a\nnamespace ${CRATE}`,
  "mutual before": `mutual\nnamespace ${CRATE}`,
  "sections missing": `end\nend\nnamespace ${CRATE}`,
  "one section missing": `end\nnamespace ${CRATE}`,
  "section replaced": `end\nsection\nnamespace ${CRATE}`,
  "section renamed": `end\nnoncomputable section a\nnamespace ${CRATE}`,
  "mutual replaced": `end\nnoncomputable mutual\nnamespace ${CRATE}`,
} as const;
const BALANCED = [
  "section\nend",
  "section a\nend a",
  "section a.b\nend a.b",
  "section a.b\nend b\nend a",
  "mutual\nend",
  "open «end»",
  "open «x end y» a.«mutual».b",
  "section a\nopen «x»end a",
  "#check '\"'",
  '#check r"\\"',
  "#check f'",
  '#check r#""mutual"#',
] as const;
const NESTED_NAMESPACES = [
  "namespace a.b\nend a.b",
  "namespace a.b\nend b\nend a",
  "namespace a\nnamespace b\nend a.b",
] as const;

it.effect(
  "binds every LLBC body to one declared source function",
  () =>
    Effect.gen(function* () {
      assert.deepStrictEqual(
        M.readLlbcInventory({
          llbc: llbcOf({ seeds: SEEDS }),
          sources: SOURCES,
        }),
        { extracted: [...CLAIMED].sort(Str.Order), unexpected: [] }
      );
      assert.isTrue(
        M.evaluateRealizeEvidence({
          evidence: {
            ...GOOD,
            llbc: llbcOf({
              seeds: Arr.map(SEEDS, (seed) => ({
                ...seed,
                body: flatOf(["Return"], localsOf(seed.fn.arity)),
              })),
            }),
          },
        }).ok
      );
      let completed = 0;
      const verdict = yield* checkTape({
        seed: 0x6a_7e33,
        runs: 12,
        gen: (t) => ({
          at: t.int(0, SEEDS.length - 1),
          step: t.int(1, SEEDS.length - 1),
          body: t.int(0, BAD_BODIES.length - 1),
          added: `probe_${String(t.int(1, 9999))}`,
        }),
        prop: (d) =>
          Effect.sync(() => {
            const target = SEEDS[d.at];
            const other = SEEDS[(d.at + d.step) % SEEDS.length];
            assert.isDefined(target);
            assert.isDefined(other);
            const withTarget = (change: Partial<DeclSeed>) =>
              llbcOf({
                seeds: Arr.map(SEEDS, (seed) =>
                  seed === target ? { ...seed, ...change } : seed
                ),
              });
            const broken: ReadonlyArray<Partial<DeclSeed>> = [
              { body: BAD_BODIES[d.body] },
              { body: goodBody(target.fn.arity + 1) },
              { inputs: target.fn.arity + 1 },
              {
                inputs: target.fn.arity + 1,
                body: goodBody(target.fn.arity + 1),
              },
              { broken: true },
              { foreign: true },
              { text: `${target.fn.text} ` },
              { line: 1 },
              { fn: other.fn },
              { path: Str.replace(/\w+$/u, d.added)(target.path) },
            ];
            for (const change of broken) {
              const llbc = withTarget(change);
              failsWith({ llbc }, "unextracted-functions");
              failsWith({ llbc }, "unexpected-extractions");
            }
            for (const change of [
              { body: { Structured: null } },
              { body: goodBody(target.fn.arity + 1) },
              { fn: other.fn },
            ])
              assert.isFalse(
                Arr.contains(
                  M.readLlbcInventory({
                    llbc: withTarget(change),
                    sources: SOURCES,
                  })?.extracted ?? [],
                  target.fn.key
                )
              );
            failsWith(
              {
                llbc: llbcOf({
                  seeds: Arr.filter(SEEDS, (seed) => seed !== target),
                }),
              },
              "unextracted-functions"
            );
            failsWith(
              { llbc: llbcOf({ seeds: [...SEEDS, target] }) },
              "unexpected-extractions"
            );
            failsWith(
              { llbc: llbcOf({ seeds: [...SEEDS, { ...target, id: d.at }] }) },
              "llbc-complete"
            );
            completed += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(completed, 12);
    }),
  60_000
);

it.effect(
  "rejects every structural escape from the pure module contract",
  () =>
    Effect.gen(function* () {
      const clean = M.checkPureModules({ sources: SOURCES });
      assert.deepStrictEqual(failing(clean), []);
      assert.isTrue(clean.ok);
      let completed = 0;
      const verdict = yield* checkTape({
        seed: 0x6a_7e31,
        runs: 20,
        gen: (t) => ({
          module: t.pick(MODULES) ?? "level",
          pure: t.pick(M.PURE_MODULES) ?? "level",
          impure: t.pick(IMPURE) ?? IMPURE[0],
          escape: t.pick(ESCAPES) ?? ESCAPES[0],
          benign: t.pick(BENIGN) ?? BENIGN[0],
          claimed: t.pick(CLAIMED) ?? "level::hash_level",
          method:
            t.pick(["strict", "zero", "default", "is_empty"] as const) ??
            "strict",
          added: `probe_${String(t.int(1, 9999))}`,
          attribute:
            t.pick(["#![no_std]", "#![forbid(unsafe_code)]"] as const) ??
            "#![no_std]",
        }),
        prop: (d) =>
          Effect.sync(() => {
            const failsWith = (
              sources: ReadonlyMap<string, string>,
              check: string,
              contract = CONTRACT
            ) => {
              const report = M.checkPureModules({ sources, contract });
              assert.isFalse(report.ok, check);
              assert.include(failing(report), check);
            };
            const append = (text: string) => (source: string) =>
              `${source}\n${text}\n`;
            assert.isTrue(
              M.checkPureModules({ sources: edit(d.module, append(d.benign)) })
                .ok,
              d.benign
            );
            failsWith(edit(d.module, append(d.impure)), "pure-tokens");
            failsWith(edit(d.module, append(d.escape)), "dependency-closure");
            failsWith(
              new Map(Arr.filter([...SOURCES], ([name]) => name !== d.module)),
              "modules-present"
            );
            failsWith(
              edit(d.module, append("fn broken( {")),
              "modules-present"
            );
            failsWith(
              edit("lib", Str.replace(`mod ${d.module};`, "")),
              "modules-present"
            );
            failsWith(edit("lib", Str.replace(d.attribute, "")), "crate-scope");
            failsWith(
              edit(d.pure, append(`const fn ${d.added}() {}`)),
              "undisclosed-functions"
            );
            failsWith(
              edit(
                d.pure,
                append(`struct Twin;\nimpl Twin { const fn ${d.method}() {} }`)
              ),
              "undisclosed-functions"
            );
            failsWith(
              edit(
                d.pure,
                append(
                  `impl Twin { fn ${d.added}() {} }\nimpl Twin { fn ${d.added}() {} }`
                )
              ),
              "colliding-functions"
            );
            const drop = (names: ReadonlyArray<string>) =>
              Arr.filter(names, (name) => name !== d.claimed);
            failsWith(SOURCES, "undisclosed-functions", {
              ...CONTRACT,
              translated: drop(CONTRACT.translated),
              extractedOnly: drop(CONTRACT.extractedOnly),
            });
            failsWith(SOURCES, "missing-functions", {
              ...CONTRACT,
              extractedOnly: [
                ...CONTRACT.extractedOnly,
                `${d.pure}::Twin::${d.added}`,
              ],
            });
            failsWith(SOURCES, "translated-per-module", {
              ...CONTRACT,
              translated: Arr.filter(
                CONTRACT.translated,
                (name) => !Str.startsWith(`${d.pure}::`)(name)
              ),
            });
            failsWith(SOURCES, "ambiguous-functions", {
              ...CONTRACT,
              extractedOnly: [
                ...CONTRACT.extractedOnly,
                ...CONTRACT.translated,
              ],
            });
            completed += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(completed, 20);
    }),
  60_000
);

it.effect(
  "registers shared identifiers only from checked crate positions",
  () =>
    Effect.gen(function* () {
      assert.isTrue(isHealthy(RICH_CRATE));
      assert.isAbove(CORRUPT_CRATES.length, 15_000);
      assert.strictEqual(statusOf(HIDDEN_BODY), "malformed");
      for (const target_information of [
        [{ key: "target", value: SMUGGLED }],
        [{ key: "target", value: { nested: [ref(ONLY.type)] } }],
      ])
        assert.isUndefined(
          L.readBodies(
            crateOf({ names: [], functions: [], items: { target_information } })
          )
        );
      const legitimate = [
        ...PRELUDE,
        { category: "type", id: HIDDEN, payload: PAYLOADS.type },
      ] as const;
      assert.deepStrictEqual(statusOf(HIDDEN_BODY, { prelude: legitimate }), {
        arity: 0,
      });
      const late = {
        ...typeDeclOf("Normal", { Alias: SMUGGLED }, "None"),
        generics: NO_PARAMS,
      };
      const early = L.readBodies(
        crateOf({
          names: [],
          functions: [functionOf(5, HIDDEN_BODY)],
          items: { type_decls: [late] },
        })
      );
      assert.deepStrictEqual(early?.get(5), { arity: 0 });
      const forward = L.readBodies(
        crateOf({
          names: [],
          functions: [
            functionOf(5, HIDDEN_BODY),
            {
              ...functionOf(6, "Opaque"),
              src: { InherentImpl: { self_ty: SMUGGLED } },
            },
          ],
        })
      );
      assert.strictEqual(forward?.get(5), "malformed");
      const smuggled = Arr.flatMap(nodesOf(HOST_CRATE), hosts);
      assert.isAbove(smuggled.length, 500);
      const verdict = yield* exhaustive({
        axes: { sweep: ["smuggled", "corrupt"] },
        prop: ({ sweep }) =>
          Effect.sync(() => {
            if (sweep === "smuggled")
              for (const crate of smuggled)
                assert.notStrictEqual(
                  typeof L.readBodies(crate)?.get(5),
                  "object",
                  JSON.stringify(crate)
                );
            else
              for (const { body, next, path } of CORRUPT_CRATES)
                assert.isFalse(
                  isHealthy(body),
                  `${Arr.join(path, ".")} = ${JSON.stringify(next)}`
                );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const [fn] = FUNCTIONS;
      assert.isDefined(fn);
      const refusedElsewhere = M.readLlbcInventory({
        llbc: JSON.stringify(
          crateOf({
            names: [],
            functions: [
              {
                ...functionOf(5, { Structured: null }),
                item_meta: metaOf(
                  null,
                  { ...RANGE, file_id: 999 },
                  { is_local: true, has_errors: false }
                ),
              },
            ],
          })
        ),
        sources: SOURCES,
      });
      assert.strictEqual(refusedElsewhere?.unexpected.length, 1);
      for (const [key, arity] of Rec.toEntries(ARITIES))
        assert.deepStrictEqual(
          Arr.map(
            Arr.filter(FUNCTIONS, (each) => each.key === key),
            (each) => each.arity
          ),
          [arity],
          key
        );
    }),
  60_000
);

const indexOf = (text: string, needle: string): number => {
  const hit = Str.indexOf(needle)(text);
  assert.strictEqual(hit._tag, "Some", `${needle} in ${text}`);
  return hit._tag === "Some" ? hit.value : 0;
};

const locateVariant = (
  module: (typeof M.PURE_MODULES)[number],
  enumName: string,
  text: string,
  arity: number
): DeclSeed => {
  const source = SOURCES.get(module) ?? "";
  const lines = Str.split("\n")(source);
  const start = Arr.findFirstIndex(lines, (line) =>
    new RegExp(`\\benum\\s+${enumName}\\b`, "u").test(line)
  );
  const offset = start._tag === "Some" ? start.value : -1;
  assert.isAtLeast(offset, 0, `${module}::${enumName}`);
  const row = Arr.findFirstIndex(
    Arr.drop(lines, offset),
    (line) => Str.trim(line) === `${text},`
  );
  assert.strictEqual(row._tag, "Some", `${module}::${enumName}::${text}`);
  const lineIndex = offset + (row._tag === "Some" ? row.value : 0);
  const lineText = lines[lineIndex] ?? "";
  const col = indexOf(lineText, text);
  const from = [lineIndex + 1, col] as const;
  const to = [lineIndex + 1, col + text.length] as const;
  const tag = Str.split(/[({]/u)(text)[0];
  const key = `${module}::${enumName}::${tag}`;
  const fn: SourceFn = {
    file: `proofseam-kcheck-core/src/${module}.rs`,
    at: `${String(from[0])}:${String(from[1])}-${String(to[0])}:${String(to[1])}`,
    from,
    to,
    key,
    llbcPath: key,
    text,
    arity,
    leanName: undefined,
    leanDoc: undefined,
  };
  return { path: key, fn, src: "AdtConstructor" };
};

const TUPLE_CONSTRUCTORS = [
  locateVariant("level", "Level", "Succ(LevelId)", 1),
  locateVariant("level", "Level", "Max(LevelId, LevelId)", 2),
  locateVariant("level", "Level", "IMax(LevelId, LevelId)", 2),
  locateVariant("level", "Level", "Param(NameId)", 1),
  locateVariant("level", "LeqBound", "Exact(u32)", 1),
  locateVariant("level", "LeqBound", "AtLeast(u32)", 1),
  locateVariant("level", "LeqBound", "Below(u32)", 1),
  locateVariant("level", "PosDep", "One(NameId)", 1),
  locateVariant("level", "PosDep", "Many(Vec<NameId>)", 1),
  locateVariant("policy", "AxiomPolicy", "Custom(BTreeSet<String>)", 1),
  locateVariant("nat", "Repr", "Small(u64)", 1),
  locateVariant("nat", "Repr", "Big(Vec<u64>)", 1),
] as const;

const NON_TUPLE_VARIANTS = [
  locateVariant("level", "Level", "Zero", 0),
  locateVariant("level", "LeqBound", "Impossible", 0),
  locateVariant("level", "PosDep", "None", 0),
  locateVariant("policy", "AxiomPolicy", "Standard", 0),
  locateVariant("policy", "AxiomPolicy", "Strict", 0),
  locateVariant("policy", "PolicyError", "DisallowedAxiom { name: String }", 1),
  locateVariant("nat", "NatError", "EmptyInput", 0),
  locateVariant("nat", "NatError", "InvalidDigit { byte: u8 }", 1),
  locateVariant("nat", "NatError", "LeadingZero", 0),
  locateVariant("nat", "NatOp", "Add", 0),
] as const;

it.effect(
  "accepts only exact pure tuple-enum AdtConstructor entries",
  () =>
    Effect.gen(function* () {
      const readConstructors = (
        extra: ReadonlyArray<DeclSeed>,
        options: {
          readonly sources?: ReadonlyMap<string, string>;
          readonly nameOf?: (name: unknown) => unknown;
        } = {}
      ) =>
        M.readLlbcInventory({
          llbc: llbcOf({ seeds: [...SEEDS, ...extra], ...options }),
          sources: options.sources ?? SOURCES,
        });
      const expected = {
        extracted: [...CLAIMED].sort(Str.Order),
        unexpected: [],
      };
      assert.deepStrictEqual(readConstructors(TUPLE_CONSTRUCTORS), expected);
      assert.isTrue(
        M.evaluateRealizeEvidence({
          evidence: {
            ...GOOD,
            llbc: llbcOf({ seeds: [...SEEDS, ...TUPLE_CONSTRUCTORS] }),
          },
        }).ok
      );
      const verdict = yield* exhaustive({
        axes: {
          seed: TUPLE_CONSTRUCTORS,
          fault: [
            "normal-src",
            "wrong-span",
            "wrong-text",
            "wrong-arity",
            "wrong-body-arity",
            "malformed-body",
            "duplicate",
            "foreign",
            "broken",
            "forged-ident",
            "empty-ident",
            "non-enum-path",
          ],
        },
        prop: ({ fault, seed }) =>
          Effect.sync(() => {
            const make = () => {
              if (fault === "normal-src")
                return readConstructors([{ ...seed, src: "Normal" }]);
              if (fault === "wrong-span")
                return readConstructors([{ ...seed, line: 1 }]);
              if (fault === "wrong-text")
                return readConstructors([
                  { ...seed, text: `${seed.fn.text} ` },
                ]);
              if (fault === "wrong-arity")
                return readConstructors([
                  {
                    ...seed,
                    inputs: seed.fn.arity + 1,
                    body: goodBody(seed.fn.arity + 1),
                  },
                ]);
              if (fault === "wrong-body-arity")
                return readConstructors([
                  { ...seed, body: goodBody(seed.fn.arity + 1) },
                ]);
              if (fault === "malformed-body")
                return readConstructors([
                  { ...seed, body: { Structured: null } },
                ]);
              if (fault === "duplicate") return readConstructors([seed, seed]);
              if (fault === "foreign")
                return readConstructors([{ ...seed, foreign: true }]);
              if (fault === "broken")
                return readConstructors([{ ...seed, broken: true }]);
              if (fault === "non-enum-path")
                return readConstructors([
                  { ...seed, path: `${seed.fn.key}_Fake` },
                ]);
              const forged =
                fault === "forged-ident"
                  ? Arr.join(Arr.takeRight(Str.split("::")(seed.path), 2), "::")
                  : "";
              const [moduleName] = Str.split("::")(seed.path);
              return readConstructors(
                [
                  {
                    ...seed,
                    path: `${moduleName}::${fault === "forged-ident" ? "Forged" : "Empty"}`,
                  },
                ],
                {
                  nameOf: (name) => {
                    if (
                      isObject(name) &&
                      Arr.isArray(name["Value"]) &&
                      isObject(name["Value"][1])
                    ) {
                      const elem = name["Value"][1]["elem"];
                      if (
                        isObject(elem) &&
                        Arr.isArray(elem["Ident"]) &&
                        (elem["Ident"][0] === "Forged" ||
                          elem["Ident"][0] === "Empty")
                      )
                        return replaceAt(name, ["Value", "1", "elem"], {
                          Ident: [forged, 0],
                        });
                    }
                    return name;
                  },
                }
              );
            };
            const inv = make();
            assert.isDefined(inv, `${seed.path} ${fault}`);
            assert.deepStrictEqual(
              inv.extracted,
              expected.extracted,
              `${seed.path} ${fault}`
            );
            assert.strictEqual(
              inv.unexpected.length,
              1,
              `${seed.path} ${fault}: ${JSON.stringify(inv.unexpected)}`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const nonTupleVerdict = yield* exhaustive({
        axes: { seed: NON_TUPLE_VARIANTS },
        prop: ({ seed }) =>
          Effect.sync(() => {
            const inv = readConstructors([seed]);
            assert.isDefined(inv, seed.path);
            assert.deepStrictEqual(inv.extracted, expected.extracted);
            assert.strictEqual(
              inv.unexpected.length,
              1,
              `${seed.path}: ${JSON.stringify(inv.unexpected)}`
            );
          }),
      });
      assert.strictEqual(
        nonTupleVerdict._tag,
        "Passed",
        JSON.stringify(nonTupleVerdict)
      );
      const realFn = SEEDS[0];
      assert.isDefined(realFn);
      const asConstructor = M.readLlbcInventory({
        llbc: llbcOf({
          seeds: Arr.map(SEEDS, (seed) =>
            seed === realFn ? { ...seed, src: "AdtConstructor" } : seed
          ),
        }),
        sources: SOURCES,
      });
      assert.isDefined(asConstructor);
      assert.isFalse(Arr.contains(asConstructor.extracted, realFn.fn.key));
      assert.strictEqual(asConstructor.unexpected.length, 1);
      const uncontracted = M.readLlbcInventory({
        llbc: llbcOf({
          seeds: [
            ...SEEDS,
            {
              ...TUPLE_CONSTRUCTORS[0],
              path: "level::uncontracted_probe",
              src: "Normal",
            },
          ],
        }),
        sources: SOURCES,
      });
      assert.isDefined(uncontracted);
      assert.strictEqual(uncontracted.unexpected.length, 1);
      const emptySources = edit(
        "level",
        (source) => `${source}\nenum EmptyTuple { Unit(), }\n`
      );
      const emptyLines = Str.split("\n")(emptySources.get("level") ?? "");
      const emptyRow = Arr.findFirstIndex(emptyLines, (line) =>
        Str.includes("Unit()")(line)
      );
      assert.strictEqual(emptyRow._tag, "Some");
      const eLine = emptyRow._tag === "Some" ? emptyRow.value : 0;
      const eCol = indexOf(emptyLines[eLine] ?? "", "Unit()");
      const emptyTupleInv = readConstructors(
        [
          {
            path: "level::EmptyTuple::Unit",
            src: "AdtConstructor",
            fn: {
              ...TUPLE_CONSTRUCTORS[0].fn,
              key: "level::EmptyTuple::Unit",
              llbcPath: "level::EmptyTuple::Unit",
              text: "Unit()",
              arity: 0,
              from: [eLine + 1, eCol],
              to: [eLine + 1, eCol + 6],
              at: `${String(eLine + 1)}:${String(eCol)}-${String(eLine + 1)}:${String(eCol + 6)}`,
            },
          },
        ],
        { sources: emptySources }
      );
      assert.isDefined(emptyTupleInv);
      assert.strictEqual(emptyTupleInv.unexpected.length, 1);
      const brokenSources = edit(
        "level",
        (source) => `${source}\nenum Broken { Ok(u32), Oops( }\n`
      );
      const brokenLines = Str.split("\n")(brokenSources.get("level") ?? "");
      const brokenRow = Arr.findFirstIndex(brokenLines, (line) =>
        Str.includes("Ok(u32)")(line)
      );
      assert.strictEqual(brokenRow._tag, "Some");
      const bLine = brokenRow._tag === "Some" ? brokenRow.value : 0;
      const bCol = indexOf(brokenLines[bLine] ?? "", "Ok(u32)");
      const brokenSeed: DeclSeed = {
        path: "level::Broken::Ok",
        src: "AdtConstructor",
        fn: {
          ...TUPLE_CONSTRUCTORS[0].fn,
          key: "level::Broken::Ok",
          llbcPath: "level::Broken::Ok",
          text: "Ok(u32)",
          arity: 1,
          from: [bLine + 1, bCol],
          to: [bLine + 1, bCol + 7],
          at: `${String(bLine + 1)}:${String(bCol)}-${String(bLine + 1)}:${String(bCol + 7)}`,
        },
      };
      const brokenInv = readConstructors([brokenSeed], {
        sources: brokenSources,
      });
      assert.isDefined(brokenInv);
      assert.include(
        brokenInv.unexpected,
        `${CRATE}::level::Broken::Ok at proofseam-kcheck-core/src/level.rs:${brokenSeed.fn.at}`
      );
      assert.deepStrictEqual(
        Arr.filter(brokenInv.extracted, Str.startsWith("level::")),
        []
      );
    }),
  60_000
);
