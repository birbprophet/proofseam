import * as Arr from "effect/Array";

export const partOf = (part: string) => {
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
export const makeSharedName = () => {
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
export const RANGE = {
  file_id: 0,
  beg: { line: 1, col: 0 },
  end: { line: 2, col: 1 },
};
export const COMMON = 2;
export const ONLY = {
  span: 70,
  type: 90,
  constant: 30,
  trait: 40,
  header: 50,
  name: 1,
} as const;
export const ref = (id: number) => ({ Deduplicated: id });
const SPAN = ref(ONLY.span);
export const TYPE = ref(ONLY.type);
export const CONSTANT = ref(ONLY.constant);
export const TRAIT = ref(ONLY.trait);
const NO_GENERICS = {
  regions: [],
  types: [],
  const_generics: [],
  trait_refs: [],
};
export const DECLARATION = { id: 0, generics: NO_GENERICS };
const EMPTY_BINDER = { regions: [], outlives: [] };
export const NO_PARAMS = {
  regions: [],
  types: [],
  const_generics: [],
  trait_clauses: [],
  outlives: [],
  trait_type_constraints: [],
};
export const PAYLOADS = {
  span: { data: RANGE, generated_from_span: null },
  type: { Scalar: "Bool" },
  constant: { kind: { Bool: true }, ty: TYPE },
  trait: { kind: "SelfId", trait_decl_ref: DECLARATION },
  header: { params: NO_PARAMS, skip_binder: DECLARATION, kind: "Dyn" },
} as const;
export interface Definition {
  readonly category: keyof typeof PAYLOADS;
  readonly id: number;
  readonly payload: unknown;
}
export const PRELUDE: ReadonlyArray<Definition> = [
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
export const define = ({
  id,
  payload,
}: Pick<Definition, "id" | "payload">) => ({
  Value: [id, payload],
});
export const ROOT_NAME = 600;
const nameNode = (id: number, elem: unknown) =>
  define({ id, payload: { parent: null, elem } });
export const preludeNames = (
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
export const bound = (inner: unknown) => ({
  regions: [REGION_PARAM],
  outlives: [OUTLIVES],
  skip_binder: inner,
});
export const GENERICS = {
  regions: ["Erased", { Body: 0 }, { Var: { Bound: [0, 0] } }],
  types: [TYPE],
  const_generics: [CONSTANT],
  trait_refs: [bound(TRAIT)],
};
export const TYPE_DECLARATION = { id: 1, generics: GENERICS, builtin: "Tuple" };
const POINTER = { kind: { Fun: 1 }, generics: GENERICS };
const METHOD = { kind: { Trait: [TRAIT, 0] }, generics: NO_GENERICS };
export const PARAMS = {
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
export const binderOf = (kind: unknown) => ({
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
export const PLACE = { kind: { Local: 0 }, ty: TYPE };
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
export const LOCAL = localOf(0);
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
export const block = (kinds: ReadonlyArray<unknown>) => ({
  id: 0,
  span: SPAN,
  statements: Arr.map(kinds, statement),
});
export const MOVE = { Move: PLACE };
export const use = (operand: unknown) => ({ Use: [operand, "Yes"] });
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
export const SWITCH = {
  scrutinee: { Value: MOVE },
  branches: [[CONSTANT, 0]],
  fallback: 1,
};
const LEAVE = { UnwindTerminate: ["Abi", DECLARATION] };
export const localsOf = (arity: number) => ({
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
export const GOOD_BODY = structuredOf(["Return"]);
export const FLAT_BODY = flatOf(["Return"]);
export const RICH_BODIES = [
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
export const SPAN_AT = ["Structured", "span"];
export const TYPE_AT = ["Structured", "locals", "locals", "0", "ty"];
export const LOCAL_AT = ["Structured", "locals", "locals", "0", "index"];

export const llbcBodyOps = { flatOf, structuredOf };
