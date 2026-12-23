import * as Arr from "effect/Array";

const CATEGORIES = [
  "span",
  "type",
  "constant",
  "trait",
  "header",
  "name",
] as const;
type Category = (typeof CATEGORIES)[number];
export type SharedIds = Readonly<Record<Category, ReadonlySet<number>>>;

interface Scope {
  readonly shared: SharedIds;
  readonly locals: number;
  readonly blocks: number;
  readonly loops: number;
}
type Shape = (value: unknown, scope: Scope) => boolean;
type Fields = Readonly<Record<string, Shape>>;

const isObject = (value: unknown): value is Readonly<Record<string, unknown>> =>
  typeof value === "object" && value !== null && !Array.isArray(value);
const isIndex = (value: unknown): value is number =>
  Number.isSafeInteger(value) && Number(value) >= 0;

const index: Shape = isIndex;
const text: Shape = (value) => typeof value === "string";
const flag: Shape = (value) => typeof value === "boolean";
const nothing: Shape = (value) => value === null;
const digits =
  (pattern: RegExp): Shape =>
  (value) =>
    typeof value === "string" && pattern.test(value);
const below =
  (limit: "locals" | "blocks" | "loops"): Shape =>
  (value, scope) =>
    isIndex(value) && value < scope[limit];
const word =
  (...words: ReadonlyArray<string>): Shape =>
  (value) =>
    typeof value === "string" && words.includes(value);
const either =
  (...shapes: ReadonlyArray<Shape>): Shape =>
  (value, scope) =>
    Arr.some(shapes, (shape) => shape(value, scope));
const nullable = (shape: Shape): Shape => either(nothing, shape);
const list =
  (shape: Shape): Shape =>
  (value, scope) =>
    Array.isArray(value) && Arr.every(value, (item) => shape(item, scope));
const filled =
  (shape: Shape): Shape =>
  (value, scope) =>
    Array.isArray(value) && value.length > 0 && list(shape)(value, scope);
const tuple =
  (...shapes: ReadonlyArray<Shape>): Shape =>
  (value, scope) =>
    Array.isArray(value) &&
    value.length === shapes.length &&
    Arr.every(shapes, (shape, at) => shape(value[at], scope));
const record =
  (fields: Fields): Shape =>
  (value, scope) =>
    isObject(value) &&
    Object.keys(value).length === Object.keys(fields).length &&
    Arr.every(
      Object.entries(fields),
      ([name, shape]) => Object.hasOwn(value, name) && shape(value[name], scope)
    );
const variant =
  (cases: Fields): Shape =>
  (value, scope) => {
    if (!isObject(value)) return false;
    const [tag, ...extra] = Object.keys(value);
    if (tag === undefined || extra.length > 0) return false;
    const shape = Object.hasOwn(cases, tag) ? cases[tag] : undefined;
    return shape !== undefined && shape(value[tag], scope);
  };
const lazy =
  (get: () => Shape): Shape =>
  (value, scope) =>
    get()(value, scope);
const registered =
  (category: Category): Shape =>
  (value, { shared }) =>
    isIndex(value) && shared[category].has(value);
const sharedOf = (category: Category): Shape =>
  variant({
    Deduplicated: registered(category),
    Value: tuple(
      registered(category),
      lazy(() => PAYLOADS[category])
    ),
  });

const span = sharedOf("span");
const type = sharedOf("type");
const constant = sharedOf("constant");
const traitRef = sharedOf("trait");

const point = record({ line: index, col: index });
const range = record({ file_id: index, beg: point, end: point });
const spanPayload = record({
  data: range,
  generated_from_span: nullable(range),
});

const variable = variant({ Bound: tuple(index, index), Free: index });
const region = either(
  word("Static", "Erased"),
  variant({ Body: index, Var: variable, Llo: type })
);
const variance = word(
  "Covariant",
  "Invariant",
  "Contravariant",
  "Bivariant",
  "Unknown"
);
const regionParam = record({
  index,
  name: nullable(text),
  variance,
  mutability: word("Mutable", "Shared", "Unknown"),
  late_bound: flag,
});
const outlives = tuple(region, region);
const regionBinder = (inner: Shape): Shape =>
  record({
    regions: list(regionParam),
    outlives: list(lazy(() => regionBinder(outlives))),
    skip_binder: inner,
  });
const regionArgs = record({ regions: list(region) });
const polyTrait = regionBinder(traitRef);
const generics = record({
  regions: list(region),
  types: list(type),
  const_generics: list(constant),
  trait_refs: list(polyTrait),
});
const declaration = record({ id: index, generics });
const typeDeclaration = record({
  id: index,
  generics,
  builtin: nullable(word("Tuple", "Box", "Str")),
});
const functionPointer = record({
  kind: variant({ Fun: index, Trait: tuple(traitRef, index) }),
  generics,
});

const typeParam = record({
  index,
  name: text,
  variance,
});
const traitParam = record({
  clause_id: index,
  span: nullable(span),
  origin: either(
    word(
      "WhereClauseOnFn",
      "WhereClauseOnType",
      "WhereClauseOnImpl",
      "TraitSelf",
      "WhereClauseOnTrait",
      "Dyn"
    ),
    variant({ TraitItem: index })
  ),
  trait_: regionBinder(declaration),
});
const binder = (inner: Shape): Shape =>
  record({
    params: record({
      regions: list(regionParam),
      types: list(typeParam),
      const_generics: list(record({ index, name: text, ty: type })),
      trait_clauses: list(traitParam),
      outlives: list(regionBinder(outlives)),
      trait_type_constraints: list(
        regionBinder(record({ trait_ref: traitRef, type_id: index, ty: type }))
      ),
    }),
    skip_binder: inner,
    kind: either(
      word("InherentImplBlock", "TraitImplBlock", "Dyn", "Other"),
      variant({
        TraitType: tuple(index, index),
        TraitMethod: tuple(index, index),
      })
    ),
  });

const signedType = word("Isize", "I8", "I16", "I32", "I64", "I128");
const unsignedType = word("Usize", "U8", "U16", "U32", "U64", "U128");
const scalarType = either(
  word("Bool", "Char"),
  variant({
    Integer: variant({ Signed: signedType, Unsigned: unsignedType }),
    Float: word("F16", "F32", "F64", "F128"),
  })
);
const mutability = word("Mut", "Shared");
const typePayload = either(
  word("Never"),
  variant({
    Scalar: scalarType,
    Array: tuple(type, constant, nullable(traitRef)),
    Slice: tuple(type, nullable(traitRef)),
    Adt: typeDeclaration,
    Ref: tuple(region, type, mutability),
    RawPtr: tuple(type, mutability),
    FnDef: regionBinder(functionPointer),
    DynTrait: record({ binder: binder(type) }),
    TypeVar: variable,
    TraitType: tuple(traitRef, index, generics),
  })
);

const traitPayload = record({
  kind: either(
    word("SelfId", "Dyn"),
    variant({
      TraitImpl: declaration,
      Clause: tuple(variable, regionArgs),
      ParentClause: tuple(traitRef, index, regionArgs),
      BuiltinOrAuto: record({
        builtin_data: word(
          "Auto",
          "Sized",
          "MetaSized",
          "PointeeSized",
          "Copy",
          "Clone",
          "Tuple",
          "Transmute",
          "Unsize",
          "Pointee",
          "DiscriminantKind",
          "Fn",
          "FnMut",
          "FnOnce",
          "FnAddr",
          "FnPtr",
          "NoopDestruct",
          "UntrackedDestruct",
          "RemovedAdtClause"
        ),
        parent_trait_refs: list(polyTrait),
        types: list(
          nullable(record({ value: type, implied_trait_refs: list(polyTrait) }))
        ),
        vtable: nullable(declaration),
      }),
    })
  ),
  trait_decl_ref: declaration,
});

const unsizing = variant({
  Length: constant,
  VTable: tuple(polyTrait, constant),
});
const globalPlace = record({
  kind: variant({ Global: variant({ Global: declaration }) }),
  ty: type,
});
const constantPayload = record({
  kind: variant({
    Bool: flag,
    Integer: variant({
      Signed: tuple(signedType, digits(/^-?\d+$/u)),
      Unsigned: tuple(unsignedType, digits(/^\d+$/u)),
    }),
    Adt: tuple(nullable(index), list(constant)),
    Ref: tuple(globalPlace, nullable(unsizing)),
    Str: text,
    FnDef: functionPointer,
    Var: variable,
    Discriminant: tuple(typeDeclaration, index),
  }),
  ty: type,
});

const namePayload = record({
  parent: nullable(sharedOf("name")),
  elem: variant({
    Ident: tuple(text, index),
    Impl: variant({
      Ty: binder(type),
      Trait: record({
        impl_id: index,
        impl_trait: sharedOf("header"),
        is_negative: flag,
      }),
    }),
    Builtin: tuple(
      either(
        word("VTable", "PromotedConst", "DropGlue", "Closure", "Str"),
        variant({ Tuple: index })
      ),
      index
    ),
  }),
});
const PAYLOADS: Readonly<Record<Category, Shape>> = {
  span: spanPayload,
  type: typePayload,
  constant: constantPayload,
  trait: traitPayload,
  header: binder(declaration),
  name: namePayload,
};

const local = below("locals");
const place: Shape = record({
  kind: variant({
    Local: local,
    Global: declaration,
    Projection: tuple(
      lazy(() => place),
      either(
        word("Deref", "PtrMetadata"),
        variant({
          Field: tuple(nullable(index), index),
          Index: record({ offset: lazy(() => operand), from_end: flag }),
        })
      )
    ),
  }),
  ty: type,
});
const operand: Shape = variant({
  Copy: tuple(place, traitRef),
  Move: place,
  Read: place,
  Const: constant,
});
const overflow = word("Panic", "UB", "Wrap");
const rvalue = variant({
  Use: tuple(operand, word("Yes", "No")),
  Ref: record({
    place,
    kind: word("Shared", "Mut", "TwoPhaseMut", "Shallow", "UniqueImmutable"),
    ptr_metadata: operand,
  }),
  BinaryOp: tuple(
    either(
      word(
        "BitXor",
        "BitAnd",
        "BitOr",
        "Eq",
        "Lt",
        "Le",
        "Ne",
        "Ge",
        "Gt",
        "Cmp"
      ),
      variant({
        Add: overflow,
        Sub: overflow,
        Mul: overflow,
        Div: overflow,
        Rem: overflow,
        Shl: overflow,
        Shr: overflow,
      })
    ),
    operand,
    operand
  ),
  UnaryOp: tuple(
    either(
      word("Not"),
      variant({
        Neg: overflow,
        Cast: variant({
          Scalar: scalarType,
          Unsize: tuple(type, unsizing, list(index)),
        }),
      })
    ),
    operand
  ),
  Discriminant: place,
  Aggregate: tuple(
    variant({
      Adt: tuple(typeDeclaration, nullable(index), nullable(index)),
      Array: tuple(type, constant, nullable(traitRef)),
    }),
    list(operand)
  ),
});
const constraint = record({
  place,
  ty: type,
  variance,
});
const call = record({
  func: variant({ Regular: functionPointer }),
  args: list(operand),
  safety: word("Inherit", "Safe", "Unsafe"),
});
const dropped = {
  place,
  fn_ptr: functionPointer,
  kind: word("Precise", "Conditional"),
};
const plain = {
  StorageLive: local,
  StorageDead: local,
  Assign: tuple(place, rvalue),
  Borrowck: variant({ FakeRead: place, SetOutlives: outlives }),
  PlaceMention: place,
};
const leaving = word("Return", "UnwindResume", "UndefinedBehavior");
const unwinding = tuple(word("Abi", "InCleanup"), declaration);
const switching = (branch: Shape): Shape => {
  const shape = record({
    data: record({
      scrutinee: variant({ Value: operand, Discriminant: place }),
      branches: list(tuple(constant, index)),
      fallback: nullable(index),
    }),
    branches: filled(branch),
  });
  return (value, scope) => shape(value, scope) && resolvesBranches(value);
};
const isSwitch = (
  value: unknown
): value is {
  readonly data: {
    readonly branches: ReadonlyArray<readonly [unknown, number]>;
    readonly fallback: number | null;
  };
  readonly branches: ReadonlyArray<unknown>;
} => isObject(value) && isObject(value["data"]);
const resolvesBranches = (value: unknown): boolean => {
  if (!isSwitch(value)) return false;
  const { branches, fallback } = value.data;
  return (
    Arr.every(branches, ([, target]) => target < value.branches.length) &&
    (fallback === null || fallback < value.branches.length)
  );
};

const commented = { span, comments_before: list(text) };
const block: Shape = record({
  span,
  id: index,
  statements: list(lazy(() => statement)),
});
const statement = record({
  ...commented,
  id: index,
  kind: either(
    leaving,
    variant({
      ...plain,
      UnwindTerminate: unwinding,
      Call: record({ call, dest: place, on_unwind: block }),
      Drop: record({ ...dropped, on_unwind: block }),
      Switch: switching(block),
      Loop: (value, scope) =>
        block(value, { ...scope, loops: scope.loops + 1 }),
      Break: below("loops"),
      Continue: below("loops"),
    })
  ),
});
const target = below("blocks");
const flatBlock = record({
  statements: list(record({ ...commented, kind: variant(plain) })),
  terminator: record({
    ...commented,
    kind: either(
      leaving,
      variant({
        UnwindTerminate: unwinding,
        Goto: record({ target }),
        Call: record({ call, dest: place, target, on_unwind: target }),
        Drop: record({ ...dropped, target, on_unwind: target }),
        Switch: switching(target),
      })
    ),
  }),
  kind: word("Regular", "Cleanup", "Terminate"),
});
const bodyOf = (contents: Shape): Shape =>
  record({
    span,
    bound_body_regions: index,
    locals: record({
      arg_count: index,
      locals: filled(
        record({
          index: local,
          name: nullable(text),
          span,
          ty: type,
          mutable: flag,
          borrowck_constraints: list(constraint),
          drop_flag_for: nullable(place),
        })
      ),
    }),
    body: contents,
    comments: list(tuple(index, list(text))),
  });
const body = variant({
  Structured: bodyOf(
    record({ span, id: index, statements: filled(statement) })
  ),
  Unstructured: bodyOf(filled(flatBlock)),
});

const EMPTY = { locals: 0, blocks: 0, loops: 0 };
const lengthAt = (value: unknown, path: ReadonlyArray<string>): number => {
  const found = Arr.reduce(path, value, (node, key) =>
    isObject(node) && Object.hasOwn(node, key) ? node[key] : undefined
  );
  return Array.isArray(found) ? found.length : 0;
};
const isNumbered = (value: unknown, position: number): boolean =>
  isObject(value) && value["index"] === position;

export const isBodyOfArity = (input: {
  readonly body: unknown;
  readonly arity: number;
  readonly shared: SharedIds;
}): boolean => {
  const { arity, body: value, shared } = input;
  if (!isObject(value)) return false;
  const inner = value["Structured"] ?? value["Unstructured"];
  if (!isObject(inner) || !isObject(inner["locals"])) return false;
  const { arg_count: args, locals } = inner["locals"];
  const count = lengthAt(inner, ["locals", "locals"]);
  return (
    body(value, {
      ...EMPTY,
      shared,
      locals: count,
      blocks: lengthAt(inner, ["body"]),
    }) &&
    Array.isArray(locals) &&
    Arr.every(locals, isNumbered) &&
    args === arity &&
    count > arity
  );
};

export const isName = (input: {
  readonly name: unknown;
  readonly shared: SharedIds;
}): boolean => sharedOf("name")(input.name, { ...EMPTY, shared: input.shared });

const isDefinition = (
  value: Readonly<Record<string, unknown>>
): value is { readonly Value: readonly [number, unknown] } =>
  Object.keys(value).length === 1 &&
  Array.isArray(value["Value"]) &&
  value["Value"].length === 2 &&
  isIndex(value["Value"][0]);

export const collectSharedIds = (root: unknown): SharedIds | undefined => {
  const shared: Record<Category, Set<number>> = {
    span: new Set(),
    type: new Set(),
    constant: new Set(),
    trait: new Set(),
    header: new Set(),
    name: new Set(),
  };
  const scope: Scope = { shared, ...EMPTY };
  const repeats: Array<number> = [];
  const register = (value: Readonly<Record<string, unknown>>): void => {
    if (!isDefinition(value)) return;
    const [id, payload] = value.Value;
    for (const category of CATEGORIES)
      if (PAYLOADS[category](payload, scope)) {
        if (shared[category].has(id)) repeats.push(id);
        shared[category].add(id);
      }
  };
  const walk = (value: unknown): void => {
    if (typeof value !== "object" || value === null) return;
    for (const child of Object.values(value)) walk(child);
    if (isObject(value)) register(value);
  };
  walk(root);
  return repeats.length > 0 ? undefined : shared;
};
