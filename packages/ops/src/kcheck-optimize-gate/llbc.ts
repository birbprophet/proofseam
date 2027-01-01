import * as Arr from "effect/Array";
import * as Rec from "effect/Record";

import {
  buildCrateShape,
  type Bodies,
  type BodyStatus,
  type Category,
  type Fields,
  type JsonVal,
  type Scope,
  type Shape,
} from "./llbc-decls.ts";

const isObject = (value: unknown): value is Readonly<Record<string, JsonVal>> =>
  typeof value === "object" && value !== null && !Arr.isArray(value);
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
    Arr.isArray(value) && Arr.every(value, (item) => shape(item, scope));
const filled =
  (shape: Shape): Shape =>
  (value, scope) =>
    Arr.isArray(value) && value.length > 0 && list(shape)(value, scope);
const tuple =
  (...shapes: ReadonlyArray<Shape>): Shape =>
  (value, scope) =>
    Arr.isArray(value) &&
    value.length === shapes.length &&
    Arr.every(shapes, (shape, at) => shape(value[at], scope));
const record =
  (fields: Fields): Shape =>
  (value, scope) =>
    isObject(value) &&
    Rec.keys(value).length === Rec.keys(fields).length &&
    Arr.every(Rec.toEntries(value), ([name, child]) => {
      const shape = Rec.has(fields, name) ? fields[name] : undefined;
      return shape !== undefined && shape(child, scope);
    });
const variant =
  (cases: Fields): Shape =>
  (value, scope) => {
    if (!isObject(value)) return false;
    const [tag, ...extra] = Rec.keys(value);
    if (tag === undefined || extra.length > 0) return false;
    const shape = Rec.has(cases, tag) ? cases[tag] : undefined;
    return shape !== undefined && shape(value[tag], scope);
  };
const lazy =
  (get: () => Shape): Shape =>
  (value, scope) =>
    get()(value, scope);
const keyed = (key: Shape, value: Shape): Shape => list(record({ key, value }));
const inert = (value: unknown): boolean =>
  Arr.isArray(value)
    ? Arr.every(value, inert)
    : !isObject(value) ||
      (!Rec.has(value, "Value") &&
        !Rec.has(value, "Deduplicated") &&
        Arr.every(Rec.values(value), inert));
const sharedOf = (category: Category): Shape =>
  variant({
    Deduplicated: (value, { shared }) =>
      isIndex(value) && shared[category].has(value),
    Value: (value, scope) => {
      if (!tuple(index, PAYLOADS[category])(value, scope)) return false;
      const id = Arr.isArray(value) ? Number(value[0]) : -1;
      if (scope.shared[category].has(id)) return false;
      scope.shared[category].add(id);
      return true;
    },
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
const plainSpan = variant({ Untagged: spanPayload });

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
const params = record({
  regions: list(regionParam),
  types: list(typeParam),
  const_generics: list(record({ index, name: text, ty: type })),
  trait_clauses: list(traitParam),
  outlives: list(regionBinder(outlives)),
  trait_type_constraints: list(
    regionBinder(record({ trait_ref: traitRef, type_id: index, ty: type }))
  ),
});
const binder = (inner: Shape): Shape =>
  record({
    params,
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
const integerValue = variant({
  Signed: tuple(signedType, digits(/^-?\d+$/u)),
  Unsigned: tuple(unsignedType, digits(/^\d+$/u)),
});
const constantPayload = record({
  kind: variant({
    Bool: flag,
    Integer: integerValue,
    Adt: tuple(nullable(index), list(constant)),
    Ref: tuple(globalPlace, nullable(unsizing)),
    Str: text,
    FnDef: functionPointer,
    Var: variable,
    Discriminant: tuple(typeDeclaration, index),
    SizeOf: type,
    AlignOf: type,
    OffsetOf: tuple(typeDeclaration, nullable(index), index),
    Call: tuple(functionPointer, list(constant)),
    Opaque: text,
  }),
  ty: type,
});

const size = sharedOf("size");
const sizePayload = variant({
  Constant: constant,
  FromMetadata: word("DynSize", "DynAlign", "SliceLength"),
  Max: list(size),
  Min: list(size),
  Plus: tuple(size, size),
  Scale: tuple(size, constant),
  AtLeast: size,
  AlignTo: record({ base: size, target_align: size }),
  IfInhabited: record({ ty: type, then_size: size, else_size: size }),
});
const inhabited = sharedOf("inhabited");
const inhabitedPayload = either(
  word("True", "False"),
  variant({
    ConstIsZero: constant,
    GenericType: type,
    And: list(inhabited),
    Or: list(inhabited),
  })
);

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
  size: sizePayload,
  inhabited: inhabitedPayload,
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
const lengthOf = (value: unknown): number =>
  Arr.isArray(value) ? value.length : 0;
const isNumbered = (value: unknown, position: number): boolean =>
  isObject(value) && value["index"] === position;
const localTable: Shape = (value, scope) =>
  record({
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
  })(value, scope) &&
  isObject(value) &&
  Arr.isArray(value["locals"]) &&
  Arr.every(value["locals"], isNumbered) &&
  Number(value["arg_count"]) < value["locals"].length;
const bodyOf =
  (contents: Shape): Shape =>
  (value, scope) => {
    if (!isObject(value) || !isObject(value["locals"])) return false;
    return record({
      span,
      bound_body_regions: index,
      locals: localTable,
      body: contents,
      comments: list(tuple(index, list(text))),
    })(value, {
      ...scope,
      locals: lengthOf(value["locals"]["locals"]),
      blocks: lengthOf(value["body"]),
      loops: 0,
    });
  };
const body = variant({
  Structured: bodyOf(
    record({ span, id: index, statements: filled(statement) })
  ),
  Unstructured: bodyOf(filled(flatBlock)),
});
const absentBody = either(
  word("Opaque", "Missing"),
  variant({
    Intrinsic: record({
      name: text,
      arg_names: list(nullable(text)),
      fallback: nullable(declaration),
      fallback_is_spec: flag,
    }),
  })
);
const arityOf = (value: unknown): number => {
  const [inner] = isObject(value) ? Rec.values(value) : [];
  return isObject(inner) && isObject(inner["locals"])
    ? Number(inner["locals"]["arg_count"])
    : -1;
};
const bodyStatus = (value: unknown, scope: Scope): BodyStatus => {
  if (body(value, scope)) return { arity: arityOf(value) };
  return absentBody(value, scope) ? "absent" : "malformed";
};

const crate = buildCrateShape({
  isObject,
  isIndex,
  index,
  text,
  flag,
  word,
  either,
  nullable,
  list,
  tuple,
  record,
  variant,
  lazy,
  keyed,
  inert,
  sharedOf,
  plainSpan,
  type,
  constant,
  size,
  inhabited,
  signedType,
  unsignedType,
  integerValue,
  polyTrait,
  generics,
  declaration,
  typeDeclaration,
  traitParam,
  params,
  binder,
  regionBinder,
  bodyStatus,
});

export const readBodies = (root: unknown): Bodies | undefined => {
  const bodies = new Map<number, BodyStatus>();
  const scope: Scope = {
    shared: {
      span: new Set(),
      type: new Set(),
      constant: new Set(),
      trait: new Set(),
      header: new Set(),
      name: new Set(),
      size: new Set(),
      inhabited: new Set(),
    },
    bodies,
    locals: 0,
    blocks: 0,
    loops: 0,
  };
  return crate(root, scope) ? bodies : undefined;
};
