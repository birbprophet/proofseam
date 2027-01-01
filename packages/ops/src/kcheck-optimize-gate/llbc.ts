import * as Arr from "effect/Array";
import * as Rec from "effect/Record";

type Category =
  | "span"
  | "type"
  | "constant"
  | "trait"
  | "header"
  | "name"
  | "size"
  | "inhabited";
type BodyStatus = "absent" | "malformed" | { readonly arity: number };
type Bodies = ReadonlyMap<number, BodyStatus>;

interface Scope {
  readonly shared: Readonly<Record<Category, Set<number>>>;
  readonly bodies: Map<number, BodyStatus>;
  readonly locals: number;
  readonly blocks: number;
  readonly loops: number;
}
type Shape = (value: unknown, scope: Scope) => boolean;
type Fields = Readonly<Record<string, Shape>>;

type JsonVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonVal>
  | { readonly [key: string]: JsonVal };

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

const attributes = record({
  attributes: list(
    variant({ DocComment: text, Builtin: inert, Unknown: inert })
  ),
  inline: nullable(word("Hint", "Never", "Always")),
  rename: nullable(text),
  public: flag,
  exported: flag,
});
const itemMeta = record({
  name: sharedOf("name"),
  span: plainSpan,
  source_text: nullable(text),
  attr_info: attributes,
  is_local: flag,
  started_from: flag,
  is_extern: flag,
  opacity: word("Transparent", "Foreign", "Opaque", "Invisible"),
  lang_item: nullable(text),
  diagnostic_item: nullable(text),
  has_errors: flag,
});
const signature = record({
  is_unsafe: flag,
  abi: word("Rust", "RustCall"),
  is_variadic: flag,
  inputs: list(type),
  output: type,
});
const offset = record({
  guarantee: nullable(
    variant({
      AtOffset: size,
      GuaranteedAlignment: size,
      ReprCField: either(word("Tag"), variant({ Field: index })),
    })
  ),
  chosen: nullable(index),
});
const integerType = variant({ Signed: signedType, Unsigned: unsignedType });
const discriminator: Shape = either(
  word("Invalid"),
  variant({
    Known: index,
    Branch: record({
      offset,
      int_ty: integerType,
      children: list(
        tuple(
          record({ start: integerValue, end: integerValue }),
          lazy(() => discriminator)
        )
      ),
      fallback: lazy(() => discriminator),
    }),
  })
);
const sizeChoice = record({
  chosen: nullable(size),
  guarantee: nullable(size),
});
const layouts = keyed(
  text,
  record({
    size: sizeChoice,
    align: sizeChoice,
    discriminator: nullable(discriminator),
    inhabited,
    variant_layouts: list(
      nullable(
        record({
          field_offsets: list(offset),
          inhabited,
          tagger: list(tuple(index, integerValue)),
        })
      )
    ),
    union_chunks: nullable(list(tuple(index, index))),
    repr: record({
      repr_algo: word("Rust", "C", "Simd"),
      align_modif: nullable(variant({ Align: index, Pack: index })),
      transparent: flag,
      explicit_discr_type: nullable(integerType),
    }),
  })
);
const fieldsOf = list(
  record({
    span: plainSpan,
    attr_info: attributes,
    name: text,
    is_positional: flag,
    ty: type,
  })
);
const dynPredicate = record({ binder: binder(type) });
const boundImpl = regionBinder(declaration);
const typeDecl = record({
  def_id: index,
  item_meta: itemMeta,
  generics: params,
  src: either(
    word("Normal"),
    variant({
      Closure: record({
        info: record({
          kind: word("Fn", "FnMut", "FnOnce"),
          closure_body: declaration,
          fn_once_impl: boundImpl,
          fn_mut_impl: nullable(boundImpl),
          fn_impl: nullable(boundImpl),
          signature: regionBinder(signature),
        }),
      }),
      VTable: record({
        dyn_predicate: dynPredicate,
        field_map: list(
          either(
            word("Size", "Align", "Drop"),
            variant({ Method: tuple(index, list(index)), SuperTrait: index })
          )
        ),
        supertrait_map: list(nullable(index)),
      }),
      Builtin: word("Tuple", "Box", "Str"),
    })
  ),
  kind: either(
    word("Opaque"),
    variant({
      Struct: fieldsOf,
      Union: fieldsOf,
      Alias: type,
      Enum: list(
        record({
          id: index,
          span: plainSpan,
          attr_info: attributes,
          name: text,
          fields: fieldsOf,
          discriminant: integerValue,
        })
      ),
    })
  ),
  layout: layouts,
  monomorphic_layouts: keyed(generics, layouts),
  ptr_metadata: either(
    word("None", "Length"),
    variant({ VTable: typeDeclaration, InheritFrom: type })
  ),
  marker_traits: nullable(
    record({
      is_sized: flag,
      is_send: flag,
      is_sync: flag,
      is_freeze: flag,
      is_unpin: flag,
    })
  ),
});
const defaulted = record({ trait_ref: declaration, item_id: index });
const implemented = record({
  impl_ref: declaration,
  trait_ref: declaration,
  item_id: index,
  reuses_default: flag,
});
const funDecl: Shape = (value, scope) =>
  record({
    def_id: (id) => isIndex(id) && !scope.bodies.has(id),
    item_meta: itemMeta,
    generics: params,
    signature,
    src: either(
      word("Normal", "AdtConstructor", "VTableShim"),
      variant({
        InherentImpl: record({ self_ty: type }),
        TraitDefault: defaulted,
        TraitImpl: implemented,
        GlobalInitializer: declaration,
      })
    ),
    body: (content) => {
      if (!isObject(value)) return false;
      scope.bodies.set(Number(value["def_id"]), bodyStatus(content, scope));
      return true;
    },
  })(value, scope);
const globalDecl = record({
  def_id: index,
  item_meta: itemMeta,
  generics: params,
  ty: type,
  size: sizeChoice,
  align: sizeChoice,
  ptr_metadata: constant,
  src: either(
    word("Normal"),
    variant({
      TraitDefault: defaulted,
      TraitImpl: implemented,
      VTableInstance: record({
        self_ty: type,
        dyn_ty: dynPredicate,
        trait_ref: declaration,
        impl_ref: nullable(declaration),
      }),
    })
  ),
  global_kind: either(
    word("NamedConst", "AnonConst", "VTable"),
    variant({
      Static: record({ is_mut: flag, is_safe: flag, is_thread_local: flag }),
    })
  ),
  value: constant,
});
const assocType = record({ value: type, implied_trait_refs: list(polyTrait) });
const bound = (inner: Shape): Shape => list(nullable(binder(inner)));
const traitDecl = record({
  def_id: index,
  item_meta: itemMeta,
  src: word("Normal", "TraitAlias"),
  is_unsafe: flag,
  is_auto: flag,
  impl_restriction: either(
    word("Unrestricted"),
    variant({ Restricted: sharedOf("name") })
  ),
  generics: params,
  implied_clauses: list(traitParam),
  consts: list(
    nullable(
      record({
        name: text,
        attr_info: attributes,
        ty: type,
        default: nullable(declaration),
      })
    )
  ),
  types: bound(
    record({
      name: text,
      attr_info: attributes,
      default: nullable(assocType),
      implied_clauses: list(traitParam),
    })
  ),
  methods: bound(
    record({
      name: text,
      item_meta: itemMeta,
      signature,
      default: nullable(declaration),
    })
  ),
  vtable: nullable(typeDeclaration),
});
const traitImpl = record({
  def_id: index,
  item_meta: itemMeta,
  src: word("Normal", "TraitAlias", "Builtin"),
  impl_trait: declaration,
  is_negative: flag,
  is_unsafe: flag,
  generics: params,
  implied_trait_refs: list(polyTrait),
  consts: list(nullable(declaration)),
  types: bound(assocType),
  methods: bound(declaration),
  vtable: either(
    word("NotDynCompatible", "Lazy"),
    variant({ VTable: declaration })
  ),
});
const itemId = variant({
  Type: index,
  TraitDecl: index,
  TraitImpl: index,
  Fun: index,
  Global: index,
});
const group = variant({ NonRec: index, Rec: list(index) });
const mixedGroup = variant({ NonRec: itemId, Rec: list(itemId) });
const crate = record({
  charon_version: text,
  has_errors: flag,
  translated: record({
    crate_name: text,
    preset: word("Aeneas"),
    target_information: keyed(text, inert),
    runtime_checks: record({
      ub_checks: flag,
      overflow_checks: flag,
      contract_checks: flag,
    }),
    files: list(
      record({
        id: index,
        name: variant({ Virtual: text, Local: text, NotReal: text }),
        crate_name: text,
        contents: nullable(text),
      })
    ),
    item_names: keyed(itemId, sharedOf("name")),
    assoc_item_names: list(
      nullable(
        record({
          types: list(nullable(text)),
          methods: list(nullable(text)),
          consts: list(nullable(text)),
        })
      )
    ),
    short_names: keyed(itemId, sharedOf("name")),
    type_decls: list(nullable(typeDecl)),
    fun_decls: list(nullable(funDecl)),
    global_decls: list(nullable(globalDecl)),
    trait_decls: list(nullable(traitDecl)),
    trait_impls: list(nullable(traitImpl)),
    entry_point: nullable(declaration),
    ordered_decls: list(
      variant({
        Type: group,
        Fun: group,
        Global: group,
        TraitDecl: group,
        TraitImpl: group,
        Mixed: mixedGroup,
      })
    ),
  }),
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
