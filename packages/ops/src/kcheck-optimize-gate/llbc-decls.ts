export type Category =
  | "span"
  | "type"
  | "constant"
  | "trait"
  | "header"
  | "name"
  | "size"
  | "inhabited";

export type BodyStatus = "absent" | "malformed" | { readonly arity: number };
export type Bodies = ReadonlyMap<number, BodyStatus>;

export interface Scope {
  readonly shared: Readonly<Record<Category, Set<number>>>;
  readonly bodies: Map<number, BodyStatus>;
  readonly locals: number;
  readonly blocks: number;
  readonly loops: number;
}

export type Shape = (value: unknown, scope: Scope) => boolean;
export type Fields = Readonly<Record<string, Shape>>;

export type JsonVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonVal>
  | { readonly [key: string]: JsonVal };

interface CrateShapeDeps {
  readonly isObject: (
    value: unknown
  ) => value is Readonly<Record<string, JsonVal>>;
  readonly isIndex: (value: unknown) => value is number;
  readonly index: Shape;
  readonly text: Shape;
  readonly flag: Shape;
  readonly word: (...words: ReadonlyArray<string>) => Shape;
  readonly either: (...shapes: ReadonlyArray<Shape>) => Shape;
  readonly nullable: (shape: Shape) => Shape;
  readonly list: (shape: Shape) => Shape;
  readonly tuple: (...shapes: ReadonlyArray<Shape>) => Shape;
  readonly record: (fields: Fields) => Shape;
  readonly variant: (cases: Fields) => Shape;
  readonly lazy: (get: () => Shape) => Shape;
  readonly keyed: (key: Shape, value: Shape) => Shape;
  readonly inert: Shape;
  readonly sharedOf: (category: Category) => Shape;
  readonly plainSpan: Shape;
  readonly type: Shape;
  readonly constant: Shape;
  readonly size: Shape;
  readonly inhabited: Shape;
  readonly signedType: Shape;
  readonly unsignedType: Shape;
  readonly integerValue: Shape;
  readonly polyTrait: Shape;
  readonly generics: Shape;
  readonly declaration: Shape;
  readonly typeDeclaration: Shape;
  readonly traitParam: Shape;
  readonly params: Shape;
  readonly binder: (inner: Shape) => Shape;
  readonly regionBinder: (inner: Shape) => Shape;
  readonly bodyStatus: (value: unknown, scope: Scope) => BodyStatus;
}

export const buildCrateShape = (d: CrateShapeDeps): Shape => {
  const {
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
  } = d;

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
  const assocType = record({
    value: type,
    implied_trait_refs: list(polyTrait),
  });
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
  return record({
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
};
