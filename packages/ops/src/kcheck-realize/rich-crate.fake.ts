import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import * as L from "../kcheck-optimize-gate/llbc.ts";
import * as M from "../kcheck-optimize-gate/realize.ts";
import {
  corruptedAt,
  FREE_TEXT,
  FUNCTIONS,
  isObject,
  JUNK,
  kcheckCoreOps,
  type Located,
  NULLABLE,
  SOURCES,
} from "./core.fake.ts";
import {
  binderOf,
  bound,
  CONSTANT,
  DECLARATION,
  define,
  GENERICS,
  GOOD_BODY,
  NO_PARAMS,
  ONLY,
  PARAMS,
  PAYLOADS,
  PRELUDE,
  RANGE,
  ref,
  ROOT_NAME,
  TRAIT,
  TYPE,
  TYPE_AT,
  TYPE_DECLARATION,
} from "./llbc-body.fake.ts";
import {
  ATTRIBUTES,
  crateOf,
  llbcCrateOps,
  META,
  signatureOf,
} from "./llbc-crate.fake.ts";

const { functionOf, metaOf, statusOf } = llbcCrateOps;

const { endsWithAny, nodesOf, replaceAt } = kcheckCoreOps;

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

export const testSharedIdPositions = () =>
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
  });
