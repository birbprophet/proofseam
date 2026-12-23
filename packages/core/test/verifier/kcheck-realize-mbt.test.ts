import { fileURLToPath } from "node:url";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import * as B from "../../scripts/kcheck-optimize-gate/boundaries.ts";
import * as L from "../../scripts/kcheck-optimize-gate/llbc.ts";
import * as M from "../../scripts/kcheck-optimize-gate/realize.ts";

const ROOT = fileURLToPath(new URL("../../../../", import.meta.url));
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
const PRELUDE: ReadonlyArray<unknown> = [
  { Value: [COMMON, PAYLOADS.type] },
  { Value: [ONLY.type, "Never"] },
  { Value: [ONLY.span, PAYLOADS.span] },
  { Value: [ONLY.constant, PAYLOADS.constant] },
  { Value: [ONLY.trait, PAYLOADS.trait] },
  { Value: [ONLY.header, PAYLOADS.header] },
  ...Arr.map(
    [PAYLOADS.span, PAYLOADS.constant, PAYLOADS.trait, PAYLOADS.header],
    (payload) => ({ Value: [COMMON, payload] })
  ),
];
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
const LOCALS = { arg_count: 0, locals: [LOCAL] };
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
const flatOf = (terminators: ReadonlyArray<unknown>) => ({
  Unstructured: bodyWith(
    LOCALS,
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
const BAD_ARITY = replaceAt(GOOD_BODY, ["Structured", "locals"], {
  arg_count: 1,
  locals: [LOCAL, localOf(1)],
});
interface DeclSeed {
  readonly path: string;
  readonly fn: SourceFn;
  readonly body?: unknown;
  readonly text?: string;
  readonly line?: number;
  readonly broken?: boolean;
  readonly foreign?: boolean;
  readonly id?: number;
}
const seedOf = (fn: SourceFn): DeclSeed => ({ path: fn.llbcPath, fn });
const SEEDS = Arr.map(FUNCTIONS, seedOf);
const FILES = Arr.dedupe(Arr.map(FUNCTIONS, (fn) => fn.file));
const llbcOf = (input: {
  readonly seeds: ReadonlyArray<DeclSeed>;
  readonly prelude?: ReadonlyArray<unknown>;
  readonly nameOf?: (name: unknown) => unknown;
  readonly crate?: string;
  readonly hasErrors?: boolean;
}) => {
  const share = makeSharedName();
  const nameOf = input.nameOf ?? ((name: unknown) => name);
  return JSON.stringify({
    has_errors: input.hasErrors ?? false,
    translated: {
      crate_name: input.crate ?? CRATE,
      type_decls: input.prelude ?? PRELUDE,
      files: Arr.map(FILES, (Local, id) => ({ id, name: { Local } })),
      item_names: Arr.map(input.seeds, ({ path }, id) => {
        const parts = Str.split("::")(`${CRATE}::${path}`);
        return {
          key: { Fun: id },
          value: nameOf(share(parts)),
        };
      }),
      fun_decls: [
        null,
        ...Arr.map(input.seeds, (seed, id) => ({
          def_id: seed.id ?? id,
          item_meta: {
            is_local: seed.foreign !== true,
            has_errors: seed.broken === true,
            source_text: seed.text ?? seed.fn.text,
            span: {
              Untagged: {
                data: {
                  file_id: FILES.indexOf(seed.fn.file),
                  beg: {
                    line: seed.fn.from[0] + (seed.line ?? 0),
                    col: seed.fn.from[1],
                  },
                  end: { line: seed.fn.to[0], col: seed.fn.to[1] },
                },
              },
            },
          },
          signature: { inputs: [] },
          body: "body" in seed ? seed.body : GOOD_BODY,
        })),
      ],
    },
  });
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
              seeds: Arr.map(SEEDS, (seed) => ({ ...seed, body: FLAT_BODY })),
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
              { body: BAD_ARITY },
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
              { body: BAD_ARITY },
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

const readOne = (
  body: unknown,
  options: {
    readonly prelude?: ReadonlyArray<unknown>;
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
  prelude: ReadonlyArray<unknown> = PRELUDE
): void => {
  const { inventory, key } = readOne(body, { prelude });
  assert.deepStrictEqual(
    inventory,
    { extracted: [key], unexpected: [] },
    JSON.stringify(body)
  );
};
const refuses = (
  body: unknown,
  shown: string,
  prelude: ReadonlyArray<unknown> = PRELUDE
): void => {
  const { inventory } = readOne(body, { prelude });
  assert.deepStrictEqual(inventory?.extracted, [], shown);
  assert.strictEqual(inventory?.unexpected.length, 1, shown);
};

const isValid = (body: unknown): boolean => {
  const shared = L.collectSharedIds([PRELUDE, body]);
  assert.isDefined(shared);
  return L.isBodyOfArity({ body, arity: 0, shared });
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

const redefined = (id: number, payload: unknown): ReadonlyArray<unknown> =>
  Arr.map(PRELUDE, (node) =>
    isInline(node) && node.Value[0] === id ? { Value: [id, payload] } : node
  );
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
        refuses(GOOD_BODY, JSON.stringify(payload), prelude);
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
              prelude: [...PRELUDE, { Value: [id, PAYLOADS[category]] }],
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
] as const;
const NESTED_NAMESPACES = [
  "namespace a.b\nend a.b",
  "namespace a.b\nend b\nend a",
  "namespace a\nnamespace b\nend a.b",
] as const;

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

it.effect(
  "verifies only when tools, structure, and extraction all hold",
  () =>
    Effect.gen(function* () {
      const report = (ok: boolean): M.RealizeReport => ({
        ok,
        checks: [{ name: "probe", ok, detail: "probe" }],
      });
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
