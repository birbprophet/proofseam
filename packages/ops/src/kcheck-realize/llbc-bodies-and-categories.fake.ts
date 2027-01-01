import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import * as M from "../kcheck-optimize-gate/realize.ts";
import {
  CLAIMED,
  corruptedAt,
  isObject,
  isRef,
  JUNK,
  kcheckCoreOps,
  type Path,
  SOURCES,
} from "./core.fake.ts";
import {
  block,
  COMMON,
  CONSTANT,
  type Definition,
  FLAT_BODY,
  GOOD_BODY,
  llbcBodyOps,
  LOCAL,
  LOCAL_AT,
  localsOf,
  MOVE,
  ONLY,
  partOf,
  PAYLOADS,
  PLACE,
  PRELUDE,
  ref,
  RICH_BODIES,
  SPAN_AT,
  SWITCH,
  TYPE,
  TYPE_AT,
  use,
} from "./llbc-body.fake.ts";
import {
  type DeclSeed,
  fileModuleOf,
  GOOD,
  goodBody,
  isValid,
  llbcCrateOps,
  llbcOf,
  SEEDS,
} from "./llbc-crate.fake.ts";

const { accepts, failsWith, readOne, refuses } = llbcCrateOps;

const { flatOf, structuredOf } = llbcBodyOps;

const { edit, endsWithAny, nodesOf, replaceAt } = kcheckCoreOps;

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

export const testSharedIdCategories = () =>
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
  });

export const testMalformedBodies = () =>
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
  });

const SUBMODULE_SEEDS = Arr.filter(SEEDS, (seed) =>
  Str.includes("::")(fileModuleOf(seed.fn.file))
);

const verifySubmoduleLlbcPaths = () =>
  Effect.gen(function* () {
    assert.isAbove(SUBMODULE_SEEDS.length, 0);
    const subModules = Arr.dedupe(
      Arr.map(SUBMODULE_SEEDS, (seed) => fileModuleOf(seed.fn.file))
    );
    assert.include(subModules, "level::leq");
    assert.include(subModules, "level::max_only");
    const realVerdict = yield* exhaustive({
      axes: {
        seed: SUBMODULE_SEEDS,
        fault: ["parent-module", "wrong-submodule", "wrong-kind"],
      },
      prop: ({ fault, seed }) =>
        Effect.sync(() => {
          const itemModule = fileModuleOf(seed.fn.file);
          const otherModule =
            itemModule === "level::leq" ? "level::max_only" : "level::leq";
          const badPath = {
            "parent-module": Str.replace(
              `${itemModule}::`,
              "level::"
            )(seed.path),
            "wrong-submodule": Str.replace(
              `${itemModule}::`,
              `${otherModule}::`
            )(seed.path),
            "wrong-kind": Str.replace("::{type}::", "::{trait}::")(seed.path),
          }[fault];
          assert.notStrictEqual(badPath, seed.path, `${seed.path} ${fault}`);
          const llbc = llbcOf({
            seeds: Arr.map(SEEDS, (each) =>
              each === seed ? { ...each, path: badPath } : each
            ),
          });
          failsWith({ llbc }, "unextracted-functions");
          failsWith({ llbc }, "unexpected-extractions");
          const inv = M.readLlbcInventory({ llbc, sources: SOURCES });
          assert.isDefined(inv);
          assert.isFalse(Arr.contains(inv.extracted, seed.fn.key));
          assert.strictEqual(inv.unexpected.length, 1);
        }),
    });
    assert.strictEqual(realVerdict._tag, "Passed", JSON.stringify(realVerdict));
    const synthVerdict = yield* exhaustive({
      axes: {
        sub: ["leq", "max_only"],
        kind: ["trait", "free"],
      },
      prop: ({ kind, sub }) =>
        Effect.sync(() => {
          const snippet =
            kind === "trait"
              ? "\nstruct SubTraitProbe;\nimpl Default for SubTraitProbe { fn default() -> Self { SubTraitProbe } }\n"
              : "\nconst fn sub_free_probe() {}\n";
          const expectedKey =
            kind === "trait"
              ? "level::<SubTraitProbe as Default>::default"
              : `level::${sub}::sub_free_probe`;
          const goodPath =
            kind === "trait"
              ? `level::${sub}::{trait}::default`
              : `level::${sub}::sub_free_probe`;
          const parentPath =
            kind === "trait"
              ? "level::{trait}::default"
              : "level::sub_free_probe";
          const sources = edit(`level/${sub}`, (src) => `${src}${snippet}`);
          const [added] = Arr.filter(
            M.sourceFunctions(sources),
            (fn) => fn.key === expectedKey
          );
          assert.isDefined(added, expectedKey);
          const accepted = M.readLlbcInventory({
            llbc: llbcOf({
              seeds: [...SEEDS, { path: goodPath, fn: added }],
            }),
            sources,
          });
          assert.isDefined(accepted);
          assert.isTrue(Arr.contains(accepted.extracted, expectedKey));
          assert.deepStrictEqual(accepted.unexpected, []);
          const rejected = M.readLlbcInventory({
            llbc: llbcOf({
              seeds: [...SEEDS, { path: parentPath, fn: added }],
            }),
            sources,
          });
          assert.isDefined(rejected);
          assert.isFalse(Arr.contains(rejected.extracted, expectedKey));
          assert.strictEqual(rejected.unexpected.length, 1);
        }),
    });
    assert.strictEqual(
      synthVerdict._tag,
      "Passed",
      JSON.stringify(synthVerdict)
    );
  });

export const testBindBodiesToSources = () =>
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
    yield* verifySubmoduleLlbcPaths();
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
  });
