import { fileURLToPath } from "node:url";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import * as B from "../../scripts/kcheck-optimize-gate/boundaries.ts";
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

it.effect("rejects every structural escape from the pure module contract", () =>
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
          failsWith(edit(d.module, append("fn broken( {")), "modules-present");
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
            extractedOnly: [...CONTRACT.extractedOnly, ...CONTRACT.translated],
          });
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(completed, 20);
  })
);

type SourceFn = (typeof FUNCTIONS)[number];
const partOf = (part: string) => {
  if (part === "{type}") return { Impl: { Ty: 0 } };
  return part === "{trait}" ? { Impl: { Trait: 0 } } : { Ident: [part, 0] };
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
const GOOD_BODY = {
  Structured: {
    locals: { arg_count: 0, locals: [{ index: 0 }] },
    body: { span: { Deduplicated: 0 }, statements: [{ id: 0 }] },
  },
};
const FLAT_BODY = {
  Unstructured: {
    locals: { arg_count: 0, locals: [{ index: 0 }] },
    body: [{ statements: [] }],
  },
};
const BAD_BODIES: ReadonlyArray<unknown> = [
  null,
  "Opaque",
  {},
  { Structured: null },
  { Structured: {} },
  { Structured: "body" },
  { Unstructured: null },
  { Unstructured: { ...FLAT_BODY.Unstructured, body: [] } },
  { Structured: { ...GOOD_BODY.Structured, body: null } },
  {
    Structured: {
      ...GOOD_BODY.Structured,
      body: { span: {}, statements: [] },
    },
  },
  {
    Structured: {
      ...GOOD_BODY.Structured,
      locals: { arg_count: 0, locals: [] },
    },
  },
];
const BAD_ARITY = {
  Structured: {
    ...GOOD_BODY.Structured,
    locals: { arg_count: 1, locals: [{ index: 0 }, { index: 1 }] },
  },
};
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
  readonly shared?: boolean;
  readonly crate?: string;
  readonly hasErrors?: boolean;
}) => {
  const share = makeSharedName();
  return JSON.stringify({
    has_errors: input.hasErrors ?? false,
    translated: {
      crate_name: input.crate ?? CRATE,
      files: Arr.map(FILES, (Local, id) => ({ id, name: { Local } })),
      item_names: Arr.map(input.seeds, ({ path }, id) => {
        const parts = Str.split("::")(`${CRATE}::${path}`);
        return {
          key: { Fun: id },
          value: input.shared === true ? share(parts) : Arr.map(parts, partOf),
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
  namespace = `namespace ${CRATE}`
): string =>
  Arr.join(
    [`-- def generated\n/- axiom note /- nested -/ -/\n${namespace}\n`].concat(
      Arr.map(seeds, leanItem)
    ),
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

it.effect("binds every LLBC body to one declared source function", () =>
  Effect.gen(function* () {
    for (const shared of [true, false])
      assert.deepStrictEqual(
        M.readLlbcInventory({
          llbc: llbcOf({ seeds: SEEDS, shared }),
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
        shared: t.int(0, 1) === 1,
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
              shared: d.shared,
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
  })
);

it.effect("reconciles Lean declarations with the contract both ways", () =>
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
        escape: t.pick(["sorry", "admit", "native_decide"] as const) ?? "sorry",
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
            CONTRACT.translated[(d.at + d.step) % CONTRACT.translated.length] ??
              ""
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
          failsWith({ lean: extra(leanSeed(key)) }, "unexpected-translations");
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
  })
);

it.effect("verifies only when tools, structure, and extraction all hold", () =>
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
              extracted === "absent" ? undefined : report(extracted === "good"),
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
  })
);
