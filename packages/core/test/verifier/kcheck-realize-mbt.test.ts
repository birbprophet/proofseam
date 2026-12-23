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
              `${d.pure}::impl::${d.added}`,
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

const partOf = (part: string) =>
  part === "impl" ? { Impl: { Ty: 0 } } : { Ident: [part, 0] };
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
const llbcOf = (input: {
  readonly names: ReadonlyArray<string>;
  readonly shared?: boolean;
  readonly crate?: string;
  readonly hasErrors?: boolean;
  readonly opaque?: string;
  readonly broken?: string;
}) => {
  const share = makeSharedName();
  const nameOf = (name: string) => {
    const parts = Str.split("::")(`${CRATE}::${name}`);
    return input.shared === true ? share(parts) : Arr.map(parts, partOf);
  };
  return JSON.stringify({
    has_errors: input.hasErrors ?? false,
    translated: {
      crate_name: input.crate ?? CRATE,
      item_names: Arr.map(input.names, (name, id) => ({
        key: { Fun: id },
        value: nameOf(name),
      })),
      fun_decls: [
        null,
        ...Arr.map(input.names, (name, id) => ({
          def_id: id,
          item_meta: { has_errors: name === input.broken },
          body: name === input.opaque ? "Opaque" : { Structured: {} },
        })),
      ],
    },
  });
};
const leanItem = (kind: "def" | "axiom", path: string) =>
  `/-- [${Str.replaceAll("::impl::", "::{x::{y}}::")(path)}]:\n    Source: 'a.rs', lines 1:0-2:1 -/\n@[rust_fun "{[@T]}::f"]\n${kind} item : Nat\n`;
const leanOf = (
  defs: ReadonlyArray<string>,
  axioms: ReadonlyArray<string>
): string =>
  Arr.join(
    [
      ...Arr.map(axioms, (name) => leanItem("axiom", name)),
      ...Arr.map(defs, (name) => leanItem("def", `${CRATE}::${name}`)),
    ],
    "\n"
  );

it.effect("accepts only complete, axiom-disclosed extraction evidence", () =>
  Effect.gen(function* () {
    const good: M.RealizeEvidence = {
      charonCode: 0,
      aeneasCode: 0,
      leanCode: 0,
      llbc: llbcOf({ names: CLAIMED }),
      lean: leanOf(CONTRACT.translated, CONTRACT.externalAxioms),
    };
    assert.deepStrictEqual(
      failing(M.evaluateRealizeEvidence({ evidence: good })),
      []
    );
    assert.deepStrictEqual(
      M.extractedFunctions(llbcOf({ names: CLAIMED, shared: true })),
      M.extractedFunctions(good.llbc)
    );
    assert.isFalse(
      M.evaluateRealizeEvidence({
        evidence: good,
        contract: { ...CONTRACT, translated: [] },
      }).ok
    );
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e32,
      runs: 20,
      gen: (t) => ({
        claimed: t.pick(CLAIMED) ?? "level::hash_level",
        translated: t.pick(CONTRACT.translated) ?? "level::hash_level",
        step:
          t.pick(["charonCode", "aeneasCode", "leanCode"] as const) ??
          "charonCode",
        code: t.pick([1, 2, 101, 124, -1] as const) ?? 1,
        escape: t.pick(["sorry", "admit", "native_decide"] as const) ?? "sorry",
        shared: t.int(0, 1) === 1,
        axiom: `core::probe::fn_${String(t.int(1, 9999))}`,
      }),
      prop: (d) =>
        Effect.sync(() => {
          const failsWith = (
            change: Partial<M.RealizeEvidence>,
            check: string
          ) => {
            const report = M.evaluateRealizeEvidence({
              evidence: { ...good, ...change },
            });
            assert.isFalse(report.ok, check);
            assert.include(failing(report), check);
          };
          const step = {
            charonCode: "charon-extraction",
            aeneasCode: "aeneas-translation",
            leanCode: "lean-kernel",
          } as const;
          failsWith({ [d.step]: d.code }, step[d.step]);
          failsWith({ llbc: "" }, "llbc-complete");
          failsWith(
            { llbc: llbcOf({ names: CLAIMED, hasErrors: true }) },
            "llbc-complete"
          );
          failsWith(
            { llbc: llbcOf({ names: CLAIMED, crate: "other" }) },
            "llbc-complete"
          );
          for (const llbc of [
            llbcOf({
              names: Arr.filter(CLAIMED, (name) => name !== d.claimed),
              shared: d.shared,
            }),
            llbcOf({ names: CLAIMED, opaque: d.claimed, shared: d.shared }),
            llbcOf({ names: CLAIMED, broken: d.claimed, shared: d.shared }),
          ])
            failsWith({ llbc }, "unextracted-functions");
          const kept = Arr.filter(
            CONTRACT.translated,
            (name) => name !== d.translated
          );
          failsWith(
            { lean: leanOf(kept, CONTRACT.externalAxioms) },
            "untranslated-functions"
          );
          const opaque = leanOf(kept, [
            ...CONTRACT.externalAxioms,
            `${CRATE}::${d.translated}`,
          ]);
          failsWith({ lean: opaque }, "untranslated-functions");
          failsWith({ lean: opaque }, "undisclosed-axioms");
          for (const extra of [
            leanItem("axiom", d.axiom),
            "axiom undocumented : False",
            `theorem gap : False := by ${d.escape}`,
          ])
            failsWith({ lean: `${good.lean}\n${extra}` }, "undisclosed-axioms");
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(completed, 20);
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
