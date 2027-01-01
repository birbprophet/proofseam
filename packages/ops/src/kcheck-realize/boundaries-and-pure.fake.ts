import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import * as B from "../kcheck-optimize-gate/boundaries.ts";
import * as M from "../kcheck-optimize-gate/realize.ts";
import {
  CLAIMED,
  CONTRACT,
  failing,
  kcheckCoreOps,
  MODULES,
  SOURCES,
} from "./core.fake.ts";

const { edit } = kcheckCoreOps;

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

export const testToolsStructureExtraction = () =>
  Effect.gen(function* () {
    const report = (ok: boolean): M.RealizeReport => ({
      ok,
      checks: [{ name: "probe", ok, detail: "probe" }],
    });
    const toolsVerdict = yield* exhaustive({
      axes: {
        hasCharon: [true, false],
        hasAeneas: [true, false],
        hasLeanPath: [true, false],
      },
      prop: ({ hasCharon, hasAeneas, hasLeanPath }) =>
        Effect.sync(() => {
          const tools = B.evaluateRealizeStatus({
            charonPath: hasCharon ? "/opt/bin/charon" : undefined,
            aeneasPath: hasAeneas ? "/opt/bin/aeneas" : undefined,
            leanPaths: hasLeanPath ? ["/opt/lean"] : [],
          });
          assert.isFalse(tools.ok);
          assert.strictEqual(
            tools.status,
            hasCharon && hasAeneas && hasLeanPath ? "unverified" : "unavailable"
          );
        }),
    });
    assert.strictEqual(
      toolsVerdict._tag,
      "Passed",
      JSON.stringify(toolsVerdict)
    );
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
  });

export const testPureModuleContract = () =>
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
    for (const sub of ["leq", "max_only"] as const) {
      const key = `level/${sub}`;
      const failsSub = (
        sources: ReadonlyMap<string, string>,
        check: string
      ) => {
        const report = M.checkPureModules({ sources, contract: CONTRACT });
        assert.isFalse(report.ok, `${key}: ${check}`);
        assert.include(failing(report), check, key);
      };
      failsSub(
        new Map(Arr.filter([...SOURCES], ([name]) => name !== key)),
        "modules-present"
      );
      failsSub(
        edit(key, (src) => `${src}\nfn broken( {\n`),
        "modules-present"
      );
      failsSub(
        edit("level", Str.replace(`mod ${sub};`, "")),
        "modules-present"
      );
      failsSub(
        edit(key, (src) => `${src}\nmod rogue;\n`),
        "modules-present"
      );
      failsSub(
        edit(key, (src) => `${src}\nuse super::Level;\n`),
        "pure-tokens"
      );
      failsSub(
        edit(key, (src) => `${src}\nuse crate::check::KernelError;\n`),
        "dependency-closure"
      );
      failsSub(
        edit(key, (src) => `${src}\nconst fn probe_sub() {}\n`),
        "undisclosed-functions"
      );
    }
    const extraMod = M.checkPureModules({
      sources: edit("level", (src) => `${src}\nmod rogue;\n`),
      contract: CONTRACT,
    });
    assert.isFalse(extraMod.ok);
    assert.include(failing(extraMod), "modules-present");
  });
