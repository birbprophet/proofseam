import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import * as M from "../kcheck-optimize-gate/realize.ts";
import { CONTRACT, CRATE, failing, LEAN_NAMES } from "./core.fake.ts";
import {
  GOOD,
  LEAN_SEEDS,
  leanItem,
  type LeanSeed,
  leanSeed,
  llbcCrateOps,
  llbcOf,
  SEEDS,
} from "./llbc-crate.fake.ts";

const { failsWith, leanOf, plainSeed } = llbcCrateOps;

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
const ESCAPED_FAULTS = {
  "escaped end": `section extra\nopen «x end extra y»\nend ${CRATE}`,
  "escaped end lines": `section extra\nopen «x\nend extra\ny»\nend ${CRATE}`,
  "dotted escaped end": `section extra\nopen a.«end extra».b\nend ${CRATE}`,
  "opening after escape": `open «x»mutual\nend ${CRATE}`,
  "quote in escape": `open «"»\nmutual\nopen «"»\nend ${CRATE}`,
  "comment in escape": `open «/-»\nmutual\nopen «-/»\nend ${CRATE}`,
  "escaped scope name": `section «a b»\nend «c d»\nend ${CRATE}`,
  "unterminated escape": `open «x\nend ${CRATE}`,
  "quote character": `#check '"'\nmutual\n#check '"'\nend ${CRATE}`,
  "escaped quote character": `#check '\\"'\nmutual\n#check '\\"'\nend ${CRATE}`,
  "raw string": `#check r"\\"\nmutual\n-- "\nend ${CRATE}`,
  "hashed raw string": `#check r#"""#\nmutual\n-- "\nend ${CRATE}`,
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
  "open «end»",
  "open «x end y» a.«mutual».b",
  "section a\nopen «x»end a",
  "#check '\"'",
  '#check r"\\"',
  "#check f'",
  '#check r#""mutual"#',
] as const;
const NESTED_NAMESPACES = [
  "namespace a.b\nend a.b",
  "namespace a.b\nend b\nend a",
  "namespace a\nnamespace b\nend a.b",
] as const;

export const testLeanScopes = () => {
  const run = () =>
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
      for (const [fault, closing] of Rec.toEntries(ESCAPED_FAULTS))
        assert.include(
          failing(evaluate(leanOf(LEAN_SEEDS, undefined, closing))),
          "lean-scopes",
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
    });
  return run();
};

export const testLeanContractReconcile = () => {
  const run = () =>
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
    });
  return run();
};
