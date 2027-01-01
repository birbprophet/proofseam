import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import * as M from "../kcheck-optimize-gate/realize.ts";
import {
  CLAIMED,
  CRATE,
  isObject,
  kcheckCoreOps,
  type SourceFn,
  SOURCES,
} from "./core.fake.ts";
import {
  type DeclSeed,
  GOOD,
  goodBody,
  llbcOf,
  SEEDS,
} from "./llbc-crate.fake.ts";

const { edit, replaceAt } = kcheckCoreOps;

const indexOf = (text: string, needle: string): number => {
  const hit = Str.indexOf(needle)(text);
  assert.strictEqual(hit._tag, "Some", `${needle} in ${text}`);
  return hit._tag === "Some" ? hit.value : 0;
};

const locateVariant = (
  module: (typeof M.PURE_MODULES)[number],
  enumName: string,
  text: string,
  arity: number
): DeclSeed => {
  const source = SOURCES.get(module) ?? "";
  const lines = Str.split("\n")(source);
  const start = Arr.findFirstIndex(lines, (line) =>
    new RegExp(`\\benum\\s+${enumName}\\b`, "u").test(line)
  );
  const offset = start._tag === "Some" ? start.value : -1;
  assert.isAtLeast(offset, 0, `${module}::${enumName}`);
  const row = Arr.findFirstIndex(
    Arr.drop(lines, offset),
    (line) => Str.trim(line) === `${text},`
  );
  assert.strictEqual(row._tag, "Some", `${module}::${enumName}::${text}`);
  const lineIndex = offset + (row._tag === "Some" ? row.value : 0);
  const lineText = lines[lineIndex] ?? "";
  const col = indexOf(lineText, text);
  const from = [lineIndex + 1, col] as const;
  const to = [lineIndex + 1, col + text.length] as const;
  const tag = Str.split(/[({]/u)(text)[0];
  const key = `${module}::${enumName}::${tag}`;
  const fn: SourceFn = {
    file: `proofseam-kcheck-core/src/${module}.rs`,
    at: `${String(from[0])}:${String(from[1])}-${String(to[0])}:${String(to[1])}`,
    from,
    to,
    key,
    llbcPath: key,
    text,
    arity,
    leanName: undefined,
    leanDoc: undefined,
  };
  return { path: key, fn, src: "AdtConstructor" };
};

const TUPLE_CONSTRUCTORS = [
  locateVariant("level", "Level", "Succ(LevelId)", 1),
  locateVariant("level", "Level", "Max(LevelId, LevelId)", 2),
  locateVariant("level", "Level", "IMax(LevelId, LevelId)", 2),
  locateVariant("level", "Level", "Param(NameId)", 1),
  locateVariant("level", "LeqBound", "Exact(u32)", 1),
  locateVariant("level", "LeqBound", "AtLeast(u32)", 1),
  locateVariant("level", "LeqBound", "Below(u32)", 1),
  locateVariant("level", "PosDep", "One(NameId)", 1),
  locateVariant("level", "PosDep", "Many(Vec<NameId>)", 1),
  locateVariant("policy", "AxiomPolicy", "Custom(BTreeSet<String>)", 1),
  locateVariant("nat", "Repr", "Small(u64)", 1),
  locateVariant("nat", "Repr", "Big(Vec<u64>)", 1),
] as const;

const NON_TUPLE_VARIANTS = [
  locateVariant("level", "Level", "Zero", 0),
  locateVariant("level", "LeqBound", "Impossible", 0),
  locateVariant("level", "PosDep", "None", 0),
  locateVariant("policy", "AxiomPolicy", "Standard", 0),
  locateVariant("policy", "AxiomPolicy", "Strict", 0),
  locateVariant("policy", "PolicyError", "DisallowedAxiom { name: String }", 1),
  locateVariant("nat", "NatError", "EmptyInput", 0),
  locateVariant("nat", "NatError", "InvalidDigit { byte: u8 }", 1),
  locateVariant("nat", "NatError", "LeadingZero", 0),
  locateVariant("nat", "NatOp", "Add", 0),
] as const;

export const testTupleEnumConstructors = () =>
  Effect.gen(function* () {
    const readConstructors = (
      extra: ReadonlyArray<DeclSeed>,
      options: {
        readonly sources?: ReadonlyMap<string, string>;
        readonly nameOf?: (name: unknown) => unknown;
      } = {}
    ) =>
      M.readLlbcInventory({
        llbc: llbcOf({ seeds: [...SEEDS, ...extra], ...options }),
        sources: options.sources ?? SOURCES,
      });
    const expected = {
      extracted: [...CLAIMED].sort(Str.Order),
      unexpected: [],
    };
    assert.deepStrictEqual(readConstructors(TUPLE_CONSTRUCTORS), expected);
    assert.isTrue(
      M.evaluateRealizeEvidence({
        evidence: {
          ...GOOD,
          llbc: llbcOf({ seeds: [...SEEDS, ...TUPLE_CONSTRUCTORS] }),
        },
      }).ok
    );
    const verdict = yield* exhaustive({
      axes: {
        seed: TUPLE_CONSTRUCTORS,
        fault: [
          "normal-src",
          "wrong-span",
          "wrong-text",
          "wrong-arity",
          "wrong-body-arity",
          "malformed-body",
          "duplicate",
          "foreign",
          "broken",
          "forged-ident",
          "empty-ident",
          "non-enum-path",
        ],
      },
      prop: ({ fault, seed }) =>
        Effect.sync(() => {
          const make = () => {
            if (fault === "normal-src")
              return readConstructors([{ ...seed, src: "Normal" }]);
            if (fault === "wrong-span")
              return readConstructors([{ ...seed, line: 1 }]);
            if (fault === "wrong-text")
              return readConstructors([{ ...seed, text: `${seed.fn.text} ` }]);
            if (fault === "wrong-arity")
              return readConstructors([
                {
                  ...seed,
                  inputs: seed.fn.arity + 1,
                  body: goodBody(seed.fn.arity + 1),
                },
              ]);
            if (fault === "wrong-body-arity")
              return readConstructors([
                { ...seed, body: goodBody(seed.fn.arity + 1) },
              ]);
            if (fault === "malformed-body")
              return readConstructors([
                { ...seed, body: { Structured: null } },
              ]);
            if (fault === "duplicate") return readConstructors([seed, seed]);
            if (fault === "foreign")
              return readConstructors([{ ...seed, foreign: true }]);
            if (fault === "broken")
              return readConstructors([{ ...seed, broken: true }]);
            if (fault === "non-enum-path")
              return readConstructors([
                { ...seed, path: `${seed.fn.key}_Fake` },
              ]);
            const forged =
              fault === "forged-ident"
                ? Arr.join(Arr.takeRight(Str.split("::")(seed.path), 2), "::")
                : "";
            const [moduleName] = Str.split("::")(seed.path);
            return readConstructors(
              [
                {
                  ...seed,
                  path: `${moduleName}::${fault === "forged-ident" ? "Forged" : "Empty"}`,
                },
              ],
              {
                nameOf: (name) => {
                  if (
                    isObject(name) &&
                    Arr.isArray(name["Value"]) &&
                    isObject(name["Value"][1])
                  ) {
                    const elem = name["Value"][1]["elem"];
                    if (
                      isObject(elem) &&
                      Arr.isArray(elem["Ident"]) &&
                      (elem["Ident"][0] === "Forged" ||
                        elem["Ident"][0] === "Empty")
                    )
                      return replaceAt(name, ["Value", "1", "elem"], {
                        Ident: [forged, 0],
                      });
                  }
                  return name;
                },
              }
            );
          };
          const inv = make();
          assert.isDefined(inv, `${seed.path} ${fault}`);
          assert.deepStrictEqual(
            inv.extracted,
            expected.extracted,
            `${seed.path} ${fault}`
          );
          assert.strictEqual(
            inv.unexpected.length,
            1,
            `${seed.path} ${fault}: ${JSON.stringify(inv.unexpected)}`
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    const nonTupleVerdict = yield* exhaustive({
      axes: { seed: NON_TUPLE_VARIANTS },
      prop: ({ seed }) =>
        Effect.sync(() => {
          const inv = readConstructors([seed]);
          assert.isDefined(inv, seed.path);
          assert.deepStrictEqual(inv.extracted, expected.extracted);
          assert.strictEqual(
            inv.unexpected.length,
            1,
            `${seed.path}: ${JSON.stringify(inv.unexpected)}`
          );
        }),
    });
    assert.strictEqual(
      nonTupleVerdict._tag,
      "Passed",
      JSON.stringify(nonTupleVerdict)
    );
    const realFn = SEEDS[0];
    assert.isDefined(realFn);
    const asConstructor = M.readLlbcInventory({
      llbc: llbcOf({
        seeds: Arr.map(SEEDS, (seed) =>
          seed === realFn ? { ...seed, src: "AdtConstructor" } : seed
        ),
      }),
      sources: SOURCES,
    });
    assert.isDefined(asConstructor);
    assert.isFalse(Arr.contains(asConstructor.extracted, realFn.fn.key));
    assert.strictEqual(asConstructor.unexpected.length, 1);
    const uncontracted = M.readLlbcInventory({
      llbc: llbcOf({
        seeds: [
          ...SEEDS,
          {
            ...TUPLE_CONSTRUCTORS[0],
            path: "level::uncontracted_probe",
            src: "Normal",
          },
        ],
      }),
      sources: SOURCES,
    });
    assert.isDefined(uncontracted);
    assert.strictEqual(uncontracted.unexpected.length, 1);
    const emptySources = edit(
      "level",
      (source) => `${source}\nenum EmptyTuple { Unit(), }\n`
    );
    const emptyLines = Str.split("\n")(emptySources.get("level") ?? "");
    const emptyRow = Arr.findFirstIndex(emptyLines, (line) =>
      Str.includes("Unit()")(line)
    );
    assert.strictEqual(emptyRow._tag, "Some");
    const eLine = emptyRow._tag === "Some" ? emptyRow.value : 0;
    const eCol = indexOf(emptyLines[eLine] ?? "", "Unit()");
    const emptyTupleInv = readConstructors(
      [
        {
          path: "level::EmptyTuple::Unit",
          src: "AdtConstructor",
          fn: {
            ...TUPLE_CONSTRUCTORS[0].fn,
            key: "level::EmptyTuple::Unit",
            llbcPath: "level::EmptyTuple::Unit",
            text: "Unit()",
            arity: 0,
            from: [eLine + 1, eCol],
            to: [eLine + 1, eCol + 6],
            at: `${String(eLine + 1)}:${String(eCol)}-${String(eLine + 1)}:${String(eCol + 6)}`,
          },
        },
      ],
      { sources: emptySources }
    );
    assert.isDefined(emptyTupleInv);
    assert.strictEqual(emptyTupleInv.unexpected.length, 1);
    const brokenSources = edit(
      "level",
      (source) => `${source}\nenum Broken { Ok(u32), Oops( }\n`
    );
    const brokenLines = Str.split("\n")(brokenSources.get("level") ?? "");
    const brokenRow = Arr.findFirstIndex(brokenLines, (line) =>
      Str.includes("Ok(u32)")(line)
    );
    assert.strictEqual(brokenRow._tag, "Some");
    const bLine = brokenRow._tag === "Some" ? brokenRow.value : 0;
    const bCol = indexOf(brokenLines[bLine] ?? "", "Ok(u32)");
    const brokenSeed: DeclSeed = {
      path: "level::Broken::Ok",
      src: "AdtConstructor",
      fn: {
        ...TUPLE_CONSTRUCTORS[0].fn,
        key: "level::Broken::Ok",
        llbcPath: "level::Broken::Ok",
        text: "Ok(u32)",
        arity: 1,
        from: [bLine + 1, bCol],
        to: [bLine + 1, bCol + 7],
        at: `${String(bLine + 1)}:${String(bCol)}-${String(bLine + 1)}:${String(bCol + 7)}`,
      },
    };
    const brokenInv = readConstructors([brokenSeed], {
      sources: brokenSources,
    });
    assert.isDefined(brokenInv);
    assert.include(
      brokenInv.unexpected,
      `${CRATE}::level::Broken::Ok at proofseam-kcheck-core/src/level.rs:${brokenSeed.fn.at}`
    );
    assert.deepStrictEqual(
      Arr.filter(brokenInv.extracted, Str.startsWith("level::")),
      []
    );
    const subVerdict = yield* exhaustive({
      axes: { sub: ["leq", "max_only"] },
      prop: ({ sub }) =>
        Effect.sync(() => {
          const subFile = `level/${sub}`;
          const subSources = edit(
            subFile,
            (source) => `${source}\nenum SubTuple { Val(u32), }\n`
          );
          const subLines = Str.split("\n")(subSources.get(subFile) ?? "");
          const subRow = Arr.findFirstIndex(subLines, (line) =>
            Str.includes("Val(u32)")(line)
          );
          assert.strictEqual(subRow._tag, "Some");
          const sLine = subRow._tag === "Some" ? subRow.value : 0;
          const sCol = indexOf(subLines[sLine] ?? "", "Val(u32)");
          const goodPath = `level::${sub}::SubTuple::Val`;
          const makeSeed = (path: string): DeclSeed => ({
            path,
            src: "AdtConstructor",
            fn: {
              ...TUPLE_CONSTRUCTORS[0].fn,
              file: `proofseam-kcheck-core/src/${subFile}.rs`,
              key: goodPath,
              llbcPath: goodPath,
              text: "Val(u32)",
              arity: 1,
              from: [sLine + 1, sCol],
              to: [sLine + 1, sCol + 8],
              at: `${String(sLine + 1)}:${String(sCol)}-${String(sLine + 1)}:${String(sCol + 8)}`,
            },
          });
          assert.deepStrictEqual(
            readConstructors([makeSeed(goodPath)], { sources: subSources }),
            expected
          );
          for (const badPath of [
            "level::SubTuple::Val",
            `${subFile}::SubTuple::Val`,
          ]) {
            const badInv = readConstructors([makeSeed(badPath)], {
              sources: subSources,
            });
            assert.isDefined(badInv, badPath);
            assert.deepStrictEqual(badInv.extracted, expected.extracted);
            assert.strictEqual(badInv.unexpected.length, 1, badPath);
          }
        }),
    });
    assert.strictEqual(subVerdict._tag, "Passed", JSON.stringify(subVerdict));
  });
