import * as path from "node:path";

import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  closeTriggers,
  isUnsafePath,
  parseFormalSuites,
} from "../select-shards.ts";
import {
  BAD_SOURCES,
  BREAKS,
  DECOYS,
  EMPTY_TRIGGERS,
  ERASED_IMPORTS,
  GOOD_TARGETS,
  HIDDEN_IMPORTS,
  IMPORT_FORMS,
  PRODUCTION,
  ROOT_DECOYS,
  TWIN_IMPORTS,
  WITNESS,
} from "./fixtures.fake.ts";
import { importTestOps } from "./helpers.fake.ts";

const { closeAll, presentIn, slotsOf, treeOf } = importTestOps;

export const testGeneratedImportGraph = () =>
  Effect.gen(function* () {
    const suiteFile = (index: number): string =>
      `${WITNESS}/n${index}.mbt.test.ts`;
    const plan = ({
      size,
      edges,
      aliased,
      decoy,
      covered,
      production,
      broken,
    }: {
      readonly size: number;
      readonly edges: ReadonlyArray<number>;
      readonly aliased: boolean;
      readonly decoy: number;
      readonly covered: number;
      readonly production: number;
      readonly broken: number;
    }) => {
      const nodeFile = (index: number): string => {
        if (index < 2) return suiteFile(index);
        const dir = index === production ? PRODUCTION : WITNESS;
        return `${dir}/n${index}.ts`;
      };
      const nodes = Arr.makeBy(size, (index) => index);
      const specifierOf = (from: number, to: number): string => {
        const file = nodeFile(to);
        if (aliased) {
          const scope = to === production ? "source" : "witness";
          return `@proofseam/core/${scope}/${path.posix.basename(file, ".ts")}`;
        }
        const dir = path.posix.dirname(nodeFile(from));
        const relative = path.posix.relative(dir, file);
        return Str.startsWith(".")(relative) ? relative : `./${relative}`;
      };
      const sources = R.fromEntries(
        Arr.map(nodes, (from) => [
          nodeFile(from),
          Arr.join(
            [
              DECOYS[(decoy + from) % DECOYS.length] ?? "",
              ...Arr.map(nodes, (to) => {
                const form = IMPORT_FORMS[(edges[from * size + to] ?? 0) - 1];
                return form === undefined
                  ? ""
                  : form(specifierOf(from, to), to);
              }),
              from === broken ? 'export * from "./missing.ts";' : "",
            ],
            "\n"
          ),
        ])
      );
      const reach = (roots: ReadonlyArray<number>) => {
        let seen = new Set(roots);
        for (const _ of nodes)
          seen = new Set([
            ...seen,
            ...Arr.filter(
              nodes,
              (to) =>
                to !== production &&
                Arr.some(
                  nodes,
                  (from) =>
                    from !== production &&
                    seen.has(from) &&
                    (edges[from * size + to] ?? 0) > 0
                )
            ),
          ]);
        return seen;
      };
      const reached: ReadonlyArray<ReadonlySet<number>> = [
        reach([0, covered]),
        reach([1]),
      ];
      const suites = parseFormalSuites({
        mbt: {
          [suiteFile(9)]: {
            covers: ["docs/other.md"],
            breaks: Arr.take(BREAKS, 10),
          },
          [nodeFile(0)]: { covers: [nodeFile(covered)] },
          [nodeFile(1)]: { covers: ["docs/a.md"], breaks: BREAKS },
        },
      });
      return {
        nodes,
        nodeFile,
        reached,
        suites,
        tree: treeOf({ ...sources, [suiteFile(9)]: "" }),
        fails:
          broken !== production && Arr.some(reached, (set) => set.has(broken)),
      };
    };
    const verdict = yield* checkTape({
      seed: 0x246_0002,
      runs: 10,
      gen: (t) =>
        Arr.makeBy(20, () => {
          const size = t.int(3, 8);
          return {
            size,
            edges: Arr.makeBy(size * size, () =>
              t.int(0, 3) === 0 ? t.int(1, IMPORT_FORMS.length) : 0
            ),
            aliased: t.int(0, 1) === 1,
            decoy: t.int(0, DECOYS.length - 1),
            covered: t.int(2, size - 1),
            production: t.int(0, 1) === 1 ? t.int(2, size - 1) : -1,
            broken: t.int(0, 2) === 0 ? t.int(0, size - 1) : -1,
          };
        }),
      prop: (graphs) =>
        Effect.sync(() => {
          const plans = Arr.map(graphs, plan);
          const closers = closeAll(plans);
          for (const [
            index,
            { nodes, nodeFile, reached, fails },
          ] of plans.entries()) {
            const close = closers[index];
            assert.isDefined(close);
            if (fails) {
              assert.throws(close, /unresolved local import/u);
              continue;
            }
            const closed = close();
            const allPaths = Arr.map(closed, (suite) => suite.path).sort();
            let triggers: ReadonlySet<string> | undefined;
            for (const node of nodes) {
              const file = nodeFile(node);
              const expected = Arr.filter(
                [0, 1],
                (suite) => reached[suite]?.has(node) === true
              );
              const paths = Arr.map(expected, nodeFile);
              assert.deepStrictEqual(
                Arr.map(
                  Arr.filter(
                    closed,
                    (suite) => suite.closure?.has(file) === true
                  ),
                  (suite) => suite.path
                ).sort(),
                paths,
                file
              );
              if (expected.length > 0) {
                const declared = Arr.filter(closed, (suite) =>
                  suite.inputs.has(file)
                );
                assert.deepStrictEqual(
                  slotsOf(file, closed),
                  declared.length === expected.length ? paths : allPaths,
                  file
                );
              } else {
                triggers ??= closeTriggers({
                  triggers: EMPTY_TRIGGERS,
                  suites: closed,
                });
                assert.isFalse(triggers.has(file), file);
              }
            }
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

    const suitePath = `${WITNESS}/root.mbt.test.ts`;
    const caseOf = (source: string, hops = 0) => ({
      suites: parseFormalSuites({
        mbt: { [suitePath]: { covers: [suitePath] } },
      }),
      tree: treeOf(
        {
          [suitePath]: hops === 0 ? source : 'import "./hop1.ts";',
          [`${WITNESS}/hop1.ts`]:
            hops === 1 ? source : 'export * from "./hop2.ts";',
          [`${WITNESS}/hop2.ts`]: source,
          [`${WITNESS}/leaf.ts`]: "export {};",
          [`${PRODUCTION}/leaf.ts`]: 'export * from "./missing.ts";',
          [`${PRODUCTION}/aid.fake.ts`]:
            'import "./leaf.mbt.test.ts"; import "./leaf.ts";',
          [`${PRODUCTION}/leaf.mbt.test.ts`]: "export {};",
          [`${WITNESS}/data.json`]: "{ not code",
          [`${WITNESS}/le%61f.ts`]: "export {};",
          [`${WITNESS}/linked.ts`]: "export {};",
          [`${WITNESS}/index.ts`]: "export {};",
          "packages/ops/src/fixtures/index.ts": "export {};",
          ...R.fromEntries(
            Arr.map(ROOT_DECOYS, (specifier) => [
              `${specifier}.ts`,
              "export {};",
            ])
          ),
          ...R.fromEntries(
            Arr.map(["", ".txt", ".css"], (ending) => [
              `${WITNESS}/opaque${ending}`,
              'module.exports = require("./leaf.js");',
            ])
          ),
          [`${WITNESS}/nested/index.ts`]: "export {};",
        },
        [`${WITNESS}/linked.js`, "docs"]
      ),
    });
    const badCases = Arr.flatMap(BAD_SOURCES, (source) =>
      Arr.map([0, 1, 2], (hops) => ({ source, hops }))
    );
    const badEntries = Arr.map(badCases, ({ source, hops }) =>
      caseOf(source, hops)
    );
    const goodCases = [
      ...Arr.map(GOOD_TARGETS, ([specifier, files]) => ({
        source: `import "${specifier}";`,
        files: [...files],
      })),
      ...Arr.map(HIDDEN_IMPORTS, (form) => ({
        source: form("./leaf.ts"),
        files: [`${WITNESS}/leaf.ts`],
      })),
      ...Arr.map(ERASED_IMPORTS, (source) => ({
        source,
        files: [`${WITNESS}/leaf.ts`],
      })),
      ...Arr.map(
        [
          ...DECOYS,
          "type A = 1; export type { A };",
          "export type B = {};",
          'import { createRequire } from "node:module"; const req = createRequire(import.meta.url); const a = req("effect"); const b = req("@effect/platform-node/NodeServices");',
          'import { createRequire } from "module"; const a = createRequire(import.meta.url)("effect/Array");',
        ],
        (source) => ({ source, files: [] })
      ),
    ];
    const goodEntries = Arr.map(goodCases, ({ source }) => caseOf(source));
    const twinFiles = Arr.dedupe(
      Arr.flatMap(TWIN_IMPORTS, ([, files]) => files)
    );
    const twinCases = Arr.flatMap(TWIN_IMPORTS, ([source, files]) =>
      Arr.map([twinFiles, ...Arr.map(files, Arr.of)], (present) => ({
        source,
        present,
        watched: Arr.map(files, (file) => `${WITNESS}/${file}`),
        expected: Arr.map(
          Arr.filter(present, (file) => Arr.contains(files, file)),
          (file) => `${WITNESS}/${file}`
        ).sort(),
      }))
    );
    const twinTree = (source: string, present: ReadonlyArray<string>) => ({
      ...caseOf(source),
      tree: treeOf({
        [suitePath]: source,
        ...R.fromEntries(
          Arr.map(
            present,
            (file) => [`${WITNESS}/${file}`, "export {};"] as const
          )
        ),
      }),
    });
    const twinEntries = Arr.map(twinCases, ({ source, present }) =>
      twinTree(source, present)
    );
    const packageEntry = twinTree('import "./folder";', [
      "folder/index.ts",
      "folder/package.json",
    ]);
    const missingEntry = {
      suites: parseFormalSuites({
        mbt: { [suitePath]: { covers: [`${WITNESS}/gone.ts`] } },
      }),
      tree: treeOf({ [suitePath]: "" }),
    };
    const symlinkBase = caseOf("export {};");
    const symlinkEntries = Arr.map(
      ["docs/a.md", `${WITNESS}/linked.js`],
      (covered) => ({
        ...symlinkBase,
        suites: parseFormalSuites({
          mbt: { [suitePath]: { covers: [covered] } },
        }),
      })
    );
    const allClosers = closeAll([
      ...badEntries,
      ...goodEntries,
      ...twinEntries,
      packageEntry,
      missingEntry,
      ...symlinkEntries,
    ]);
    const goodOffset = badEntries.length;
    const twinOffset = goodOffset + goodEntries.length;
    const packageOffset = twinOffset + twinEntries.length;
    const missingOffset = packageOffset + 1;
    const symlinkOffset = missingOffset + 1;

    const badVerdict = yield* exhaustive({
      axes: { index: Arr.range(0, badCases.length - 1) },
      prop: ({ index }) =>
        Effect.sync(() => {
          const close = allClosers[index];
          assert.isDefined(close);
          assert.throws(close, undefined, undefined, badCases[index]?.source);
        }),
    });
    assert.strictEqual(badVerdict._tag, "Passed", JSON.stringify(badVerdict));

    const goodVerdict = yield* exhaustive({
      axes: { index: Arr.range(0, goodCases.length - 1) },
      prop: ({ index }) =>
        Effect.sync(() => {
          const { source, files } = goodCases[index] ?? {};
          const entry = goodEntries[index];
          assert.isDefined(entry);
          assert.deepStrictEqual(
            presentIn(allClosers[goodOffset + index]?.(), entry.tree),
            [suitePath, ...(files ?? [])],
            source
          );
        }),
    });
    assert.strictEqual(goodVerdict._tag, "Passed", JSON.stringify(goodVerdict));

    const twinVerdict = yield* exhaustive({
      axes: { index: Arr.range(0, twinCases.length - 1) },
      prop: ({ index }) =>
        Effect.sync(() => {
          const twin = twinCases[index];
          const entry = twinEntries[index];
          assert.isDefined(twin);
          assert.isDefined(entry);
          const { source, watched, expected } = twin;
          const closed = allClosers[twinOffset + index]?.() ?? [];
          assert.isAbove(expected.length, 0, source);
          assert.deepStrictEqual(
            Arr.filter(
              presentIn(closed, entry.tree),
              (file) => file !== suitePath
            ).sort(),
            expected,
            source
          );
          for (const file of watched)
            assert.deepStrictEqual(slotsOf(file, closed), [suitePath], file);
        }),
    });
    assert.strictEqual(twinVerdict._tag, "Passed", JSON.stringify(twinVerdict));
    const closePackage = allClosers[packageOffset];
    assert.isDefined(closePackage);
    assert.throws(closePackage, /unsupported package import/u);
    const closeMissing = allClosers[missingOffset];
    assert.isDefined(closeMissing);
    assert.throws(closeMissing, /missing source file/u);
    for (const covered of [
      "docs/./a.md",
      "docs//a.md",
      "docs/a.md/",
      "docs/a.md/.",
      "docs/../docs/a.md",
      "docs/\u0000a.md",
    ]) {
      assert.isTrue(isUnsafePath(covered), covered);
      assert.throws(
        () =>
          parseFormalSuites({ mbt: { [suitePath]: { covers: [covered] } } }),
        /invalid trigger path/u
      );
    }
    for (let index = 0; index < symlinkEntries.length; index += 1) {
      const closeSymlink = allClosers[symlinkOffset + index];
      assert.isDefined(closeSymlink);
      assert.throws(closeSymlink, /unsupported symbolic link/u);
    }
  });
