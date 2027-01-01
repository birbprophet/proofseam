import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { checkTapeRuns } from "../tape-replay.fake.ts";
import { COVERAGE_FAULTS } from "./coverage-drop/faults-coverage.fake.ts";
import { SYMBOL_FAULTS } from "./coverage-drop/faults-symbols.fake.ts";
import {
  codesOf,
  coverageDropOps,
  digest,
  gate,
  genWorld,
  type Input,
  inputOf,
  LIVE,
  MALFORMED,
  ownManifest,
  type World,
} from "./coverage-drop/fixtures.fake.ts";

const { mapSuites } = coverageDropOps;
const FAULTS = { ...COVERAGE_FAULTS, ...SYMBOL_FAULTS };
const NAMES = Rec.keys(FAULTS);

describe("@proofseam/core/contract coverage-drop gate", () => {
  it.effect(
    "refuses malformed, ambiguous, and unresolvable gate input",
    () =>
      checkTapeRuns({
        seed: 0x0246_1003,
        runs: MALFORMED.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          w: genWorld(t),
          corrupt: Arr.getUnsafe(MALFORMED, run % MALFORMED.length),
        }),
        prop: ({ w, corrupt }) =>
          Effect.sync(() => {
            const json = JSON.stringify(inputOf({ base: w, head: w }));
            const v = C.evaluateCoverageDropJson(corrupt(json));
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "reports exactly the violation codes each coverage fault causes and accepts every preserving refactor",
    () =>
      checkTapeRuns({
        seed: 0x0246_1001,
        runs: NAMES.length * 6,
        concurrency: 1,
        gen: (t, run) => ({
          name: Arr.getUnsafe(NAMES, run % NAMES.length),
          w: genWorld(t),
          file: t.pick(LIVE) ?? "src/a.ts",
        }),
        prop: ({ name, w, file }) =>
          Effect.sync(() => {
            const fault = FAULTS[name];
            const { input, codes } = fault({ w, file });
            const v = gate(input);
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort(codes, Order.String),
              `${name} ${file} ${JSON.stringify(v.violations)}`
            );
            assert.strictEqual(v.accepted, codes.length === 0);
            const edited =
              Str.endsWith("MayDrop")(name) ||
              name === "deletedFileUndisclosed" ||
              Str.startsWith("deletedSource")(name) ||
              Str.startsWith("touchedFileFlag")(name) ||
              name === "unchangedExportInTouchedFile" ||
              name === "touchedFileWithoutSymbols";
            const touched = name === "emptyHead" ? LIVE : [file];
            assert.deepStrictEqual(
              v.touchedFiles,
              edited || name === "emptyHead" ? touched : []
            );
          }),
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "protects this repository's own specs.json against removing any one suite",
    () =>
      Effect.gen(function* () {
        const manifest = yield* ownManifest();
        const mbt = manifest.mbt ?? {};
        const side = (file: string) => ({ digest: digest(file), exports: [] });
        const names = Arr.dedupe([
          ...Rec.keys(mbt),
          ...Rec.keys(manifest.specs ?? {}),
          ...Arr.flatMap(Rec.values(mbt), (s) => [
            ...s.covers,
            ...Arr.map(s.breaks, (b) => b.file),
          ]),
          ...Arr.flatMap(Rec.values(manifest.specs ?? {}), (s) => s.covers),
        ]);
        const input: Input = {
          schemaVersion: C.COVERAGE_DROP_SCHEMA_VERSION,
          baseManifest: manifest,
          headManifest: manifest,
          files: Arr.map(names, (file) => ({
            path: file,
            base: side(file),
            head: side(file),
          })),
        };
        const same = C.evaluateCoverageDrop(input);
        assert.isTrue(same.accepted, JSON.stringify(same.violations));
        assert.isAtLeast(same.checkedFiles.length, 50);
        const verdict = yield* checkTape({
          seed: 0x0246_1004,
          runs: 6,
          gen: (t) => t.pick(Rec.keys(mbt)) ?? "",
          prop: (suite) =>
            Effect.sync(() => {
              const v = C.evaluateCoverageDrop({
                ...input,
                headManifest: { ...manifest, mbt: Rec.remove(mbt, suite) },
              });
              assert.isFalse(v.accepted);
              assert.strictEqual(
                Arr.filter(
                  v.violations,
                  (x) => x.code === "mutation-break-deleted"
                ).length,
                mbt[suite]?.breaks.length
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 30_000 }
  );

  it.effect(
    "matches an independent count of lost records under random suite and break removal",
    () =>
      Effect.gen(function* () {
        const seen = { accepted: 0, zero: 0, partial: 0 };
        const verdict = yield* checkTape({
          seed: 0x0246_1002,
          runs: 600,
          gen: (t) => {
            const base = genWorld(t);
            const head = mapSuites(base, (s) => {
              if (t.int(0, 3) === 0) return null;
              const breaks = Arr.filter(s.breaks, () => t.int(0, 5) !== 0);
              return breaks.length === 0 ? null : { ...s, breaks };
            });
            return {
              base,
              head,
              touched: Arr.filter(LIVE, () => t.int(0, 4) === 0),
              deleted: Arr.filter(
                LIVE.slice(t.int(0, 8)),
                () => t.int(0, 1) === 0
              ),
            };
          },
          prop: ({ base, head, touched, deleted }) =>
            Effect.sync(() => {
              const v = gate(inputOf({ base, head, touched, deleted }));
              const kept = Arr.filter(
                LIVE,
                (f) => !touched.includes(f) && !deleted.includes(f)
              );
              const count = (w: World, file: string) =>
                Arr.reduce(
                  w.suites,
                  0,
                  (n, s) =>
                    n + Arr.filter(s.breaks, (b) => b.file === file).length
                );
              const suites = (w: World, file: string) =>
                Arr.filter(w.suites, (s) => s.covers.includes(file)).length;
              const lost = Arr.reduce(
                LIVE,
                0,
                (n, f) =>
                  n +
                  count(base, f) -
                  (deleted.includes(f) ? 0 : count(head, f))
              );
              const has = (code: C.CoverageDropViolationCode) =>
                Arr.filter(v.violations, (x) => x.code === code);
              assert.strictEqual(has("mutation-break-deleted").length, lost);
              assert.deepStrictEqual(
                Arr.map(has("mutation-coverage-dropped"), (x) => x.target),
                Arr.filter(kept, (f) => count(head, f) === 0)
              );
              assert.deepStrictEqual(
                Arr.map(has("suite-coverage-dropped"), (x) => x.target),
                Arr.filter(kept, (f) => suites(head, f) === 0)
              );
              const targeted = Arr.dedupe([
                ...Arr.flatMap(head.suites, (s) => [
                  ...s.covers,
                  ...Arr.map(s.breaks, (b) => b.file),
                ]),
                ...Rec.values(head.models),
              ]);
              assert.deepStrictEqual(
                Arr.map(has("unresolved-file"), (x) => x.target),
                Arr.filter(deleted, (f) => targeted.includes(f))
              );
              assert.isFalse(v.accepted && lost > 0);
              assert.isFalse(v.accepted && deleted.length > 0);
              if (v.accepted) seen.accepted += 1;
              else if (has("mutation-coverage-dropped").length > 0)
                seen.zero += 1;
              else seen.partial += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.isAtLeast(Math.min(seen.accepted, seen.zero, seen.partial), 5);
      }),
    { timeout: 30_000 }
  );
});
