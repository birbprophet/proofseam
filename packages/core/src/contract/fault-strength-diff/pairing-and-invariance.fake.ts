import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import * as C from "../fault-strength-diff.ts";
import {
  codesOf,
  evaluateBoth,
  type Fault,
  faultDiffOps,
  FILES,
  genWorld,
  REPO_ROOT,
  reverseOrder,
  type Specs,
  SUITES,
  toManifest,
} from "./fixtures.fake.ts";

const { makeInput, replaceFirstInSuite } = faultDiffOps;

export const registerPairingAndInvariance = (): void => {
  it.effect(
    "pairs equally similar candidates in canonical JSON order",
    () =>
      Effect.gen(function* () {
        const file = FILES[0];
        const find = "x < y";
        const single = (breaks: ReadonlyArray<Fault>): Specs => ({
          mbt: { [SUITES[0]]: { breaks } },
        });
        const refusal = evaluateBoth(
          makeInput(single([{ file, find, replace: "x <= y" }]), {
            mbt: {
              [SUITES[0]]: {
                breaks: [
                  { file, find, replace: "\nx <= y" },
                  { file, find, replace: "0+", expectCompileError: true },
                ],
              },
            },
          })
        );
        assert.isFalse(refusal.accepted);
        assert.deepStrictEqual(codesOf(refusal), ["fault-weakened"]);
        assert.strictEqual(refusal.findings[0]?.headReplace, "0+");

        const seen = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0x0285_1006,
          runs: 400,
          gen: (t) => {
            const used = new Set<string>();
            const fault = (): Fault => {
              const lead = t.pick(["", "\n", "\t", '"', "\\", "!", "é"]) ?? "";
              const tail = t.pick(["", " ", "!", '"', "\\", "\n"]) ?? "";
              const available = Arr.filter(
                ["x <= y", "x", "x y", "0+", "false", "y < x"],
                (body) => !used.has(`${lead}${body}${tail}`)
              );
              const body = Arr.getUnsafe(
                available,
                t.int(0, available.length - 1)
              );
              const replace = `${lead}${body}${tail}`;
              used.add(replace);
              return {
                file,
                find,
                replace,
                ...(t.int(0, 2) === 0 ? { expectCompileError: true } : {}),
              };
            };
            return {
              base: fault(),
              heads: Arr.makeBy(t.int(2, 5), fault),
            };
          },
          prop: ({ base, heads }) =>
            Effect.sync(() => {
              const rivals = Arr.filter(
                heads,
                (h) => h.replace !== base.replace
              );
              assert.isAtLeast(
                new Set(Arr.map(rivals, (r) => r.replace)).size,
                2
              );
              const keyOf = (f: Fault) =>
                JSON.stringify([
                  f.file,
                  f.find,
                  f.replace,
                  f.expectCompileError ?? false,
                ]);
              const ordered = Arr.sort(
                rivals,
                Order.mapInput(Order.String, keyOf)
              );
              const first = ordered[0];
              assert.isDefined(
                first,
                "Expected a rival distinct from the base fault"
              );
              const against = (breaks: ReadonlyArray<Fault>) =>
                evaluateBoth(makeInput(single([base]), single(breaks)));
              const wanted = against([first]);
              const found = against(rivals);
              assert.deepStrictEqual(found.findings, wanted.findings);
              assert.strictEqual(found.accepted, wanted.accepted);
              assert.deepStrictEqual(
                against(Arr.reverse(rivals)).verdictDigest,
                found.verdictDigest
              );
              for (const rival of Arr.drop(ordered, 1))
                if (against([rival]).accepted !== wanted.accepted)
                  seen.add(String(wanted.accepted));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(seen.size, 2);
      }),
    30_000
  );

  it.effect(
    "preserves order invariance, digest determinism, and accepts strengthening",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0285_1001,
          runs: 120,
          gen: (t) => genWorld(t),
          prop: (w) =>
            Effect.sync(() => {
              const base = toManifest(w);
              const reordered = toManifest(reverseOrder(w));
              const same = evaluateBoth(makeInput(base, base));
              assert.isTrue(same.accepted, JSON.stringify(same.findings));
              const named = toManifest({
                suites: Arr.map(w.suites, (s) => ({
                  ...s,
                  breaks: Arr.map(s.breaks, (b, i) => ({
                    ...b,
                    killedBy: `gate refuses case ${i}`,
                  })),
                })),
              });
              assert.deepStrictEqual(
                evaluateBoth(makeInput(base, named)),
                same
              );
              assert.deepStrictEqual(
                evaluateBoth(makeInput(named, base)),
                same
              );
              assert.strictEqual(same.waivedFaultCount, 0);

              const perm = evaluateBoth(makeInput(base, reordered));
              assert.isTrue(perm.accepted, JSON.stringify(perm.findings));
              assert.strictEqual(perm.verdictDigest, same.verdictDigest);
              assert.deepStrictEqual(perm.checkedSuites, same.checkedSuites);

              const revBase = evaluateBoth(makeInput(reordered, base));
              assert.strictEqual(revBase.verdictDigest, same.verdictDigest);

              const s0 = Arr.getUnsafe(w.suites, 0);
              const f0 = Arr.getUnsafe(s0.breaks, 0);
              const addedHead = toManifest({
                suites: Arr.map(w.suites, (s, i) =>
                  i === 0
                    ? {
                        ...s,
                        breaks: [
                          ...s.breaks,
                          {
                            file: f0.file,
                            find: "extraGuard >= 1",
                            replace: "extraGuard > 1",
                          },
                        ],
                      }
                    : s
                ),
              });
              const added = evaluateBoth(makeInput(base, addedHead));
              assert.isTrue(added.accepted, JSON.stringify(added.findings));
              assert.strictEqual(added.headFaultCount, same.baseFaultCount + 1);

              const weakBase = toManifest(
                replaceFirstInSuite(w, 0, 0, {
                  file: f0.file,
                  find: "if (check_a && check_b) return err();",
                  replace: "if (false) return err();",
                })
              );
              const strongHead = toManifest(
                replaceFirstInSuite(w, 0, 0, {
                  file: f0.file,
                  find: "if (check_a && check_b) return err();",
                  replace: "if (check_a) return err();",
                })
              );
              const strengthened = evaluateBoth(
                makeInput(weakBase, strongHead)
              );
              assert.isTrue(
                strengthened.accepted,
                JSON.stringify(strengthened.findings)
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "accepts this repository's own specs.json unchanged and rejects removing or weakening any suite",
    () =>
      Effect.gen(function* () {
        const readUtf8 = (file: string): string =>
          new TextDecoder("utf-8", { fatal: true }).decode(
            fs.readFileSync(file)
          );
        const OwnSpecsFile = S.Struct({
          includes: S.optionalKey(S.Array(S.String)),
          critical: S.optionalKey(S.Array(S.Json)),
          specs: S.optionalKey(S.Record(S.String, S.Json)),
          mbt: S.optionalKey(S.Record(S.String, S.Json)),
        });
        const decodeOwnSpecs = S.decodeEffect(S.fromJsonString(OwnSpecsFile));
        const root = yield* decodeOwnSpecs(
          readUtf8(path.join(REPO_ROOT, "specs.json"))
        );
        const mergedMbt = new Map<string, S.Json>(
          Rec.toEntries(root.mbt ?? {})
        );
        const mergedSpecs = new Map<string, S.Json>(
          Rec.toEntries(root.specs ?? {})
        );
        for (const inc of root.includes ?? []) {
          const child = yield* decodeOwnSpecs(
            readUtf8(path.join(REPO_ROOT, inc))
          );
          for (const [k, v] of Rec.toEntries(child.mbt ?? {}))
            mergedMbt.set(k, v);
          for (const [k, v] of Rec.toEntries(child.specs ?? {}))
            mergedSpecs.set(k, v);
        }
        const specsRaw = yield* S.encodeEffect(S.fromJsonString(S.Json))({
          ...(root.critical === undefined ? {} : { critical: root.critical }),
          specs: Rec.fromEntries(mergedSpecs),
          mbt: Rec.fromEntries(mergedMbt),
        });
        const same = C.evaluateFaultStrengthDiffSpecsJson({
          baseSpecsJson: specsRaw,
          headSpecsJson: specsRaw,
        });
        assert.isTrue(same.accepted, JSON.stringify(same.findings));
        assert.isAtLeast(same.baseFaultCount, 2319);
        assert.strictEqual(same.headFaultCount, same.baseFaultCount);

        const specs = yield* Effect.fromResult(
          C.decodeFaultStrengthSpecsJson(specsRaw)
        );
        const mbt = specs.mbt ?? {};
        const suiteKeys = Rec.keys(mbt);
        const verdict = yield* checkTape({
          seed: 0x0285_1005,
          runs: 8,
          gen: (t) => t.pick(suiteKeys) ?? "",
          prop: (suite) =>
            Effect.sync(() => {
              const dropped = C.evaluateFaultStrengthDiff(
                makeInput(specs, {
                  ...specs,
                  mbt: Rec.remove(mbt, suite),
                })
              );
              assert.isFalse(dropped.accepted);
              assert.isTrue(codesOf(dropped).includes("suite-removed"));
              assert.isTrue(codesOf(dropped).includes("fault-removed"));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );
};
