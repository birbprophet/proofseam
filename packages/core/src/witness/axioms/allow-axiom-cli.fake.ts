import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { axiomsOps, decodeReport, workspace } from "./fixtures.fake.ts";

const { assertOutcome, invoke } = axiomsOps;

export const runListsApprovedDependencies = () =>
  Effect.scoped(
    Effect.gen(function* () {
      const root = yield* workspace;
      const names = ["Own.first", "Own.second"];
      const common = Arr.join(
        Arr.map(names, (n) => `axiom ${n} : True`),
        "\n"
      );
      const before = `${common}\ntheorem existing : True := True.intro\n`;
      const uses = new Map([
        ["existing", "Own.first"],
        ["fresh", "Own.second"],
        ["caller", "Own.first"],
      ]);
      const after = Arr.join(
        [
          common,
          ...Arr.map(
            [...uses],
            ([n, a]) =>
              `theorem ${n} : True := ${n === "caller" ? "existing" : a}`
          ),
        ],
        "\n"
      );
      const combos = [
        { hashes: true, json: true },
        { hashes: true, json: false },
        { hashes: false, json: true },
        { hashes: false, json: false },
      ] as const;
      const outcomes = new Map(
        yield* Effect.forEach(
          combos,
          ({ hashes, json }) =>
            Effect.result(
              invoke(root, before, after, names, hashes, json)
            ).pipe(
              Effect.map(
                (outcome) =>
                  [`${String(hashes)}:${String(json)}`, outcome] as const
              )
            ),
          { concurrency: 4 }
        )
      );
      const verdict = yield* exhaustive({
        axes: { hashes: [true, false], json: [true, false] },
        prop: ({ hashes, json }) =>
          Effect.sync(() => {
            const outcome = outcomes.get(`${String(hashes)}:${String(json)}`);
            assert.isDefined(outcome);
            if (outcome === undefined) return;
            const result = assertOutcome(outcome);
            assert.strictEqual(result.exitCode, 0, result.output);
            if (json) {
              const decoded = decodeReport(result.output);
              assert.isTrue(Result.isSuccess(decoded), result.output);
              if (Result.isSuccess(decoded)) {
                assert.strictEqual(
                  decoded.success.acceptedAxiomUseCount,
                  uses.size
                );
                assert.deepStrictEqual(
                  new Map(
                    Arr.map(
                      decoded.success.acceptedAxiomUses,
                      (u) => [u.declaration, u.axiom] as const
                    )
                  ),
                  uses
                );
              }
            } else {
              assert.include(
                result.output,
                `Accepted axiom uses (${String(uses.size)})`
              );
              for (const [n, a] of uses)
                assert.include(result.output, `${n} uses ${a}`);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(verdict.runs, 4);
    })
  );

export const runRejectsInvalidAndUnusedAllowAxioms = () =>
  Effect.scoped(
    Effect.gen(function* () {
      const root = yield* workspace;
      const rejected = [
        "Own.fresh",
        "Own.changed",
        "Own.indirect",
        "Own.ctorAx",
        "Own.fieldAx",
        "Own._native.bad",
      ];
      const unused = [...rejected, "Own.old", "Own", "all", "sorryAx"];
      const common = [
        "axiom Own.good : True",
        "axiom Own.goodExtra : True",
        "axiom Own.old : True",
        "theorem kept : True := Own.old",
        "axiom Own._native.bad : True",
        "theorem nativeUse : True := Own._native.bad",
      ];
      const before = Arr.join(
        [
          ...common,
          "axiom Own.changed : True",
          "def Alias : Prop := True",
          "axiom Own.indirect : Alias",
          "inductive Own.P : Prop where | mk : True → Own.P",
          "axiom Own.ctorAx : Own.P",
          "structure Own.S : Prop where\n  field : True",
          "axiom Own.fieldAx : Own.S",
        ],
        "\n"
      );
      const after = Arr.join(
        [
          ...common,
          "axiom Own.changed : True ∧ True",
          "def Alias : Prop := True ∧ True",
          "axiom Own.indirect : Alias",
          "inductive Own.P : Prop where | mk : False → Own.P",
          "axiom Own.ctorAx : Own.P",
          "structure Own.S : Prop where\n  field : False",
          "axiom Own.fieldAx : Own.S",
          "axiom Own.fresh : True",
          "theorem accepted : True := Own.good",
          "theorem other : True := Own.goodExtra",
          "theorem freshUse : True := Own.fresh",
          "theorem changedUse : True := Own.changed.left",
          "theorem indirectUse : True := Own.indirect.left",
          "theorem ctorUse : False := match Own.ctorAx with | .mk h => h",
          "theorem fieldUse : False := Own.fieldAx.field",
        ],
        "\n"
      );
      const dupBase = "axiom Own.good : True\n";
      const dupHead =
        "axiom Own.good : True\ntheorem accepted : True := Own.good\n";
      const validationVerdict = yield* exhaustive({
        axes: { hashes: [true, false] },
        prop: ({ hashes }) =>
          Effect.gen(function* () {
            const dup = yield* Effect.result(
              invoke(
                root,
                dupBase,
                dupHead,
                ["Own.good", "Own.good"],
                hashes,
                true
              )
            );
            assert.isTrue(Result.isFailure(dup));
            if (Result.isFailure(dup))
              assert.strictEqual(
                dup.failure.message,
                "Duplicate --allow-axiom: Own.good"
              );
            for (const bad of ["", "Own.*", "Own.a b"]) {
              const invalid = yield* Effect.result(
                invoke(root, dupBase, dupHead, [bad], hashes, true)
              );
              assert.isTrue(Result.isFailure(invalid), bad);
              if (Result.isFailure(invalid))
                assert.strictEqual(
                  invalid.failure.message,
                  `Invalid --allow-axiom: ${bad}`
                );
            }
          }),
      });
      assert.strictEqual(
        validationVerdict._tag,
        "Passed",
        JSON.stringify(validationVerdict)
      );
      assert.strictEqual(validationVerdict.runs, 2);
      const litBase =
        "axiom Own.«a b» : True\naxiom Own.«*» : True\naxiom Own.good : True\n";
      const litHead =
        `${litBase}theorem litSpace : True := Own.«a b»\n` +
        "theorem litStar : True := Own.«*»\n";
      const litOnlyHead =
        `${litBase}theorem litStar : True := Own.«*»\n` +
        "theorem other : True := Own.good\n";
      const stable = "axiom Own.old : True\ntheorem kept : True := Own.old\n";
      const tasks = Arr.flatMap([true, false] as const, (hashes) => [
        {
          key: `${String(hashes)}:result`,
          base: before,
          head: after,
          names: ["Own.good", ...unused],
          hashes,
        },
        {
          key: `${String(hashes)}:litOk`,
          base: litBase,
          head: litHead,
          names: ["Own.«a b»", "Own.«*»"],
          hashes,
        },
        {
          key: `${String(hashes)}:litOnly`,
          base: litBase,
          head: litOnlyHead,
          names: ["Own.«*»"],
          hashes,
        },
        {
          key: `${String(hashes)}:stale`,
          base: stable,
          head: stable,
          names: ["Own.old"],
          hashes,
        },
      ]);
      const outcomes = new Map(
        yield* Effect.forEach(
          tasks,
          (task) =>
            Effect.result(
              invoke(root, task.base, task.head, task.names, task.hashes, true)
            ).pipe(Effect.map((outcome) => [task.key, outcome] as const)),
          { concurrency: 4 }
        )
      );
      const verdict = yield* exhaustive({
        axes: { hashes: [true, false] },
        prop: ({ hashes }) =>
          Effect.sync(() => {
            const take = (tag: string) => {
              const outcome = outcomes.get(`${String(hashes)}:${tag}`);
              assert.isDefined(outcome);
              if (outcome === undefined) throw new Error(`Missing ${tag}`);
              return assertOutcome(outcome);
            };
            const litOk = take("litOk");
            assert.strictEqual(litOk.exitCode, 0, litOk.output);
            const litDecoded = decodeReport(litOk.output);
            assert.isTrue(Result.isSuccess(litDecoded), litOk.output);
            if (Result.isSuccess(litDecoded))
              assert.strictEqual(litDecoded.success.acceptedAxiomUseCount, 2);
            const litOnly = take("litOnly");
            assert.strictEqual(
              litOnly.exitCode,
              hashes ? 1 : 2,
              litOnly.output
            );
            assert.include(litOnly.output, "axiom dependency: Own.good");
            const litOnlyDecoded = decodeReport(litOnly.output);
            assert.isTrue(Result.isSuccess(litOnlyDecoded), litOnly.output);
            if (Result.isSuccess(litOnlyDecoded))
              assert.deepStrictEqual(litOnlyDecoded.success.acceptedAxiomUses, [
                { declaration: "litStar", axiom: "Own.«*»" },
              ]);
            const stale = take("stale");
            assert.strictEqual(stale.exitCode, 1, stale.output);
            assert.include(
              stale.output,
              "Invalid or unused --allow-axiom: Own.old"
            );
            const result = take("result");
            assert.strictEqual(result.exitCode, 1, result.output);
            const decoded = decodeReport(result.output);
            assert.isTrue(Result.isSuccess(decoded), result.output);
            if (Result.isSuccess(decoded)) {
              const r = decoded.success;
              assert.deepStrictEqual(r.unusedAllowAxioms, unused);
              assert.deepStrictEqual(r.acceptedAxiomUses, [
                { declaration: "accepted", axiom: "Own.good" },
              ]);
              assert.strictEqual(r.acceptedAxiomUseCount, 1);
              const errors = r.errors ?? [];
              for (const name of [...rejected, "Own.goodExtra"])
                assert.isTrue(
                  Arr.some(errors, (e) =>
                    Str.endsWith(`axiom dependency: ${name}`)(e)
                  ),
                  result.output
                );
              for (const name of [
                "Own.changed",
                "Own.indirect",
                "Own.ctorAx",
                "Own.fieldAx",
              ])
                assert.include(
                  errors,
                  `SILENT_WEAKENING ${name}: axiom modified`
                );
              assert.include(errors, "SILENT_WEAKENING Own.fresh: new axiom");
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(verdict.runs, 2);
    })
  );
