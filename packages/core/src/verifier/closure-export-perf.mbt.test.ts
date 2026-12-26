import { assert, describe, it } from "@effect/vitest";
import { checkTape, encodeTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as SI from "@proofseam/core/verifier/statement-inspect";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const sortUnique = (xs: ReadonlyArray<string>) =>
  Arr.dedupe(Arr.sort(xs, Order.String));

const refClosureHash = (input: {
  readonly toolchain: string;
  readonly name: string;
  readonly levelParams: ReadonlyArray<string>;
  readonly rawType: string;
  readonly axioms: ReadonlyArray<string>;
  readonly definitions: ReadonlyArray<SI.StatementClosureEntry>;
}): C.Sha256Digest =>
  C.sha256Digest(
    C.canonicalJson({
      schema: "statement-inspect-closure/1",
      toolchain: input.toolchain,
      theorem: {
        name: input.name,
        levelParams: [...input.levelParams],
        rawType: input.rawType,
        axioms: sortUnique(input.axioms),
      },
      definitions: Arr.map(
        Arr.sortWith(input.definitions, (d) => d.name, Order.String),
        (d) => ({
          name: d.name,
          module: d.module,
          kind: d.kind,
          levelParams: [...d.levelParams],
          rawType: d.rawType,
          rawValue: d.rawValue,
          axioms: sortUnique(d.axioms),
          references: sortUnique(d.references),
        })
      ),
    })
  );

const HDR = JSON.stringify({
  meta: {
    exporter: { name: "lean4export", version: "3.1.0" },
    format: { version: "3.1.0" },
    lean: {
      version: "4.36.0",
      githash: "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
    },
  },
});

const bind = (lines: ReadonlyArray<string>): Q.LeanExportArtifact => {
  const payload = `${Arr.join(lines, "\n")}\n`;
  return { payload, expectedDigest: C.sha256Digest(payload) };
};

const baseLines = (): Array<string> => [
  HDR,
  '{"in":1,"str":{"pre":0,"str":"M"}}',
  '{"in":2,"str":{"pre":1,"str":"u"}}',
  '{"in":3,"str":{"pre":1,"str":"v"}}',
  '{"in":4,"num":{"pre":1,"i":0}}',
  '{"in":5,"str":{"pre":1,"str":"T"}}',
  '{"in":6,"str":{"pre":1,"str":"c"}}',
  '{"in":7,"str":{"pre":1,"str":"r"}}',
  '{"in":8,"str":{"pre":1,"str":"d1"}}',
  '{"in":9,"str":{"pre":1,"str":"d2"}}',
  '{"in":10,"str":{"pre":1,"str":"t1"}}',
  '{"in":11,"str":{"pre":1,"str":"t2"}}',
  '{"il":1,"succ":0}',
  '{"il":2,"param":2}',
  '{"il":3,"param":3}',
  '{"il":4,"max":[1,2]}',
  '{"il":5,"imax":[2,3]}',
  '{"ie":0,"sort":0}',
  '{"ie":1,"sort":1}',
  '{"ie":2,"sort":2}',
  '{"ie":3,"sort":3}',
  '{"ie":4,"bvar":0}',
  '{"ie":5,"const":{"name":8,"us":[4]}}',
  '{"ie":6,"app":{"fn":1,"arg":0}}',
  '{"ie":7,"lam":{"name":4,"type":1,"body":4,"binderInfo":"implicit"}}',
  '{"ie":8,"forallE":{"name":4,"type":1,"body":4,"binderInfo":"strictImplicit"}}',
  '{"ie":9,"letE":{"name":4,"type":1,"value":0,"body":4,"nondep":true}}',
  '{"ie":10,"proj":{"typeName":5,"idx":0,"struct":0}}',
  '{"ie":11,"natVal":"42"}',
  '{"ie":12,"strVal":"ok"}',
  '{"ie":13,"mdata":{"data":{"k":"v"},"expr":2}}',
  '{"ie":14,"app":{"fn":13,"arg":3}}',
  '{"ie":15,"lam":{"name":0,"type":2,"body":3,"binderInfo":"instImplicit"}}',
  '{"ie":16,"sort":5}',
];

describe("verifier closure hash and export parser equivalence", () => {
  it.effect(
    "matches canonical transitive closure hashes across random shared DAGs",
    () =>
      Effect.gen(function* () {
        const res = yield* checkTape({
          runs: 60,
          gen: (t) => {
            const defCount = t.int(1, 10);
            const thmCount = t.int(2, 6);
            const flip = () => t.int(0, 1) === 1;
            const names = Arr.map(Arr.range(0, defCount - 1), (i) =>
              i === 0 ? 'Mod."q"\\d' : `Mod.d${String(i)}`
            );
            const defs: Array<SI.StatementClosureEntry> = Arr.map(
              names,
              (name, i) => {
                const refs =
                  i + 1 < defCount
                    ? Arr.map(
                        Arr.filter(Arr.range(i + 1, defCount - 1), () =>
                          flip()
                        ),
                        (j) => names[j] ?? ""
                      )
                    : [];
                let axs: Array<string> = [];
                const axPick = t.int(0, 2);
                if (axPick === 0)
                  axs = ["propext", "Classical.choice", "propext"];
                else if (axPick === 1) axs = ["Quot.sound"];
                return {
                  name,
                  module: "Mod",
                  kind: flip() ? "def" : "abbrev",
                  levelParams: flip() ? ["u", "v"] : [],
                  elaboratedType: "Prop",
                  rawType: `F(S(${String(i)}),S(0))`,
                  elaboratedValue: flip() ? "val" : null,
                  rawValue: flip() ? `C(X${String(i)},[])` : null,
                  axioms: axs,
                  references: refs,
                };
              }
            );
            const sharedRoot = names[0];
            const thms = Arr.map(Arr.range(0, thmCount - 1), (i) => ({
              name: `Mod.t${String(i)}`,
              module: "Mod",
              levelParams: flip() ? ["u"] : [],
              elaboratedType: "Prop",
              rawType: `C(T${String(i)},[])`,
              axioms: flip() ? ["Quot.sound", "propext"] : [],
              directReferences:
                i < 2 || defCount === 1
                  ? [sharedRoot]
                  : [names[t.int(0, defCount - 1)] ?? sharedRoot],
            }));
            return { defs, thms };
          },
          prop: ({ defs, thms }) =>
            Effect.sync(() => {
              const nonce = "EQV";
              const lines = [
                `${nonce}:START:4.36.0`,
                `${nonce}:MOD:Mod`,
                ...Arr.map(thms, (th) => `${nonce}:THM:${JSON.stringify(th)}`),
                ...Arr.map(defs, (d) => `${nonce}:DEF:${JSON.stringify(d)}`),
                `${nonce}:END`,
              ];
              const parsed = SI.parseStatementInspectorOutput({
                output: `${Arr.join(lines, "\n")}\n`,
                nonce,
                expectedVersion: "4.36.0",
                toolchain: "leanprover/lean4:v4.36.0",
                moduleName: "Mod",
                specHash: C.sha256Digest("spec"),
                closureModules: ["Mod"],
                stdAllowedPrefixes: [],
                sandbox: "none",
                memGuard: "none",
              });
              assert.isTrue(Result.isSuccess(parsed));
              if (Result.isFailure(parsed)) return;
              const byName = new Map(
                Arr.map(parsed.success.closure, (d) => [d.name, d] as const)
              );
              for (const thm of parsed.success.theorems) {
                const subDefs = Arr.map(thm.closureNames, (n) => {
                  const found = byName.get(n);
                  assert.isDefined(found);
                  return found;
                });
                const expected = refClosureHash({
                  toolchain: "leanprover/lean4:v4.36.0",
                  name: thm.name,
                  levelParams: thm.levelParams,
                  rawType: thm.rawType,
                  axioms: thm.axioms,
                  definitions: subDefs,
                });
                assert.strictEqual(thm.transitiveClosureHash, expected);
                assert.strictEqual(
                  SI.computeTransitiveClosureHash({
                    toolchain: "leanprover/lean4:v4.36.0",
                    name: thm.name,
                    levelParams: thm.levelParams,
                    rawType: thm.rawType,
                    axioms: thm.axioms,
                    definitions: subDefs,
                  }),
                  expected
                );
              }
              assert.strictEqual(
                parsed.success.reportDigest,
                SI.computeStatementReportDigest(parsed.success)
              );
              const d0 = defs[0];
              if (d0 !== undefined) {
                const h1 = SI.computeTransitiveClosureHash({
                  toolchain: "leanprover/lean4:v4.36.0",
                  name: "Mod.t0",
                  levelParams: [],
                  rawType: "S(0)",
                  axioms: [],
                  definitions: [d0],
                });
                const h2 = SI.computeTransitiveClosureHash({
                  toolchain: "leanprover/lean4:v4.36.0",
                  name: "Mod.t0",
                  levelParams: [],
                  rawType: "S(0)",
                  axioms: [],
                  definitions: [{ ...d0, rawType: `${d0.rawType}!` }],
                });
                assert.notStrictEqual(h1, h2);
              }
            }),
        });
        assert.strictEqual(res._tag, "Passed", JSON.stringify(res));
      })
  );

  it.effect(
    "parses all export row shapes with isolated memoized DAG hashes and tamper-checked reuse",
    () =>
      Effect.gen(function* () {
        const inductiveLine =
          '{"inductive":{"ctors":[{"cidx":0,"induct":5,"isUnsafe":false,"levelParams":[],"name":6,"numFields":0,"numParams":0,"type":1}],"recs":[{"all":[5],"isUnsafe":false,"k":false,"levelParams":[],"name":7,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":6,"nfields":0,"rhs":0}],"type":1}],"types":[{"all":[5],"ctors":[6],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":5,"numIndices":0,"numNested":0,"numParams":0,"type":1}]}}';
        const good = bind([
          ...baseLines(),
          inductiveLine,
          '{"def":{"all":[8],"hints":{"regular":1},"levelParams":[2],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"def":{"all":[9],"hints":"abbrev","levelParams":[2,3],"name":9,"safety":"safe","type":15,"value":16}}',
          '{"thm":{"all":[10],"levelParams":[2,3],"name":10,"type":14,"value":0}}',
          '{"thm":{"all":[11],"levelParams":[3,2],"name":11,"type":14,"value":0}}',
        ]);
        const idx = Q.parseLeanExportArtifact({
          artifact: good,
          collectIndex: true,
        });
        assert.isDefined(idx);
        const t1 = idx.decls.get("M.t1");
        const t2 = idx.decls.get("M.t2");
        assert.isDefined(t1);
        assert.isDefined(t2);
        assert.isTrue(t1.kind === "thm" && t2.kind === "thm");
        if (t1.kind === "thm" && t2.kind === "thm")
          assert.notStrictEqual(t1.typeDigest, t2.typeDigest);
        assert.isTrue(Object.isFrozen(t1));
        assert.isTrue(Object.isFrozen(t1.deps));
        idx.theorems.add("M.forged");
        idx.axioms.add("sorryAx");
        idx.decls.clear();
        const slim = Q.parseLeanExportArtifact({
          artifact: good,
          collectIndex: false,
        });
        assert.isDefined(slim);
        assert.strictEqual(slim.decls.size, 0);
        assert.isFalse(slim.theorems.has("M.forged"));
        assert.isFalse(slim.axioms.has("sorryAx"));
        assert.isTrue(
          Q.compareLeanExportStatements({
            actual: good,
            expected: { ...good },
          }).ok
        );
        const mutable = {
          payload: good.payload,
          expectedDigest: good.expectedDigest,
        };
        assert.isTrue(Q.validateLeanExportArtifact(mutable));
        mutable.payload = Str.replace('"42"', '"43"')(mutable.payload);
        assert.isFalse(Q.validateLeanExportArtifact(mutable));
        mutable.payload = good.payload;
        mutable.expectedDigest = C.sha256Digest("wrong");
        assert.isFalse(Q.validateLeanExportArtifact(mutable));
        const dupLp = bind([
          ...baseLines(),
          inductiveLine,
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[2,2],"name":8,"safety":"safe","type":1,"value":0}}',
        ]);
        assert.isTrue(Q.validateLeanExportArtifact(dupLp));
        assert.isUndefined(
          Q.parseLeanExportArtifact({ artifact: dupLp, collectIndex: true })
        );
        const badRows: ReadonlyArray<string> = [
          '{"def":{"all":[8],"hints":{"regular":-1},"levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"def":{"all":[8],"hints":{"regular":1.5},"levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"def":{"all":[8],"hints":{"regular":100000000000000000000},"levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[],"name":8,"safety":"unsafe","type":1,"value":0}}',
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[],"name":8,"safety":"safe","type":1,"value":0,"extra":1}}',
          '{"ie":17,"natVal":"01"}',
          '{"ie":17,"lam":{"name":0,"type":1,"body":0,"binderInfo":"bad"}}',
          '{"ie":17,"letE":{"name":0,"type":1,"value":0,"body":0,"nondep":"true"}}',
          '{"ie":17,"mdata":{"data":{"":"v"},"expr":0}}',
          '{"ie":17,"__proto__":0}',
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[],"name":8,"safety":"safe","type":1,"value":0},"thm":{"all":[8],"levelParams":[],"name":8,"type":1,"value":0}}',
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[],"levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"def": {"all":[8],"hints":"abbrev","levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"in":12,"str":{"pre":0,"str":"bad.dot"}}',
          '{"il":6,"param":99}',
          '{"thm":{"all":[10],"levelParams":[],"name":10,"type":16,"value":0}}',
        ];
        for (const i of Arr.range(0, badRows.length - 1)) {
          const res = yield* checkTape({
            token: encodeTape([i]),
            gen: (t) => Arr.getUnsafe(badRows, t.int(0, badRows.length - 1)),
            prop: (bad) =>
              Effect.sync(() => {
                const art = bind([...baseLines(), inductiveLine, bad]);
                assert.isUndefined(
                  Q.parseLeanExportArtifact({
                    artifact: art,
                    collectIndex: true,
                  })
                );
                assert.isUndefined(
                  Q.parseLeanExportArtifact({
                    artifact: art,
                    collectIndex: false,
                  })
                );
              }),
          });
          assert.strictEqual(res._tag, "Passed", JSON.stringify(res));
        }
      })
  );
});
