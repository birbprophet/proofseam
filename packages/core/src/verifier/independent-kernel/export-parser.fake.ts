import { assert, it } from "@effect/vitest";
import { checkTape, encodeTape } from "@milkenjoyer/formal/mbt";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { bind, h, HDR } from "./fixtures.fake.ts";

export const registerExportParserTests = (): void => {
  it.effect(
    "parses all export row shapes with isolated memoized DAG hashes and tamper-checked reuse",
    () =>
      Effect.gen(function* () {
        const hdr = Str.slice(0, -1)(HDR);
        const baseLines = [
          hdr,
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
        const inductiveLine =
          '{"inductive":{"ctors":[{"cidx":0,"induct":5,"isUnsafe":false,"levelParams":[],"name":6,"numFields":0,"numParams":0,"type":1}],"recs":[{"all":[5],"isUnsafe":false,"k":false,"levelParams":[],"name":7,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":6,"nfields":0,"rhs":0}],"type":1}],"types":[{"all":[5],"ctors":[6],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":5,"numIndices":0,"numNested":0,"numParams":0,"type":1}]}}';
        const pack = (lines: ReadonlyArray<string>) =>
          bind(`${Arr.join(lines, "\n")}\n`);
        const good = pack([
          ...baseLines,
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
        mutable.expectedDigest = h("wrong");
        assert.isFalse(Q.validateLeanExportArtifact(mutable));
        const dupLp = pack([
          ...baseLines,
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
          '{"ie":17,"mdata":{"data":{"\\ud800":"v"},"expr":0}}',
          '{"ie":17,"mdata":{"data":{"\\udfff":"v"},"expr":0}}',
          '{"ie":17,"__proto__":0}',
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[],"name":8,"safety":"safe","type":1,"value":0},"thm":{"all":[8],"levelParams":[],"name":8,"type":1,"value":0}}',
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[],"levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"def": {"all":[8],"hints":"abbrev","levelParams":[],"name":8,"safety":"safe","type":1,"value":0}}',
          '{"in":12,"str":{"pre":0,"str":"bad.dot"}}',
          '{"il":6,"param":99}',
          '{"thm":{"all":[10],"levelParams":[],"name":10,"type":16,"value":0}}',
        ];
        const def8Line =
          '{"def":{"all":[8],"hints":"abbrev","levelParams":[2],"name":8,"safety":"safe","type":1,"value":0}}';
        const mdataTrailing =
          '{"thm":{"all":[10],"levelParams":[],"name":10,"type":17,"value":0}}';
        for (const validMdata of [
          '{"ie":17,"mdata":{"data":{},"expr":0}}',
          '{"ie":17,"mdata":{"data":{"k":null},"expr":0}}',
          '{"ie":17,"mdata":{"data":{"k":"v"},"expr":0}}',
        ]) {
          const art = pack([
            ...baseLines,
            inductiveLine,
            validMdata,
            def8Line,
            mdataTrailing,
          ]);
          assert.isDefined(
            Q.parseLeanExportArtifact({ artifact: art, collectIndex: true })
          );
          assert.isDefined(
            Q.parseLeanExportArtifact({ artifact: art, collectIndex: false })
          );
        }
        const mdataCompleteCases: ReadonlyArray<string> = [
          '{"ie":17,"mdata":{"data":{"":"v"},"expr":0}}',
          '{"ie":17,"mdata":{"data":{"\\ud800":"v"},"expr":0}}',
          '{"ie":17,"mdata":{"data":{"\\udfff":"v"},"expr":0}}',
          '{"ie":17,"natVal":"01"}',
          '{"ie":17,"lam":{"name":0,"type":1,"body":0,"binderInfo":"bad"}}',
          '{"ie":17,"letE":{"name":0,"type":1,"value":0,"body":0,"nondep":"true"}}',
          '{"ie":17,"__proto__":0}',
        ];
        for (const i of Arr.range(0, mdataCompleteCases.length - 1)) {
          const res = yield* checkTape({
            token: encodeTape([i]),
            gen: (t) =>
              Arr.getUnsafe(
                mdataCompleteCases,
                t.int(0, mdataCompleteCases.length - 1)
              ),
            prop: (bad) =>
              Effect.sync(() => {
                const art = pack([
                  ...baseLines,
                  inductiveLine,
                  bad,
                  def8Line,
                  mdataTrailing,
                ]);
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
        for (const i of Arr.range(0, badRows.length - 1)) {
          const res = yield* checkTape({
            token: encodeTape([i]),
            gen: (t) => Arr.getUnsafe(badRows, t.int(0, badRows.length - 1)),
            prop: (bad) =>
              Effect.sync(() => {
                const art = pack([...baseLines, inductiveLine, bad]);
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
};
