import { join } from "node:path";

import { assert, it } from "@effect/vitest";
import { sha256Digest } from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { H, decodeReport } from "./helpers.ts";

const { diff, diffPaths: dP, eq, wf, withTempDir, witnessErr, writePair } = H;
const src = "theorem t : 1 = 1 := rfl\n";
const V1 = "proofseam:lean-source/1";
const c2 = { concurrency: 2 } as const;
const st = (r: W.StatementImmutabilityReport, n: string) =>
  A.filter(r.entries, (x) => x.name === n)[0];

it.live("keeps source hashes independent of comparison partner", () =>
  withTempDir("witness-tree-", (dir) =>
    E.gen(function* () {
      const [a, b] = [join(dir, "a"), join(dir, "b")];
      for (const d of [a, b]) wf(join(d, "A.lean"), src);
      const s0 = yield* dP(a, b);
      eq(s0.sourceHashVersion, V1);
      wf(join(b, "B.lean"), "");
      const [ex, rev] = yield* E.all([dP(a, b), dP(b, a)], c2);
      eq(
        `${ex.sourceHashVersion}/${ex.baseHash === s0.baseHash}/${ex.baseHash !== ex.headHash}/${ex.baseHash === rev.headHash}/${ex.headHash === rev.baseHash}`,
        `${V1}/true/true/true/true`
      );
      wf(join(b, "B.lean"), "theorem extra : True := trivial\n");
      const ne = yield* dP(a, b);
      eq(
        `${ne.sourceHashVersion}/${ne.baseHash === s0.baseHash}/${ne.headHash !== s0.headHash}/${ne.headHash !== ex.headHash}`,
        `${V1}/true/true/true`
      );
      const cli = yield* W.runCli([a, b, "--json"]);
      const dc = yield* decodeReport(cli.output);
      eq(
        `${cli.exitCode}/${dc.sourceHashVersion}/${dc.baseHash === ne.baseHash}/${dc.headHash === ne.headHash}`,
        `0/${V1}/true/true`
      );
      const sg = yield* diff(src, src);
      eq(sg.baseHash, sha256Digest(src));
      assert.isUndefined(sg.sourceHashVersion);
      const { sourceHashVersion: _, ...leg } = sg;
      assert.isUndefined(
        (yield* S.decodeEffect(W.WitnessReport)(leg)).sourceHashVersion
      );
      eq(
        (yield* S.decodeEffect(W.WitnessReport)({
          ...leg,
          sourceHashVersion: V1,
        })).sourceHashVersion,
        V1
      );
      eq(
        (yield* E.exit(
          S.decodeUnknownEffect(W.WitnessReport)({
            ...leg,
            sourceHashVersion: "proofseam:lean-source/2",
          })
        ))._tag,
        "Failure"
      );
    })
  )
);

it.live("filters entries without changing direction and shows gate help", () =>
  withTempDir("witness-immut-", (dir) =>
    E.gen(function* () {
      const [baseSource, headSource] = [
        `${src}theorem gone : 2 = 2 := rfl\n`,
        `${src}theorem extra : True := trivial\n`,
      ];
      const [bp, hp] = writePair(dir, baseSource, headSource);
      const im = (theorems?: ReadonlyArray<string>) =>
        W.verifyStatementImmutability({ baseSource, headSource, theorems });
      const c = (xs: ReadonlyArray<string>) =>
        W.runCli([bp, hp, "--immutability", ...xs]);
      const [all, add, rem, miss] = yield* E.all(
        [im(), im(["extra"]), im(["gone"]), E.exit(im(["missing"]))],
        c2
      );
      eq(
        `${all.immutable}/${st(all, "t")?.status}/${st(all, "extra")?.status}/${st(all, "gone")?.status}`,
        "false/unchanged/added/removed"
      );
      eq(
        `${add.immutable}/${add.checkedCount}/${add.entries[0]?.status}/${add.violations.length}/${rem.immutable}/${rem.checkedCount}/${rem.violations[0]?.status}`,
        "true/1/added/0/false/1/removed"
      );
      assert.deepStrictEqual(
        [add.entries[0], rem.entries[0]],
        [st(all, "extra"), st(all, "gone")]
      );
      assert.include(
        witnessErr(miss),
        "Theorem absent from both base and head: missing"
      );
      const [cA, cAd, cRm, cM, cE] = yield* E.all(
        [
          c(["--gate", "--json"]),
          c(["--theorem", "extra", "--gate", "--json"]),
          c(["--theorem", "gone", "--gate", "--json"]),
          E.exit(c(["--theorem", "missing", "--gate", "--json"])),
          E.exit(c(["--theorem", ",", "--gate"])),
        ],
        c2
      );
      eq(
        `${cA.exitCode}/${cAd.exitCode}/${cAd.immutReport?.immutable}/${cRm.exitCode}/${cRm.immutReport?.immutable}`,
        "2/0/true/2/false"
      );
      assert.deepStrictEqual(
        [
          cA.immutReport?.entries,
          cAd.immutReport?.entries,
          cRm.immutReport?.entries,
        ],
        [all.entries, add.entries, rem.entries]
      );
      assert.include(
        witnessErr(cM),
        "Theorem absent from both base and head: missing"
      );
      assert.isTrue(Str.includes("Invalid --theorem")(witnessErr(cE)));
      for (const args of [
        ["--help"],
        ["analyze", "-h"],
        ["explain", "--help"],
      ]) {
        const h = yield* W.runCli(args);
        eq(h.exitCode, 0);
        assert.include(h.output, "--gate");
      }
    })
  )
);
