import { spawnSync } from "node:child_process";
import { homedir } from "node:os";
import { delimiter, join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, it } from "@effect/vitest";
import { sha256Digest } from "@proofseam/core/contract";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const elanHome = process.env["ELAN_HOME"];
const elanBin = join(
  elanHome !== undefined && elanHome !== ""
    ? elanHome
    : join(homedir(), ".elan"),
  "bin"
);
const leanEnv = {
  ...process.env,
  PATH: `${elanBin}${delimiter}${process.env["PATH"] ?? ""}`,
};
const exportWith = (
  flags: ReadonlyArray<string>,
  decls: ReadonlyArray<string>
) => {
  const result = spawnSync(
    "lake",
    ["env", "leanexport", ...flags, "Init", "--", ...decls],
    {
      cwd: fileURLToPath(new URL("../../../../lean", import.meta.url)),
      env: leanEnv,
      encoding: "utf8",
    }
  );
  assert.strictEqual(result.status, 0, result.error?.message ?? result.stderr);
  return result.stdout;
};
const exported = (...decls: ReadonlyArray<string>) => exportWith([], decls);
const bind = (payload: string) => ({
  payload,
  expectedDigest: sha256Digest(payload),
});
const payload = exported("propext");
const artifact = bind(payload);
const required = [
  { kernelId: "a", kernelFamily: "nanoda", toolchain: "lean" },
  { kernelId: "b", kernelFamily: "con-ron", toolchain: "lean" },
];
const a = {
  kernelId: "a",
  verdict: "accept",
  digest: artifact.expectedDigest,
  axioms: ["propext"],
} as const;
const b = { ...a, kernelId: "b" };
const evaluate = (...reports: ReadonlyArray<typeof Q.NanodaReport.Type>) =>
  Q.evaluateNanodaQuorum({ artifact, required, reports });

it("pins strict nanoda JSON and accepts unanimous independent replay", () => {
  assert.deepStrictEqual(
    S.decodeSync(S.fromJsonString(Q.NanodaAxiomConfig))(
      Q.formatNanodaAxiomConfig()
    ),
    {
      permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
      unpermitted_axiom_hard_error: true,
    }
  );
  assert.isTrue(Q.validateLeanExportArtifact(artifact));
  assert.isTrue(
    Q.validateLeanExportArtifact(
      bind(
        exported(
          "id",
          "id_eq",
          "Classical.choice",
          "Quot.sound",
          "Prod.fst",
          "Nat.zero_add",
          "Nat.lt_irrefl"
        )
      )
    )
  );
  assert.strictEqual(evaluate(a, b), "Proven");
  assert.strictEqual(
    Q.evaluateNanodaQuorum({
      artifact,
      required: Arr.map(required, (k) => ({ ...k, kernelFamily: "same" })),
      reports: [a, b],
    }),
    "Inconclusive"
  );
});

it("accepts lean4export --export-mdata output", () => {
  assert.isTrue(
    Q.validateLeanExportArtifact(
      bind(exportWith(["--export-mdata"], ["Nat.lt_irrefl"]))
    )
  );
});

it("rejects prohibited axioms in either source even with two accepts", () => {
  for (const name of ["Lean.ofReduceBool", "sorryAx", "Custom"]) {
    assert.strictEqual(evaluate(a, { ...b, axioms: [name] }), "Rejected");
    assert.isFalse(
      Q.validateLeanExportArtifact(
        bind(Str.replace(payload, '"propext"', `"${name}"`))
      )
    );
  }
  const nested = Str.replace(
    Str.replace(
      payload,
      '{"in":22,"str":{"pre":0,"str":"propext"}}',
      '{"in":22,"str":{"pre":0,"str":"Lean"}}\n{"in":23,"str":{"pre":22,"str":"ofReduceBool"}}'
    ),
    '"name":22',
    '"name":23'
  );
  assert.isFalse(Q.validateLeanExportArtifact(bind(nested)));
  assert.isFalse(Q.validateLeanExportArtifact(bind(exported("sorryAx"))));
});

it("rejects structural corruption even with recomputed digests and matching accepts", () => {
  for (const bad of [
    Str.slice(payload, 0, -2),
    Str.replace(payload, /\{"axiom".*\n$/u, ""),
    Str.replace(payload, '"bvar":1', '"bvar":900'),
    Str.slice(payload, 0, -3) + "\n",
    Str.replace(payload, "lean4export", "other"),
    Str.replace(payload, "3.1.0", "9.0.0"),
    Str.replace(payload, '"ie":0', '"ie":1'),
    Str.replace(payload, '"pre":0', '"pre":999'),
    Str.replace(payload, '"type":89', '"type":900'),
    Str.replace(payload, '"name":22', '"name":-1'),
    Str.replace(payload, '"body":0', '"body":999'),
    Str.replace(payload, '"ctor":4', '"ctor":9'),
    Str.replace(payload, '"sort":0', '"sort":0,"sort":0'),
    Str.replace(payload, '"sort":0', '"sort":0,"unknown":0'),
    Str.replace(payload, '"str":"Iff"', '"str":""'),
  ]) {
    assert.notStrictEqual(bad, payload);
    const broken = bind(bad);
    assert.isFalse(Q.validateLeanExportArtifact(broken), Str.slice(bad, -100));
    assert.strictEqual(
      Q.evaluateNanodaQuorum({
        artifact: broken,
        required,
        reports: [
          { ...a, digest: broken.expectedDigest },
          { ...b, digest: broken.expectedDigest },
        ],
      }),
      "Rejected"
    );
  }
  assert.isFalse(
    Q.validateLeanExportArtifact({
      ...artifact,
      payload: Str.replace(payload, '"Iff"', '"Diff"'),
    })
  );
  assert.strictEqual(
    evaluate(a, { ...b, digest: sha256Digest("") }),
    "Rejected"
  );
});

it("rejects forged permitted axiom types, core inductives, quots, and shadowed names", () => {
  const forgedPropext = Str.replace(
    payload,
    '{"axiom":{"isUnsafe":false,"levelParams":[],"name":22,"type":89}}',
    '{"bvar":0,"ie":90}\n{"forallE":{"binderInfo":"default","body":90,"name":2,"type":0},"ie":91}\n{"axiom":{"isUnsafe":false,"levelParams":[],"name":22,"type":91}}'
  );
  const forgedIff = Str.replace(payload, '"numFields":2', '"numFields":0');
  const forgedEq = Str.replace(payload, '"k":true', '"k":false');
  const shadowed = `${Str.slice(payload, 0, -1)}\n{"thm":{"all":[22],"levelParams":[],"name":22,"type":89,"value":89}}\n`;
  const quotExport = exported("Quot.sound");
  const forgedQuot = Str.replace(
    quotExport,
    /("kind":"type","levelParams":\[\d+\],"name":\d+,"type":)\d+/u,
    "$10"
  );
  for (const [bad, orig] of [
    [forgedPropext, payload],
    [forgedIff, payload],
    [forgedEq, payload],
    [shadowed, payload],
    [forgedQuot, quotExport],
  ] as const) {
    assert.notStrictEqual(bad, orig);
    const broken = bind(bad);
    assert.isFalse(Q.validateLeanExportArtifact(broken), Str.slice(bad, -140));
    assert.strictEqual(
      Q.evaluateNanodaQuorum({
        artifact: broken,
        required,
        reports: [
          { ...a, digest: broken.expectedDigest },
          { ...b, digest: broken.expectedDigest },
        ],
      }),
      "Rejected"
    );
  }
});

it("accepts strVal literals and closed letE and rejects malformed literals, open letE, and dangling proj", () => {
  const header =
    '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}\n';
  const nameRow = '{"in":1,"str":{"pre":0,"str":"s"}}\n';
  const sortRow = '{"ie":0,"sort":0}\n';
  const okStr = `${header}${nameRow}${sortRow}{"ie":1,"strVal":""}\n{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}\n`;
  const badNat = `${header}${nameRow}${sortRow}{"ie":1,"natVal":"01"}\n{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}\n`;
  const openLet = `${header}${nameRow}${sortRow}{"bvar":1,"ie":1}\n{"ie":2,"letE":{"body":1,"name":1,"nondep":false,"type":0,"value":0}}\n{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":2}}\n`;
  const declaredProj = `${header}${nameRow}${sortRow}{"ie":1,"proj":{"idx":0,"struct":0,"typeName":1}}\n{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}\n`;
  const closedLet = `${header}${nameRow}${sortRow}{"bvar":0,"ie":1}\n{"ie":2,"letE":{"body":1,"name":1,"nondep":false,"type":0,"value":0}}\n{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":2}}\n`;
  const danglingProj = `${header}${nameRow}{"in":2,"str":{"pre":0,"str":"Missing"}}\n${sortRow}{"ie":1,"proj":{"idx":0,"struct":0,"typeName":2}}\n{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}\n`;
  assert.isTrue(Q.validateLeanExportArtifact(bind(okStr)));
  assert.isTrue(Q.validateLeanExportArtifact(bind(closedLet)));
  assert.isTrue(Q.validateLeanExportArtifact(bind(declaredProj)));
  assert.isFalse(Q.validateLeanExportArtifact(bind(badNat)));
  assert.isFalse(Q.validateLeanExportArtifact(bind(openLet)));
  assert.isFalse(Q.validateLeanExportArtifact(bind(danglingProj)));
});

it("preserves reject, disagreement, missing and timeout semantics", () => {
  assert.strictEqual(evaluate({ ...a, verdict: "reject" }), "Rejected");
  assert.strictEqual(evaluate(a, { ...b, verdict: "reject" }), "Disagreement");
  assert.strictEqual(evaluate(a), "Inconclusive");
  assert.strictEqual(
    evaluate(a, b, { ...b, verdict: "timeout" }),
    "Inconclusive"
  );
  assert.strictEqual(evaluate(a, { ...b, verdict: "error" }), "Inconclusive");
});

it.effect(
  "invalidates failed acquisition and drops an unavailable warm instance before reuse",
  () =>
    Effect.gen(function* () {
      const events: string[] = [];
      let attempts = 0;
      const replay = yield* Q.makeWasmKernelReplayPool(
        Effect.gen(function* () {
          const id = ++attempts;
          if (id === 1) return yield* Q.CheckerUnavailable.make({});
          let warm = false;
          return {
            replay: () =>
              Effect.gen(function* () {
                events.push(`run ${id}`);
                if (warm) return yield* Q.CheckerUnavailable.make({});
                warm = true;
                return "accept" as const;
              }),
            drop: Effect.sync(() => {
              events.push(`drop ${id}`);
            }),
          };
        })
      );
      assert.strictEqual(yield* replay(bind("")), "reject");
      assert.strictEqual(attempts, 0);
      assert.strictEqual(
        (yield* Effect.flip(replay(artifact)))._tag,
        "CheckerUnavailable"
      );
      assert.strictEqual(yield* replay(artifact), "accept");
      assert.strictEqual(
        (yield* Effect.flip(replay(artifact)))._tag,
        "CheckerUnavailable"
      );
      assert.deepStrictEqual(events, ["run 2", "run 2", "drop 2"]);
      assert.strictEqual(yield* replay(artifact), "accept");
      assert.strictEqual(attempts, 3);
    })
);

it.effect("invalidates cache when instantiation defects", () =>
  Effect.gen(function* () {
    let attempts = 0;
    const replay = yield* Q.makeWasmKernelReplayPool(
      Effect.gen(function* () {
        if (++attempts === 1) return yield* Effect.die("boom");
        return {
          replay: () => Effect.succeed("accept" as const),
          drop: Effect.void,
        };
      })
    );
    const first = yield* Effect.exit(replay(artifact));
    assert.strictEqual(first._tag, "Failure");
    assert.strictEqual(yield* replay(artifact), "accept");
    assert.strictEqual(attempts, 2);
  })
);
