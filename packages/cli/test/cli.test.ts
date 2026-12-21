import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import { CheckReport, GateReport, leanLibRoots } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { bin, CONFIG_ONLY, REPO, run, tree } from "./cli-test-helpers.ts";

const report = (out: string) =>
  S.decodeSync(S.fromJsonString(CheckReport))(out);
const gateReport = (out: string) =>
  S.decodeSync(S.fromJsonString(GateReport))(out);
const tierOf = (r: CheckReport, tier: string) => {
  const hit = A.findFirst(r.tiers, (t) => t.tier === tier);
  return hit._tag === "Some" ? hit.value : assert.fail(`missing ${tier}`);
};

const transcript = C.sealWitnessTranscript({
  claimHash: "c",
  events: [
    {
      claimHash: "c",
      input: "x",
      beforeOutcome: "0",
      afterOutcome: "1",
      verdict: "intended",
      source: "kernel-verified",
      status: "proven",
    },
  ],
});
const spec = C.sha256Digest("spec");
const attest = (
  kernelId: string,
  toolchain: string,
  verdict: C.QuorumCheckerVerdict = "accept"
): C.KernelAttestation => ({ kernelId, verdict, specHash: spec, toolchain });
const quorum: C.KernelQuorumInput = {
  specHash: spec,
  policy: {
    allowedKernels: [
      { kernelId: "k1", kernelFamily: "f1", toolchain: "t1" },
      { kernelId: "k2", kernelFamily: "f2", toolchain: "t2" },
    ],
    minDistinctKernels: 2,
  },
  layers: {
    primary: "passed",
    vacuity: "passed",
    mutantScore: 9,
    mutantFloor: 8,
  },
  attestations: [attest("k1", "t1"), attest("k2", "t2")],
};
const gateInputs = { transcript, quorum } as const;
const gateFile = (value: unknown) => {
  const root = tree({ "input.json": JSON.stringify(value) });
  return join(root, "input.json");
};
const VerdictView = S.Struct({
  accepted: S.Boolean,
  refusals: S.Array(S.Struct({ check: S.String, reason: S.String })),
});
const verdictOf = (input: unknown) => S.decodeUnknownSync(VerdictView)(input);

describe("proofseam check", () => {
  it.effect("reports zero-tier repos, config, and symlinked cwd", () =>
    E.gen(function* () {
      const root = tree({
        "package.json": '{"name":"ts-only","type":"module"}\n',
        "src/index.ts": "export const one = 1;\n",
      });
      const out = report(
        (yield* run(["check", "--cwd", root, "--json"])).output
      );
      assert.isTrue(out.ok);
      assert.deepStrictEqual(out.ran, []);
      assert.deepStrictEqual(out.tiers, []);
      assert.isNull(out.config);
      const configured = tree({ "proofseam.json": CONFIG_ONLY });
      const direct = yield* run(["check", "--cwd", configured, "--json"]);
      assert.strictEqual(report(direct.output).config, "proofseam.json");
      const link = join(tree({}), "repo-link");
      fs.symlinkSync(configured, link, "dir");
      const linked = yield* run(["check", "--cwd", link, "--json"]);
      assert.strictEqual(report(linked.output).config, "proofseam.json");
    })
  );

  it.effect("fails closed on config errors, symlinks, escapes, and usage", () =>
    E.gen(function* () {
      for (const [config, message] of [
        ["{", "Invalid config"],
        ['{"version":1,"extra":true}', "excess property"],
      ] as const) {
        const root = tree({ "proofseam.json": config });
        const err = yield* E.flip(run(["check", "--cwd", root, "--json"]));
        assert.strictEqual(err.code, "config", config);
        assert.isTrue(Str.includes(message)(err.message), err.message);
      }
      assert.strictEqual(
        (yield* E.flip(run(["check", "--bogus"]))).code,
        "usage"
      );
      const outside = tree({ "proofseam.json": CONFIG_ONLY });
      const linked = tree({});
      fs.symlinkSync(
        join(outside, "proofseam.json"),
        join(linked, "proofseam.json")
      );
      const sym = yield* E.flip(run(["check", "--cwd", linked, "--json"]));
      assert.strictEqual(sym.code, "config");
      assert.isTrue(Str.includes("must not traverse a symlink")(sym.message));
      const parent = tree({ "outside.json": CONFIG_ONLY, "inner/a.ts": "" });
      const inner = join(parent, "inner");
      const escape = yield* E.flip(
        run(["check", "--cwd", inner, "--config", "../outside.json"])
      );
      assert.strictEqual(escape.code, "config");
      assert.isTrue(Str.includes("Config escapes --cwd")(escape.message));
      const inside = yield* run([
        "check",
        "--cwd",
        parent,
        "--config",
        "outside.json",
      ]);
      assert.strictEqual(inside.check?.config, "outside.json");
    })
  );

  it.effect("runs witness tier only when configured", () =>
    E.gen(function* () {
      const clean = tree({
        "proofseam.json": '{"version":1,"witness":{}}',
        "src/a.ts": "export const a = 1;\n",
      });
      assert.deepStrictEqual(
        report((yield* run(["check", "--cwd", clean, "--json"])).output).ran,
        ["witness"]
      );
      const dirty = tree({
        "proofseam.json": '{"version":1,"witness":{}}',
        "src/a.ts": "export const a = Math.random();\n",
      });
      const bad = yield* run(["check", "--cwd", dirty, "--json"]);
      assert.strictEqual(bad.exitCode, 2);
      assert.isTrue(
        Str.includes("PROOFSEAM_NONDETERMINISM")(
          tierOf(report(bad.output), "witness").summary
        )
      );
    })
  );
});

describe("proofseam gate", () => {
  it.effect("accepts valid gates and rejects bad verdicts", () =>
    E.gen(function* () {
      for (const [gate, input] of Rec.toEntries(gateInputs)) {
        const file = gateFile(input);
        const r = yield* run(["gate", gate, file, "--json"]);
        const out = gateReport(r.output);
        assert.strictEqual(r.exitCode, 0, gate);
        assert.isTrue(out.ok && out.error === null);
        assert.deepStrictEqual(verdictOf(out.verdict), {
          accepted: true,
          refusals: [],
        });
      }
      const bad = {
        ...transcript,
        headHash: C.sha256Digest("broken"),
      };
      const r = yield* run(["gate", "transcript", gateFile(bad)]);
      assert.strictEqual(r.exitCode, 2);
      assert.isFalse(verdictOf(gateReport(r.output).verdict).accepted);
    })
  );

  it("reads stdin with dash or no INPUT", () => {
    const input = JSON.stringify(transcript);
    const dashed = bin({ args: ["gate", "transcript", "-"], input });
    assert.strictEqual(dashed.status, 0, dashed.stderr);
    assert.isTrue(gateReport(dashed.stdout).ok);
    const implicit = bin({ args: ["gate", "transcript"], input });
    assert.strictEqual(implicit.stdout, dashed.stdout);
  });
});

describe("leanLibRoots", () => {
  it("reads [[lean_lib]] roots and names", () => {
    assert.deepStrictEqual(
      leanLibRoots(
        fs.readFileSync(join(REPO, "lean", "lakefile.toml"), "utf8")
      ),
      ["proofseam"]
    );
  });
});
