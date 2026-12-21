import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import { CheckReport, GateReport, leanLibRoots } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import * as H from "./cli-test-helpers.ts";

const rep = H.decJson(CheckReport);
const gRep = H.decJson(GateReport);
const vOf = S.decodeUnknownSync(
  S.Struct({
    accepted: S.Boolean,
    refusals: S.Array(S.Struct({ check: S.String, reason: S.String })),
  })
);
const tier = (r: CheckReport, name: string) => {
  const h = A.findFirst(r.tiers, (t) => t.tier === name);
  return h._tag === "Some" ? h.value : assert.fail(`missing ${name}`);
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
  attestations: [
    { kernelId: "k1", verdict: "accept", specHash: spec, toolchain: "t1" },
    { kernelId: "k2", verdict: "accept", specHash: spec, toolchain: "t2" },
  ],
};

describe("proofseam check", () => {
  it.effect("reports zero-tier repos, config, and symlinked cwd", () =>
    E.gen(function* () {
      const root = H.tree({
        "package.json": '{"name":"ts-only","type":"module"}\n',
        "src/index.ts": "export const one = 1;\n",
      });
      const out = rep(
        (yield* H.run(["check", "--cwd", root, "--json"])).output
      );
      H.ok(out.ok && out.config === null);
      H.deq([out.ran, out.tiers], [[], []]);
      const cfg = H.tree({ "proofseam.json": H.CONFIG_ONLY });
      H.eq(
        rep((yield* H.run(["check", "--cwd", cfg, "--json"])).output).config,
        "proofseam.json"
      );
      const lnk = join(H.tree({}), "repo-link");
      fs.symlinkSync(cfg, lnk, "dir");
      H.eq(
        rep((yield* H.run(["check", "--cwd", lnk, "--json"])).output).config,
        "proofseam.json"
      );
    })
  );

  it.effect("fails closed on bad configs, symlinks, escapes, and usage", () =>
    E.gen(function* () {
      for (const [cfg, sub] of [
        ["{", "Invalid config"],
        ['{"version":1,"extra":true}', "excess property"],
      ] as const) {
        const e = yield* E.flip(
          H.run(["check", "--cwd", H.tree({ "proofseam.json": cfg }), "--json"])
        );
        assert.isTrue(
          e.code === "config" && H.has({ s: e.message, sub }),
          e.message
        );
      }
      H.eq((yield* E.flip(H.run(["check", "--bogus"]))).code, "usage");
      const out = H.tree({ "proofseam.json": H.CONFIG_ONLY });
      const lnk = H.tree({});
      fs.symlinkSync(join(out, "proofseam.json"), join(lnk, "proofseam.json"));
      const sym = yield* E.flip(H.run(["check", "--cwd", lnk, "--json"]));
      H.ok(
        sym.code === "config" &&
          H.has({ s: sym.message, sub: "must not traverse a symlink" })
      );
      const p = H.tree({ "outside.json": H.CONFIG_ONLY, "inner/a.ts": "" });
      const esc = yield* E.flip(
        H.run([
          "check",
          "--cwd",
          join(p, "inner"),
          "--config",
          "../outside.json",
        ])
      );
      H.ok(
        esc.code === "config" &&
          H.has({ s: esc.message, sub: "Config escapes --cwd" })
      );
      H.eq(
        (yield* H.run(["check", "--cwd", p, "--config", "outside.json"])).check
          ?.config,
        "outside.json"
      );
    })
  );

  it.effect("runs witness tier only when configured", () =>
    E.gen(function* () {
      const clean = H.tree({
        "proofseam.json": '{"version":1,"witness":{}}',
        "src/a.ts": "export const a = 1;\n",
      });
      H.deq(
        rep((yield* H.run(["check", "--cwd", clean, "--json"])).output).ran,
        ["witness"]
      );
      const dirty = H.tree({
        "proofseam.json": '{"version":1,"witness":{}}',
        "src/a.ts": "export const a = Math.random();\n",
      });
      const bad = yield* H.run(["check", "--cwd", dirty, "--json"]);
      H.ok(
        bad.exitCode === 2 &&
          H.has({
            s: tier(rep(bad.output), "witness").summary,
            sub: "PROOFSEAM_NONDETERMINISM",
          })
      );
    })
  );
});

describe("proofseam gate", () => {
  it.effect("accepts valid gates and rejects bad verdicts", () =>
    E.gen(function* () {
      for (const [gate, value] of Rec.toEntries({ transcript, quorum })) {
        const r = yield* H.run([
          "gate",
          gate,
          H.writeJson({ root: H.tree({}), rel: "i.json", value }),
          "--json",
        ]);
        const out = gRep(r.output);
        assert.isTrue(r.exitCode === 0 && out.ok && out.error === null, gate);
        H.deq(vOf(out.verdict), { accepted: true, refusals: [] });
      }
      const bad = { ...transcript, headHash: C.sha256Digest("broken") };
      const r = yield* H.run([
        "gate",
        "transcript",
        H.writeJson({ root: H.tree({}), rel: "i.json", value: bad }),
      ]);
      H.ok(r.exitCode === 2 && !vOf(gRep(r.output).verdict).accepted);
    })
  );

  it("reads stdin with dash or no INPUT", () => {
    const input = JSON.stringify(transcript);
    const d = H.bin({ args: ["gate", "transcript", "-"], input });
    assert.isTrue(d.status === 0 && gRep(d.stdout).ok, d.stderr);
    H.eq(H.bin({ args: ["gate", "transcript"], input }).stdout, d.stdout);
  });
});

describe("leanLibRoots", () => {
  it("reads [[lean_lib]] roots and names", () => {
    assert.deepStrictEqual(
      leanLibRoots(
        fs.readFileSync(join(H.REPO, "lean", "lakefile.toml"), "utf8")
      ),
      ["proofseam"]
    );
  });
});
