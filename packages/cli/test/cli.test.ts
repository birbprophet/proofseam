import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { dirname, join } from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, describe, it } from "@effect/vitest";
import {
  CheckReport,
  GATE_USAGE,
  GateReport,
  leanLibRoots,
  runCheck,
  runCli,
  TIERS,
} from "@proofseam/cli";
import * as C from "@proofseam/contract";
import { CrateAuditSummary } from "@proofseam/realize/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import * as R from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { CLI, CONFIG_ONLY, REPO, tree } from "./cli-test-helpers.ts";

const bin = (args: ReadonlyArray<string>, cwd = REPO) =>
  spawnSync("bun", [CLI, ...args], {
    encoding: "utf8",
    cwd,
    timeout: 60_000,
  });
const linkInto = (root: string, rel: string, target: string) => {
  fs.mkdirSync(dirname(join(root, rel)), { recursive: true });
  fs.symlinkSync(target, join(root, rel));
};

const STD_LIB =
  "pub fn add(a: u64, b: u64) -> u64 {\n    a.wrapping_add(b)\n}\n";
const selfCheckTree = (config: string) => {
  const root = tree({ "proofseam.json": config });
  fs.mkdirSync(join(root, "rust"));
  for (const rel of ["Cargo.toml", "Cargo.lock"])
    fs.copyFileSync(join(REPO, "rust", rel), join(root, "rust", rel));
  fs.cpSync(
    join(REPO, "rust", "proofseam-core"),
    join(root, "rust", "proofseam-core"),
    { recursive: true }
  );
  return root;
};
const binInput = (args: ReadonlyArray<string>, input: string) =>
  spawnSync("bun", [CLI, ...args], {
    encoding: "utf8",
    cwd: REPO,
    input,
    timeout: 60_000,
  });
const report = (out: string) =>
  S.decodeSync(S.fromJsonString(CheckReport))(out);
const gateReport = (out: string) =>
  S.decodeSync(S.fromJsonString(GateReport))(out);
const tierOf = (r: CheckReport, tier: string) =>
  A.findFirst(r.tiers, (t) => t.tier === tier).pipe((o) =>
    o._tag === "Some" ? o.value : assert.fail(`missing tier ${tier}`)
  );
const SELF_CHECK =
  '{"version":1,"realize":{"crates":[{"path":"rust/proofseam-core"}]}}\n';
const antiTheaterValid: C.AntiTheaterReceipt = {
  premise: [1],
  witness: 1,
  kind: "universal",
  surface: {
    productionEntries: [0],
    calls: [
      [0, 1],
      [1, 2],
    ],
    verifiedFunction: 2,
    verifiedOutputField: 3,
    flows: [
      [3, 4],
      [4, 5],
    ],
    liveSinks: [5],
  },
  ratio: { mutantsKilled: 8, mutantsTotal: 10, minPct: 80 },
  observed: "proven",
  claimed: "proven",
  ledger: {
    entries: [{ id: 1, active: true }],
    differentialWitnesses: [1],
    humanSignOffs: [],
  },
  source: "kernel",
  replayDigest: "abc",
  baseHash: "123",
  headHash: "123",
};
const transcriptValid = C.sealWitnessTranscript({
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
const quorumSpec = C.sha256Digest("spec");
const attest = (
  kernelId: string,
  toolchain: string,
  verdict: C.QuorumCheckerVerdict = "accept"
): C.KernelAttestation => ({
  kernelId,
  verdict,
  specHash: quorumSpec,
  toolchain,
});
const quorumValid: C.KernelQuorumInput = {
  specHash: quorumSpec,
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
const gateInputs = {
  "anti-theater": antiTheaterValid,
  transcript: transcriptValid,
  quorum: quorumValid,
} as const;
const gateFile = (value: unknown) => {
  const root = tree({ "input.json": JSON.stringify(value) });
  return join(root, "input.json");
};
const VerdictView = S.Struct({
  accepted: S.Boolean,
  refusals: S.Array(S.Struct({ check: S.String, reason: S.String })),
});
const verdictOf = (input: unknown) => S.decodeUnknownSync(VerdictView)(input);
const SpecsSubset = S.fromJsonString(
  S.Struct({
    critical: S.Array(S.String),
    specs: S.Record(S.String, S.Unknown),
  })
);
const TwinRef = S.Struct({ twinTestRef: S.Struct({ path: S.String }) });
const formalTree = () => {
  const specs = S.decodeSync(SpecsSubset)(
    fs.readFileSync(join(REPO, "specs.json"), "utf8")
  );
  const root = tree({
    "specs.json": S.encodeSync(SpecsSubset)(specs),
    "formal/seam-run.spock": fs.readFileSync(
      join(REPO, "formal", "seam-run.spock"),
      "utf8"
    ),
  });
  for (const rel of specs.critical) {
    const target = join(root, rel);
    fs.mkdirSync(dirname(target), { recursive: true });
    fs.copyFileSync(join(REPO, rel), target);
  }
  for (const entry of R.values(specs.specs)) {
    const ref = S.decodeUnknownOption(TwinRef)(entry);
    if (O.isSome(ref)) {
      const target = join(root, ref.value.twinTestRef.path);
      fs.mkdirSync(dirname(target), { recursive: true });
      fs.copyFileSync(join(REPO, ref.value.twinTestRef.path), target);
    }
  }
  for (const args of [
    ["init", "-q"],
    ["add", "-A"],
  ]) {
    const g = spawnSync("git", args, { cwd: root, encoding: "utf8" });
    assert.strictEqual(g.status, 0, g.stderr);
  }
  return root;
};

describe("proofseam check", () => {
  it.effect("skips every tier on a TypeScript-only repo with no config", () =>
    E.gen(function* () {
      const root = tree({
        "package.json": '{"name":"ts-only","type":"module"}\n',
        "src/index.ts": "export const one = 1;\n",
      });
      const r = yield* runCli(["check", "--cwd", root, "--json"]);
      assert.strictEqual(r.exitCode, 0);
      const out = report(r.output);
      assert.isTrue(out.ok);
      assert.deepStrictEqual(out.ran, []);
      assert.deepStrictEqual(out.skipped, [
        "formal",
        "witness",
        "realize",
        "verifier",
      ]);
      assert.deepStrictEqual(out.tiers, []);
      assert.isNull(out.config);
      const text = yield* runCli(["check", "--cwd", root]);
      assert.strictEqual(text.exitCode, 0);
      assert.isTrue(Str.includes("proofseam check: PASS")(text.output));
    }).pipe(E.provide(NodeServices.layer))
  );

  it.effect("returns the same zero-op report in process", () =>
    E.gen(function* () {
      const root = tree({ "proofseam.json": CONFIG_ONLY });
      const out = yield* runCheck({ cwd: root });
      assert.isTrue(out.ok);
      assert.strictEqual(out.config, "proofseam.json");
      assert.strictEqual(out.mode, "advisory");
      assert.deepStrictEqual(out.skipped, TIERS);
    }).pipe(E.provide(NodeServices.layer))
  );

  it.effect("accepts a symlinked --cwd working directory", () =>
    E.gen(function* () {
      const target = tree({ "proofseam.json": CONFIG_ONLY });
      const holder = tree({});
      const link = join(holder, "repo-link");
      fs.symlinkSync(target, link, "dir");
      const r = yield* runCli(["check", "--cwd", link, "--json"]);
      assert.strictEqual(r.exitCode, 0);
      const out = report(r.output);
      assert.isTrue(out.ok);
      assert.strictEqual(out.config, "proofseam.json");
      const explicit = yield* runCli([
        "check",
        "--cwd",
        link,
        "--config",
        join(link, "proofseam.json"),
        "--json",
      ]);
      assert.strictEqual(explicit.exitCode, 0);
      assert.strictEqual(report(explicit.output).config, "proofseam.json");
    }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "fails closed on malformed, excess-property, and missing configs",
    () =>
      E.gen(function* () {
        const cases: ReadonlyArray<readonly [string, string]> = [
          ["{", "Invalid config"],
          ['{"version":1,"extra":true}', "excess property"],
          ['{"version":2}', "Invalid config"],
          [
            '{"version":1,"realize":{"crates":[{"path":"../x"}]}}',
            "Invalid config",
          ],
          ['{"version":1,"witness":{"bogus":1}}', "excess property"],
        ];
        for (const [config, message] of cases) {
          const root = tree({ "proofseam.json": config });
          const err = yield* E.flip(runCli(["check", "--cwd", root, "--json"]));
          assert.strictEqual(err.code, "config", config);
          assert.isTrue(Str.includes(message)(err.message), err.message);
        }
        const root = tree({});
        const missing = yield* E.flip(
          runCli(["check", "--cwd", root, "--config", "nope.json"])
        );
        assert.isTrue(Str.includes("Config not found")(missing.message));
        const notDir = yield* E.flip(
          runCli(["check", "--cwd", join(root, "absent")])
        );
        assert.strictEqual(notDir.code, "io");
        for (const args of [
          ["check", "extra"],
          ["check", "--json", "--json"],
          ["check", "--cwd"],
          ["check", "--bogus"],
        ]) {
          const err = yield* E.flip(runCli(args));
          assert.strictEqual(err.code, "usage", A.join(args, " "));
        }
      }).pipe(E.provide(NodeServices.layer))
  );

  it.live(
    "passes the live realize audit self-check on rust/proofseam-core",
    () =>
      E.gen(function* () {
        const root = selfCheckTree(SELF_CHECK);
        const r = yield* runCli(["check", "--cwd", root, "--json"]);
        assert.strictEqual(r.exitCode, 0);
        const out = report(r.output);
        assert.isTrue(out.ok);
        assert.deepStrictEqual(out.ran, ["realize"]);
        assert.deepStrictEqual(out.skipped, ["formal", "witness", "verifier"]);
        const realize = tierOf(out, "realize");
        assert.isTrue(realize.ok);
        assert.strictEqual(realize.exitCode, 0);
        const audit = yield* S.decodeUnknownEffect(CrateAuditSummary)(
          realize.report
        );
        assert.strictEqual(audit.crates.length, 1);
        assert.strictEqual(audit.crates[0]?.crate, "rust/proofseam-core");
        assert.strictEqual(audit.crates[0]?.verdict, "pass");
        const again = yield* runCli(["check", "--cwd", root, "--json"]);
        assert.strictEqual(again.output, r.output);
      }).pipe(E.provide(NodeServices.layer))
  );

  it.live("exits 2 when a declared crate fails the audit in either mode", () =>
    E.gen(function* () {
      for (const mode of ["advisory", "gate"]) {
        const root = tree({
          "proofseam.json": `{"version":1,"mode":"${mode}","realize":{"crates":[{"path":"std-crate"}]}}`,
          "std-crate/Cargo.toml":
            '[package]\nname = "std-crate"\nedition = "2024"\n',
          "std-crate/src/lib.rs": STD_LIB,
        });
        const r = yield* runCli(["check", "--cwd", root, "--json"]);
        assert.strictEqual(r.exitCode, 2);
        const out = report(r.output);
        assert.isFalse(out.ok);
        assert.strictEqual(out.mode, mode);
        assert.isFalse(tierOf(out, "realize").ok);
        const text = yield* runCli(["check", "--cwd", root]);
        assert.strictEqual(text.exitCode, 2);
        assert.isTrue(Str.includes("realize: FAIL")(text.output));
      }
    }).pipe(E.provide(NodeServices.layer))
  );

  it.effect("runs the witness ratchet only when witness is configured", () =>
    E.gen(function* () {
      const clean = tree({
        "proofseam.json": '{"version":1,"witness":{}}',
        "src/a.ts": "export const a = 1;\n",
      });
      const ok = yield* runCli(["check", "--cwd", clean, "--json"]);
      assert.strictEqual(ok.exitCode, 0);
      assert.deepStrictEqual(report(ok.output).ran, ["witness"]);
      const dirty = tree({
        "proofseam.json": '{"version":1,"witness":{}}',
        "src/a.ts": "export const a = Math.random();\n",
      });
      const bad = yield* runCli(["check", "--cwd", dirty, "--json"]);
      assert.strictEqual(bad.exitCode, 2);
      const witness = tierOf(report(bad.output), "witness");
      assert.isFalse(witness.ok);
      assert.isTrue(Str.includes("PROOFSEAM_NONDETERMINISM")(witness.summary));
      const unconfigured = tree({
        "src/a.ts": "export const a = Math.random();\n",
      });
      const skip = yield* runCli(["check", "--cwd", unconfigured, "--json"]);
      assert.strictEqual(skip.exitCode, 0);
      assert.deepStrictEqual(report(skip.output).ran, []);
      const moved = tree({
        "proofseam.json": '{"version":1,"witness":{"baseline":"other.json"}}',
      });
      const r = yield* runCli(["check", "--cwd", moved, "--json"]);
      assert.strictEqual(r.exitCode, 2);
      assert.isTrue(
        Str.includes("witness.baseline must be")(
          tierOf(report(r.output), "witness").summary
        )
      );
    }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "discovers formal and verifier tiers from formal/specs.json and lean/lakefile.toml",
    () =>
      E.gen(function* () {
        const root = tree({
          "formal/specs.json": '{"specs":{}}\n',
          "lean/lakefile.toml": 'name = "empty"\n',
        });
        const r = yield* runCli(["check", "--cwd", root, "--json"]);
        assert.strictEqual(r.exitCode, 2);
        const out = report(r.output);
        assert.deepStrictEqual(out.ran, ["formal", "verifier"]);
        assert.deepStrictEqual(out.skipped, ["witness", "realize"]);
        const formal = tierOf(out, "formal");
        assert.isFalse(formal.ok);
        assert.isTrue(
          Str.includes("formal/specs.json is not loaded")(formal.summary),
          formal.summary
        );
        const verifier = tierOf(out, "verifier");
        assert.isFalse(verifier.ok);
        assert.isTrue(
          Str.includes("declares no [[lean_lib]]")(verifier.summary),
          verifier.summary
        );
      }).pipe(E.provide(NodeServices.layer))
  );

  it.live(
    "admits pure Std imports and fails closed on Std.Net in the lib root closure",
    () =>
      E.gen(function* () {
        const lib = (imp: string) =>
          tree({
            "lean/lakefile.toml": 'name = "pkg"\n[[lean_lib]]\nname = "Pkg"\n',
            "lean/Pkg.lean": `import ${imp}\ntheorem t : True := trivial\n`,
          });
        const ok = yield* runCli([
          "check",
          "--cwd",
          lib("Std.Data.String.ToNat"),
          "--json",
        ]);
        assert.strictEqual(ok.exitCode, 0, ok.output);
        assert.isTrue(tierOf(report(ok.output), "verifier").ok);
        const r = yield* runCli(["check", "--cwd", lib("Std.Net"), "--json"]);
        assert.strictEqual(r.exitCode, 2);
        const out = report(r.output);
        assert.deepStrictEqual(out.ran, ["verifier"]);
        const verifier = tierOf(out, "verifier");
        assert.isFalse(verifier.ok);
        assert.isTrue(
          Str.includes("Unaudited import: Std.Net")(verifier.summary),
          verifier.summary
        );
      }).pipe(E.provide(NodeServices.layer))
  );
});

describe("proofseam gate", () => {
  it.effect(
    "accepts valid anti-theater, transcript, and quorum files as deterministic JSON",
    () =>
      E.gen(function* () {
        for (const [gate, input] of R.toEntries(gateInputs)) {
          const file = gateFile(input);
          const r = yield* runCli(["gate", gate, file, "--json"]);
          assert.strictEqual(r.exitCode, 0);
          const out = gateReport(r.output);
          assert.strictEqual(out.tool, "proofseam");
          assert.strictEqual(out.command, "gate");
          assert.strictEqual(out.gate, gate);
          assert.isTrue(out.ok);
          assert.isNull(out.error);
          assert.deepStrictEqual(verdictOf(out.verdict), {
            accepted: true,
            refusals: [],
          });
          const again = yield* runCli(["gate", gate, file, "--json"]);
          assert.strictEqual(again.exitCode, 0);
          assert.strictEqual(again.output, r.output);
        }
      }).pipe(E.provide(NodeServices.layer))
  );

  it("reads stdin with an explicit dash or no INPUT", () => {
    const input = JSON.stringify(transcriptValid);
    const dashed = binInput(["gate", "transcript", "-"], input);
    assert.strictEqual(dashed.status, 0, dashed.stderr);
    assert.isTrue(gateReport(dashed.stdout).ok);
    const implicit = binInput(["gate", "transcript"], input);
    assert.strictEqual(implicit.status, 0, implicit.stderr);
    assert.strictEqual(implicit.stdout, dashed.stdout);
  });

  it.effect(
    "exits 2 with structured verdicts for theater, chain, and quorum refusals",
    () =>
      E.gen(function* () {
        const cases = [
          [
            "anti-theater",
            { ...antiTheaterValid, source: "static" },
            "kernel-replay",
          ],
          [
            "transcript",
            { ...transcriptValid, headHash: C.sha256Digest("broken") },
            "head-anchor",
          ],
          [
            "quorum",
            {
              ...quorumValid,
              attestations: [attest("k1", "t1"), attest("k2", "t2", "timeout")],
            },
            "unanimous-accept",
          ],
        ] as const;
        for (const [gate, input, check] of cases) {
          const r = yield* runCli(["gate", gate, gateFile(input)]);
          assert.strictEqual(r.exitCode, 2, gate);
          const out = gateReport(r.output);
          assert.isFalse(out.ok);
          assert.isNull(out.error);
          const verdict = verdictOf(out.verdict);
          assert.isFalse(verdict.accepted);
          assert.strictEqual(verdict.refusals.length, 1);
          assert.strictEqual(verdict.refusals[0]?.check, check);
          assert.notStrictEqual(verdict.refusals[0]?.reason, "");
          const again = yield* runCli(["gate", gate, gateFile(input)]);
          assert.strictEqual(again.output, r.output);
        }
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "exits 1 with deterministic structured errors for malformed and strict-schema input",
    () =>
      E.gen(function* () {
        const malformed = join(tree({ "bad.json": "{" }), "bad.json");
        const badJson = yield* runCli(["gate", "anti-theater", malformed]);
        assert.strictEqual(badJson.exitCode, 1);
        const badJsonOut = gateReport(badJson.output);
        assert.strictEqual(badJsonOut.error?.code, "schema");
        assert.isTrue(
          Str.includes("Invalid JSON")(badJsonOut.error?.message ?? "")
        );
        const empty = join(tree({ "empty.json": "{}" }), "empty.json");
        for (const gate of ["anti-theater", "transcript", "quorum"]) {
          const r = yield* runCli(["gate", gate, empty]);
          assert.strictEqual(r.exitCode, 1, gate);
          const out = gateReport(r.output);
          assert.isFalse(out.ok);
          assert.isNull(out.verdict);
          assert.strictEqual(out.error?.code, "schema");
          assert.isTrue(Str.includes("Missing key")(out.error?.message ?? ""));
          const again = yield* runCli(["gate", gate, empty]);
          assert.strictEqual(again.output, r.output);
        }
        const excess = yield* runCli([
          "gate",
          "anti-theater",
          gateFile({ ...antiTheaterValid, extra: true }),
        ]);
        assert.strictEqual(excess.exitCode, 1);
        assert.isTrue(
          Str.includes("excess property")(
            gateReport(excess.output).error?.message ?? ""
          )
        );
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "exits 1 with structured io errors and rejects ambiguous usage",
    () =>
      E.gen(function* () {
        const root = tree({ "dir/x": "" });
        for (const input of [join(root, "missing.json"), join(root, "dir")]) {
          const r = yield* runCli(["gate", "quorum", "--input", input]);
          assert.strictEqual(r.exitCode, 1);
          const out = gateReport(r.output);
          assert.strictEqual(out.error?.code, "io");
          assert.isNull(out.verdict);
        }
        const valid = gateFile(quorumValid);
        for (const args of [
          ["gate"],
          ["gate", "bogus"],
          ["gate", "quorum", valid, "extra"],
          ["gate", "quorum", valid, "--input", valid],
          ["gate", "quorum", "--bogus"],
        ]) {
          const err = yield* E.flip(runCli(args));
          assert.strictEqual(err.code, "usage", A.join(args, " "));
        }
        const help = yield* runCli(["gate", "--help"]);
        assert.strictEqual(help.exitCode, 0);
        assert.strictEqual(help.output, GATE_USAGE);
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect("returns structured reports through the in-process handler", () =>
    E.gen(function* () {
      const r = yield* runCli(["gate", "quorum", gateFile(quorumValid)]);
      assert.strictEqual(r.exitCode, 0);
      assert.strictEqual(r.gate?.gate, "quorum");
      assert.strictEqual(r.gate?.ok, true);
      assert.deepStrictEqual(verdictOf(r.gate?.verdict), {
        accepted: true,
        refusals: [],
      });
      const bad = yield* runCli(["gate", "quorum", gateFile({})]);
      assert.strictEqual(bad.exitCode, 1);
      assert.strictEqual(bad.gate?.error?.code, "schema");
    }).pipe(E.provide(NodeServices.layer))
  );
});

describe("proofseam check determinism and confinement", () => {
  it("emits byte-identical --json across reruns with formal timings stripped", () => {
    const root = formalTree();
    const first = bin(["check", "--json"], root);
    assert.strictEqual(first.status, 0, `${first.stdout}${first.stderr}`);
    const second = bin(["check", "--json"], root);
    assert.strictEqual(second.status, 0, second.stderr);
    assert.strictEqual(second.stdout, first.stdout);
    const formal = tierOf(report(first.stdout), "formal");
    assert.isTrue(formal.ok);
    assert.isTrue(Str.includes("15 distinct states")(formal.summary));
    assert.isFalse(/\d s\b|\dms\b/u.test(first.stdout), first.stdout);
  });

  it.effect(
    "rejects every symlinked config, specs, and lakefile path in process",
    () =>
      E.gen(function* () {
        const outside = tree({
          "proofseam.json": CONFIG_ONLY,
          "specs.json": '{"specs":{}}\n',
          "lean/lakefile.toml": 'name = "x"\n[[lean_lib]]\nname = "X"\n',
        });
        const cases: ReadonlyArray<readonly [string, string]> = [
          ["proofseam.json", "proofseam.json"],
          ["specs.json", "specs.json"],
          ["formal/specs.json", "specs.json"],
          ["lean/lakefile.toml", "lean/lakefile.toml"],
          ["lean", "lean"],
          ["formal", "."],
          ["cfg/proofseam.json", "proofseam.json"],
        ];
        for (const [link, target] of cases) {
          const root = tree({});
          linkInto(root, link, join(outside, target));
          const args = Str.startsWith("cfg/")(link)
            ? ["check", "--cwd", root, "--config", link]
            : ["check", "--cwd", root, "--json"];
          const err = yield* E.flip(runCli(args));
          assert.strictEqual(err.code, "config", link);
          assert.isTrue(
            Str.includes("must not traverse a symlink")(err.message),
            err.message
          );
        }
        const dirSpecs = tree({ "specs.json/x": "" });
        const notFile = yield* E.flip(runCli(["check", "--cwd", dirSpecs]));
        assert.isTrue(Str.includes("is not a regular file")(notFile.message));
        const parent = tree({ "outside.json": CONFIG_ONLY, "inner/a.ts": "" });
        const inner = join(parent, "inner");
        for (const config of [
          "../outside.json",
          join(parent, "outside.json"),
          ".",
          "",
        ]) {
          const err = yield* E.flip(
            runCli(["check", "--cwd", inner, `--config=${config}`])
          );
          assert.strictEqual(
            err.code,
            config === "" ? "usage" : "config",
            config
          );
          if (config !== "")
            assert.isTrue(
              Str.includes("Config escapes --cwd")(err.message),
              err.message
            );
        }
        const inside = yield* runCli([
          "check",
          "--cwd",
          parent,
          "--config",
          join(parent, "outside.json"),
        ]);
        assert.strictEqual(inside.exitCode, 0);
        assert.strictEqual(inside.check?.config, "outside.json");
      }).pipe(E.provide(NodeServices.layer))
  );
});

describe("leanLibRoots", () => {
  it("reads [[lean_lib]] roots and names via Toml.parse and ignores other tables", () => {
    const lakefile = fs.readFileSync(
      join(REPO, "lean", "lakefile.toml"),
      "utf8"
    );
    assert.deepStrictEqual(leanLibRoots(lakefile), ["proofseam"]);
    assert.deepStrictEqual(
      leanLibRoots(
        'name = "pkg"\n[[lean_lib]]\nname = "A"\n[leanOptions]\nname = "x"\n[[lean_exe]]\nname = "B"\n[[lean_lib]]\nname = "C.D"\n[[lean_lib]]\nname = "A"\n'
      ),
      ["A", "C.D"]
    );
    assert.deepStrictEqual(
      leanLibRoots(
        'name = "pkg"\n[[lean_lib]]\nname = "Custom"\nroots = ["Custom.Core", "Custom.Spec"]\n[[lean_lib]]\nname = "Fallback"\n'
      ),
      ["Custom.Core", "Custom.Spec", "Fallback"]
    );
    assert.deepStrictEqual(leanLibRoots('name = "pkg"\n'), []);
    assert.deepStrictEqual(leanLibRoots("not valid = [toml"), []);
  });
});
