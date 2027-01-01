import fs from "node:fs";
import { syncBuiltinESMExports } from "node:module";
import * as path from "node:path";

import { expect, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Schema from "effect/Schema";
import * as T from "effect/String";

import { DEFAULT_BASELINE_FILE } from "../strict-zero.ts";
import {
  boundary,
  captureMain,
  commands,
  crate,
  decodeEvidence,
  gate,
  makeTempDir,
  strictZeroOps,
  witnessScan,
} from "./fixtures.fake.ts";
import {
  additions,
  pairs,
  strictZeroVariantOps,
} from "./schema-variants.fake.ts";

const { writeText } = strictZeroOps;
const { buildCase } = strictZeroVariantOps;

const runPairSide = async (dir: string, cfg: unknown) => {
  const contents = JSON.stringify(cfg);
  writeText(dir, "proofseam.json", contents);
  const res = await captureMain([
    "check",
    "--strict-zero",
    "--json",
    "--cwd",
    dir,
  ]);
  expect(res.code, contents + res.stderr).toBe(2);
  const report = decodeEvidence(res.stdout);
  expect(report.configDigest).toBe(C.sha256Digest(contents));
  return report;
};

const checkAdditionalEvidence = (output: string) => {
  const report = decodeEvidence(output);
  expect(report.coverage?.scannedFiles).toBeGreaterThan(0);
  expect(report.tiers).toContainEqual(
    expect.objectContaining({ tier: "realize", ok: false })
  );
  expect(output).toContain("crates/a");
};

const expectPolicyRefusal = async (dir: string, reason: string) => {
  for (const format of [[], ["--json"]]) {
    const result = await captureMain([
      "check",
      "--strict-zero",
      "--cwd",
      dir,
      ...format,
    ]);
    expect(result.code, result.stderr + result.stdout).toBe(2);
    expect(result.stdout).toContain(reason);
    if (format.length === 0) continue;
    const refusal = Schema.decodeSync(
      Schema.fromJsonString(
        Schema.Struct({
          ok: Schema.Boolean,
          ran: Schema.Array(Schema.String),
          tiers: Schema.Array(Schema.Unknown),
          refusals: Schema.Array(Schema.String),
        })
      )
    )(result.stdout);
    expect(refusal).toMatchObject({ ok: false, ran: [], tiers: [] });
    expect(refusal.refusals).toContainEqual(expect.stringContaining(reason));
  }
};

export const registerPolicyAndInputTests = (): void => {
  it("refuses external policy files before running any tier in both formats", async () => {
    const dir = makeTempDir("ps-policy-input-");
    try {
      writeText(
        dir,
        "src/ext.ts",
        'import { foo } from "unverified-pkg"; export const y = foo();'
      );
      writeText(
        dir,
        "src/float.ts",
        "export const fee = (x: number) => x * 0.003;"
      );
      writeText(dir, "sub/pure.ts", "export const x = 1;");
      const manifest = "policy.json";
      const cases = [
        {
          settings: { gates: [{ kind: "boundary", input: manifest }] },
          reason: "Boundary inputs",
          policies: [
            '{"seamDependencies":{"require":false}}',
            '{"seamDependencies":{"require":true,"allow":["unverified-pkg"]}}',
            '{"cwd":"sub","roots":["pure.ts"],"seamDependencies":{"require":true}}',
          ],
        },
        {
          settings: { contractLocks: [{ manifest }] },
          reason: "Workflow locks",
          policies: [
            '{"allowContinueOnError":true}',
            '{"permissions":"write-all"}',
            `{"if":"github.event_name == 'never'"}`,
            '{"allowedLocalActions":true}',
          ],
        },
        {
          settings: { traceChecks: { audits: [{ manifest }] } },
          reason: "Trace audit manifests",
          policies: ['{"seams":[{"tolerance":"abs:1"}]}'],
        },
      ];
      for (const { settings, reason, policies } of cases) {
        writeText(
          dir,
          "proofseam.json",
          JSON.stringify({ ...gate, ...settings })
        );
        for (const policy of [...policies, '{"future":true}', "{}"]) {
          writeText(dir, manifest, policy);
          await expectPolicyRefusal(dir, reason);
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("refuses repeated crate paths and identical trace files in both formats", async () => {
    const dir = makeTempDir("ps-inputs-");
    try {
      writeText(dir, "src/pure.ts", "export const x = 1;");
      const refTrace = "r.jsonl";
      const file = writeText(dir, refTrace, '{"tick":0}\n');
      fs.linkSync(file, path.join(dir, "alias.jsonl"));
      const setTrace = (portTrace: string) =>
        writeText(
          dir,
          "proofseam.json",
          JSON.stringify({
            ...gate,
            traceChecks: { diffs: [{ seam: "x", refTrace, portTrace }] },
          })
        );
      for (const portTrace of [refTrace, "alias.jsonl"]) {
        setTrace(portTrace);
        await expectPolicyRefusal(dir, "Use distinct");
      }
      setTrace("./r.jsonl");
      for (const flags of [[], ["--json"]]) {
        const res = await captureMain([
          "check",
          "--strict-zero",
          "--cwd",
          dir,
          ...flags,
        ]);
        expect(res.code).toBe(1);
        expect(res.stderr).toContain("Invalid config");
      }
      for (const name of [crate.path, "./crates/a"]) {
        writeText(
          dir,
          "proofseam.json",
          JSON.stringify({
            ...gate,
            realize: { crates: [crate, { path: name }] },
          })
        );
        await expectPolicyRefusal(dir, "duplicate realize.crates");
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("rejects CLI policy overrides and reports the configuration once", async () => {
    const dir = makeTempDir("ps-flags-");
    try {
      writeText(dir, "src/pure.ts", "export const x = 1;");
      const base = ["check", "--strict-zero", "--cwd", dir];
      writeText(
        dir,
        "proofseam.json",
        JSON.stringify({ ...gate, verifier: { checkEmitters: true } })
      );
      for (const [flag, value] of [
        ["--assay-samples", "1"],
        ["--assay", "Example"],
        ["--audit-timeout-ms", "1000"],
      ] as const)
        for (const args of [[flag, value], [`${flag}=${value}`]])
          for (const format of [[], ["--json"]]) {
            const result = await captureMain([...base, ...args, ...format]);
            expect(result.code).toBe(1);
            expect(result.stderr).toContain(
              `--strict-zero cannot be combined with ${flag}`
            );
          }
      for (const witness of [{}, { mathPaths: ["src/*.ts"] }]) {
        const contents = JSON.stringify({ ...gate, witness });
        writeText(dir, "proofseam.json", contents);
        const result = await captureMain(base);
        expect(result.code, result.stderr + result.stdout).toBe(0);
        expect(
          A.filter(T.split("\n")(result.stdout), (line) =>
            T.startsWith("Config:")(line)
          )
        ).toEqual([`Config: gate ${C.sha256Digest(contents)}`]);
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("retains generated findings and executes each admitted check", async () => {
    const dir = makeTempDir("ps-add-");
    try {
      for (const n of [1, 2]) {
        for (let i = 0; i < n; i += 1)
          writeText(
            dir,
            `src/f${String(i)}.ts`,
            "export const now = Date.now();\nexport const fee = (x: number) => x * 0.003;"
          );
        const before = await runPairSide(dir, { version: 1, mode: "gate" });
        const original = witnessScan(before);
        expect(original.findings.length).toBeGreaterThanOrEqual(n);
        for (const key of [
          "gates",
          "gates[].kind",
          "gates[].input",
          "contractLocks",
          "contractLocks[].manifest",
          "traceChecks.audits",
          "traceChecks.audits[].manifest",
        ]) {
          const pair = pairs.get(key);
          expect(pair, key).toBeDefined();
          for (const value of pair ?? []) {
            writeText(
              dir,
              "proofseam.json",
              JSON.stringify(buildCase(key, value))
            );
            await expectPolicyRefusal(dir, T.replaceAll("[]", "[0]")(key));
          }
        }
        for (const [key, kind] of [
          ["witness", "witness"] as const,
          ...additions,
        ]) {
          const pair = pairs.get(key);
          expect(pair, key).toBeDefined();
          const value = pair?.[0];
          const after = await runPairSide(dir, buildCase(key, value));
          const actual = witnessScan(after);
          expect(actual.findings, key).toEqual(
            expect.arrayContaining([...original.findings])
          );
          expect(actual.scannedFiles, key).toBeGreaterThanOrEqual(
            original.scannedFiles
          );
          const evidence = [
            ...A.map(after.tiers, (t) => t.tier),
            ...A.map(after.checks ?? [], (c) => c.kind),
          ];
          if (
            after.coverage !== undefined &&
            after.coverage.boundaries.length > 0
          )
            evidence.push("coverage");
          if (
            after.formula !== undefined &&
            A.some(
              after.formula.findings,
              (f) => f.code === "PROOFSEAM_MAGIC_CONSTANT"
            )
          )
            evidence.push("formula");
          expect(
            A.some(evidence, (s) => T.startsWith(kind)(s)),
            key
          ).toBe(true);
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("reports the exact snapshot and uses it after the file changes", async () => {
    const dir = makeTempDir("ps-snapshot-");
    const stat = fs.lstatSync;
    try {
      writeText(
        dir,
        "src/pure.ts",
        "export const fee = (x: number) => x * 0.003;"
      );
      for (const cmd of commands) {
        const witness = cmd[0] === "witness";
        const audit =
          cmd[0] === "check"
            ? {
                realize: { crates: [crate] },
                coverage: { boundaries: { core: boundary } },
              }
            : {};
        const cfg = witness
          ? gate
          : { ...gate, ...audit, witness: { mathPaths: ["src/*.ts"] } };
        const contents = JSON.stringify(cfg, null, 2);
        const file = writeText(dir, "proofseam.json", contents);
        let changed = false;
        fs.lstatSync = new Proxy(stat, {
          apply(target, _self, args: Parameters<typeof fs.lstatSync>) {
            if (!changed && args[0] === path.join(dir, DEFAULT_BASELINE_FILE)) {
              changed = true;
              fs.writeFileSync(
                file,
                JSON.stringify({ ...gate, mode: "advisory" })
              );
            }
            return target(...args);
          },
        });
        syncBuiltinESMExports();
        const res = await captureMain([
          ...cmd,
          "--strict-zero",
          "--json",
          "--cwd",
          dir,
        ]);
        fs.lstatSync = stat;
        syncBuiltinESMExports();
        expect(changed).toBe(true);
        if (cmd[0] === "check") checkAdditionalEvidence(res.stdout);
        expect(res.code, res.stderr).toBe(witness ? 0 : 2);
        expect(res.stdout).toContain(C.sha256Digest(contents));
        expect(res.stdout).toContain('"configMode":"gate"');
        expect(T.includes("PROOFSEAM_MAGIC_CONSTANT")(res.stdout)).toBe(
          !witness
        );
      }
    } finally {
      fs.lstatSync = stat;
      syncBuiltinESMExports();
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("prioritizes directory and schema errors over policy refusals", async () => {
    const dir = makeTempDir("ps-invalid-");
    try {
      const outside = { baseline: "../out.json" };
      const file = writeText(dir, "src/pure.ts", "export const x = 1;");
      for (const cmd of commands)
        for (const flags of [[], ["--json"]]) {
          for (const target of [path.join(dir, "missing"), "-weird", file]) {
            const res = await captureMain([
              ...cmd,
              "--strict-zero",
              `--cwd=${target}`,
              ...flags,
            ]);
            expect(res.code).toBe(1);
            expect(res.stderr).toContain(
              `Not a directory: ${path.resolve(target)}`
            );
          }
          for (const config of [
            { ...gate, version: 999, witness: outside },
            { ...gate, witness: { ...outside, exlude: ["src/**"] } },
            { ...gate, mode: "ADVISORY", witness: outside },
            { ...gate, witness: { baseline: "sub/../../out.json" } },
            { ...gate, witness: { baseline: "" } },
          ]) {
            writeText(dir, "proofseam.json", JSON.stringify(config));
            const res = await captureMain([
              ...cmd,
              "--strict-zero",
              "--cwd",
              dir,
              ...flags,
            ]);
            expect(res.code).toBe(1);
            expect(res.stderr).toContain("Invalid config");
          }
        }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
};
