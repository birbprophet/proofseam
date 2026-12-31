import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import * as PublicContract from "./contract.ts";
import { runCli } from "./index.ts";

const QUOTE_ENTRY: C.CacheScopeEntry = {
  id: "quote-entry",
  kind: "cache-key",
  scopeId: "quote-cache",
  encoding: "delimiter",
  delimiter: ":",
  template: "quote:${network}:${program}:${pool}",
  components: [
    { name: "network", dimension: "network", binding: "dynamic" },
    { name: "program", dimension: "program", binding: "dynamic" },
    { name: "pool", dimension: "pool", binding: "dynamic" },
  ],
  source: {
    path: "src/cache.ts",
    target: "ts",
    builderSymbol: "buildQuoteKey",
    forbiddenLiterals: ["mainnet-beta"],
  },
};

const ALERT_ENTRY: C.CacheScopeEntry = {
  id: "alert-entry",
  kind: "dedup-fingerprint",
  scopeId: "alert-dedup",
  encoding: "delimiter",
  delimiter: "|",
  template: "alert|${network}|${program}|${severity}|${sign}",
  components: [
    { name: "network", dimension: "network", binding: "dynamic" },
    { name: "program", dimension: "program", binding: "dynamic" },
    { name: "severity", dimension: "severity", binding: "dynamic" },
    { name: "sign", dimension: "sign", binding: "dynamic" },
  ],
  stateTransitions: [
    { state: "surplus_bal", severity: "surplus", sign: "positive" },
    { state: "deficit_bal", severity: "deficit", sign: "negative" },
  ],
};

const VALID_INPUT: C.CacheScopeKeyInput = {
  schemaVersion: C.CACHE_SCOPE_KEY_SCHEMA_VERSION,
  seamId: "worker-cache-cli-seam",
  dimensions: [
    { name: "network", role: "scope" },
    { name: "program", role: "scope" },
    { name: "pool", role: "entity" },
    { name: "severity", role: "severity" },
    { name: "sign", role: "sign" },
  ],
  scopes: [
    {
      id: "quote-cache",
      requiredDimensions: ["network", "program", "pool"],
    },
    {
      id: "alert-dedup",
      requiredDimensions: ["network", "program"],
    },
  ],
  entries: [QUOTE_ENTRY, ALERT_ENTRY],
};

const VALID_CACHE_SRC =
  "export const buildQuoteKey = (network: string, program: string, pool: string) => `${network}:${program}:${pool}`;\n";

const RAW_VALID = JSON.stringify(VALID_INPUT);

const MISSING_NETWORK: C.CacheScopeKeyInput = {
  ...VALID_INPUT,
  entries: [
    {
      ...QUOTE_ENTRY,
      template: "quote:${program}:${pool}",
      components: [
        { name: "program", dimension: "program", binding: "dynamic" },
        { name: "pool", dimension: "pool", binding: "dynamic" },
      ],
    },
    ALERT_ENTRY,
  ],
};

const MISSING_PROGRAM: C.CacheScopeKeyInput = {
  ...VALID_INPUT,
  entries: [
    {
      ...QUOTE_ENTRY,
      template: "quote:${network}:${pool}",
      components: [
        { name: "network", dimension: "network", binding: "dynamic" },
        { name: "pool", dimension: "pool", binding: "dynamic" },
      ],
    },
    ALERT_ENTRY,
  ],
};

const SURPLUS_MASKING_DEFICIT: C.CacheScopeKeyInput = {
  ...VALID_INPUT,
  entries: [
    QUOTE_ENTRY,
    {
      ...ALERT_ENTRY,
      template: "alert|${network}|${program}",
      components: [
        { name: "network", dimension: "network", binding: "dynamic" },
        { name: "program", dimension: "program", binding: "dynamic" },
      ],
    },
  ],
};

const run = (argv: ReadonlyArray<string>) =>
  runCli(argv).pipe(Effect.provide(NodeServices.layer));

const GateEnvelope = S.fromJsonString(
  S.Struct({
    gate: S.Literal("cache-scope-key"),
    ok: S.Boolean,
    verdict: C.CacheScopeKeyVerdict,
  })
);

const decodeGateEnvelope = S.decodeUnknownSync(GateEnvelope);

const parseVerdict = (output: string): C.CacheScopeKeyVerdict => {
  const envelope = decodeGateEnvelope(output);
  assert.strictEqual(envelope.ok, envelope.verdict.accepted);
  return envelope.verdict;
};

const write = (dir: string, rel: string, content: string): string => {
  putFile(dir)(rel, content);
  return path.join(dir, rel);
};

it.effect(
  "gates cache scope keys fail-closed via CLI and enforces strict UTF-8 and unlinked inputs",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const validFile = write(dir, "valid.json", RAW_VALID);
        const missingNetFile = write(
          dir,
          "missing-network.json",
          JSON.stringify(MISSING_NETWORK)
        );
        const missingProgFile = write(
          dir,
          "missing-program.json",
          JSON.stringify(MISSING_PROGRAM)
        );
        const surplusFile = write(
          dir,
          "surplus-masking.json",
          JSON.stringify(SURPLUS_MASKING_DEFICIT)
        );
        const duplicateKeyFile = write(
          dir,
          "dup-key.json",
          '{"schemaVersion":"cache-scope-key-seam/1","seamId":"a","seamId":"b","dimensions":[],"scopes":[],"entries":[]}'
        );
        const badUtf8File = path.join(dir, "bad-utf8.json");
        fs.writeFileSync(badUtf8File, Buffer.from([0x7b, 0xff, 0x7d]));
        const linkedInput = path.join(dir, "linked.json");
        fs.symlinkSync(validFile, linkedInput);

        const scenarios = [
          "valid",
          "missing-network",
          "missing-program",
          "surplus-masking-deficit",
          "duplicate-key",
          "bad-utf8",
          "symlink-input",
        ] as const;

        const scenarioFiles = {
          valid: validFile,
          "missing-network": missingNetFile,
          "missing-program": missingProgFile,
          "surplus-masking-deficit": surplusFile,
          "duplicate-key": duplicateKeyFile,
          "bad-utf8": badUtf8File,
          "symlink-input": linkedInput,
        } as const;

        const verdict = yield* exhaustive({
          axes: { scenario: scenarios },
          prop: ({ scenario }) =>
            Effect.gen(function* () {
              const file = scenarioFiles[scenario];
              const res = yield* run([
                "gate",
                "cache-scope-key",
                "--input",
                file,
                "--json",
              ]);
              if (scenario === "valid") {
                assert.strictEqual(res.exitCode, 0, res.output);
                const v = parseVerdict(res.output);
                assert.isTrue(v.accepted);
                assert.isNull(v.sourcesDigest);
                return;
              }
              if (scenario === "bad-utf8" || scenario === "symlink-input") {
                assert.strictEqual(res.exitCode, 1, res.output);
                return;
              }
              assert.strictEqual(res.exitCode, 2, res.output);
              const v = parseVerdict(res.output);
              assert.isFalse(v.accepted);
              const codes = Arr.map(v.violations, (f) => f.code);
              if (scenario === "duplicate-key")
                assert.include(codes, "invalid-input");
              else if (scenario === "surplus-masking-deficit")
                assert.include(codes, "sign-blind-fingerprint");
              else assert.include(codes, "missing-discriminator");
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const posRes = yield* run([
          "gate",
          "cache-scope-key",
          validFile,
          "--json",
        ]);
        assert.strictEqual(posRes.exitCode, 0, posRes.output);

        const bothRes = yield* Effect.result(
          run(["gate", "cache-scope-key", validFile, "--input", validFile])
        );
        assert.isTrue(Result.isFailure(bothRes));

        const disallowedRes = yield* Effect.result(
          run([
            "gate",
            "cache-scope-key",
            "--input",
            validFile,
            "--manifest",
            validFile,
          ])
        );
        assert.isTrue(Result.isFailure(disallowedRes));

        const helpRes = yield* run(["gate", "--help"]);
        assert.strictEqual(helpRes.exitCode, 0);
        assert.include(
          helpRes.output,
          "proofseam gate cache-scope-key [INPUT] [--input PATH] [--cwd DIR] [--json]"
        );

        const topHelp = yield* run(["help"]);
        assert.strictEqual(topHelp.exitCode, 0);
        assert.include(topHelp.output, "cache-scope-key");

        assert.strictEqual(
          PublicContract.CACHE_SCOPE_KEY_SCHEMA_VERSION,
          C.CACHE_SCOPE_KEY_SCHEMA_VERSION
        );
        assert.strictEqual(
          PublicContract.evaluateCacheScopeKeySeam,
          C.evaluateCacheScopeKeySeam
        );
        assert.strictEqual(
          PublicContract.evaluateCacheScopeKeySeamJson,
          C.evaluateCacheScopeKeySeamJson
        );
        assert.strictEqual(
          PublicContract.evaluateCacheScopeKeySeamWithSources,
          C.evaluateCacheScopeKeySeamWithSources
        );
        assert.strictEqual(
          PublicContract.decodeCacheScopeKeyInput,
          C.decodeCacheScopeKeyInput
        );
        assert.strictEqual(
          PublicContract.decodeCacheScopeKeyInputJson,
          C.decodeCacheScopeKeyInputJson
        );
        assert.strictEqual(
          PublicContract.computeCacheScopeKeyInputDigest,
          C.computeCacheScopeKeyInputDigest
        );
        assert.strictEqual(
          PublicContract.computeCacheScopeKeySourcesDigest,
          C.computeCacheScopeKeySourcesDigest
        );
        assert.strictEqual(
          PublicContract.cacheScopeKeySourcePaths,
          C.cacheScopeKeySourcePaths
        );
        assert.strictEqual(
          PublicContract.refuseCacheScopeKey,
          C.refuseCacheScopeKey
        );
      })
    )
);

it.effect(
  "verifies declared cache source builders on disk under --cwd with strict UTF-8, size cap, and symlink checks",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        write(dir, "src/cache.ts", VALID_CACHE_SRC);
        const inputFile = write(dir, "input.json", RAW_VALID);

        const ok = yield* run([
          "gate",
          "cache-scope-key",
          "--input",
          inputFile,
          "--cwd",
          dir,
          "--json",
        ]);
        assert.strictEqual(ok.exitCode, 0, ok.output);
        const okVerdict = parseVerdict(ok.output);
        assert.isTrue(okVerdict.accepted);
        assert.isNotNull(okVerdict.sourcesDigest);
        assert.strictEqual(okVerdict.totals.checkedSources, 1);

        const linkCwd = path.join(dir, "cwd-link");
        fs.symlinkSync(dir, linkCwd);
        const sourceFree = write(
          dir,
          "inline.json",
          JSON.stringify({ ...VALID_INPUT, entries: [ALERT_ENTRY] })
        );
        const linked = yield* run([
          "gate",
          "cache-scope-key",
          "--input",
          sourceFree,
          "--cwd",
          linkCwd,
          "--json",
        ]);
        assert.strictEqual(linked.exitCode, 2, linked.output);
        assert.include(
          Arr.map(parseVerdict(linked.output).violations, (f) => f.code),
          "invalid-input"
        );
        const linkCwdRes = yield* run([
          "gate",
          "cache-scope-key",
          "--input",
          inputFile,
          "--cwd",
          linkCwd,
          "--json",
        ]);
        assert.strictEqual(linkCwdRes.exitCode, 2, linkCwdRes.output);
        assert.include(
          Arr.map(parseVerdict(linkCwdRes.output).violations, (f) => f.code),
          "invalid-input"
        );

        const missingDir = path.join(dir, "missing-cwd");
        fs.mkdirSync(missingDir, { recursive: true });
        const missingRes = yield* run([
          "gate",
          "cache-scope-key",
          "--input",
          inputFile,
          "--cwd",
          missingDir,
          "--json",
        ]);
        assert.strictEqual(missingRes.exitCode, 2, missingRes.output);
        assert.include(
          Arr.map(parseVerdict(missingRes.output).violations, (f) => f.code),
          "unresolved-source"
        );

        const hardcodedDir = path.join(dir, "hardcoded-cwd");
        write(
          hardcodedDir,
          "src/cache.ts",
          "export const buildQuoteKey = (network: string, program: string, pool: string) => `mainnet-beta:${network}:${program}:${pool}`;\n"
        );
        const hardcodedRes = yield* run([
          "gate",
          "cache-scope-key",
          "--input",
          inputFile,
          "--cwd",
          hardcodedDir,
          "--json",
        ]);
        assert.strictEqual(hardcodedRes.exitCode, 2, hardcodedRes.output);
        assert.include(
          Arr.map(parseVerdict(hardcodedRes.output).violations, (f) => f.code),
          "source-hardcoded-discriminator"
        );

        const symDir = path.join(dir, "sym-cwd");
        const realTarget = write(symDir, "other.ts", VALID_CACHE_SRC);
        fs.mkdirSync(path.join(symDir, "src"), { recursive: true });
        fs.symlinkSync(realTarget, path.join(symDir, "src/cache.ts"));
        const symRes = yield* run([
          "gate",
          "cache-scope-key",
          "--input",
          inputFile,
          "--cwd",
          symDir,
          "--json",
        ]);
        assert.strictEqual(symRes.exitCode, 2, symRes.output);
        assert.include(
          Arr.map(parseVerdict(symRes.output).violations, (f) => f.code),
          "unresolved-source"
        );

        const badUtf8Dir = path.join(dir, "bad-utf8-cwd");
        fs.mkdirSync(path.join(badUtf8Dir, "src"), { recursive: true });
        fs.writeFileSync(
          path.join(badUtf8Dir, "src/cache.ts"),
          Buffer.from([0x61, 0xff, 0x62])
        );
        const badUtf8Res = yield* run([
          "gate",
          "cache-scope-key",
          "--input",
          inputFile,
          "--cwd",
          badUtf8Dir,
          "--json",
        ]);
        assert.strictEqual(badUtf8Res.exitCode, 2, badUtf8Res.output);
        assert.include(
          Arr.map(parseVerdict(badUtf8Res.output).violations, (f) => f.code),
          "unresolved-source"
        );

        const bigDir = path.join(dir, "big-cwd");
        fs.mkdirSync(path.join(bigDir, "src"), { recursive: true });
        fs.writeFileSync(
          path.join(bigDir, "src/cache.ts"),
          Str.repeat(C.MAX_CACHE_SCOPE_SOURCE_CHARS * 4 + 1)("a")
        );
        const bigRes = yield* run([
          "gate",
          "cache-scope-key",
          "--input",
          inputFile,
          "--cwd",
          bigDir,
          "--json",
        ]);
        assert.strictEqual(bigRes.exitCode, 2, bigRes.output);
        assert.include(
          Arr.map(parseVerdict(bigRes.output).violations, (f) => f.code),
          "invalid-input"
        );
      })
    )
);
