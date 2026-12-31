import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import * as CliContract from "./contract.ts";
import { runCli } from "./index.ts";

const RT_API: C.WorkerRuntimeBinding = {
  name: "API_ORIGIN",
  kind: "env",
  necessity: "required",
  unsetBehavior: "fail-closed",
  symbol: "API_ORIGIN",
  sourcePath: "src/worker.ts",
};

const RT_HEDGING: C.WorkerRuntimeBinding = {
  name: "ENABLE_HEDGING",
  kind: "env",
  necessity: "optional",
  defaultOffWhenUnset: true,
  unsetBehavior: "default-off",
  defaultExpression: 'env.ENABLE_HEDGING === "true"',
  symbol: "ENABLE_HEDGING",
  sourcePath: "src/worker.ts",
};

const RT_SIGNING: C.WorkerRuntimeBinding = {
  name: "SIGNING_KEY",
  kind: "secret",
  necessity: "required",
  unsetBehavior: "fail-closed",
  symbol: "SIGNING_KEY",
  sourcePath: "src/worker.ts",
};

const DEPLOY_WRAPPER: C.DeployWrapperScript = {
  wrapperId: "deploy-worker",
  mode: "allowlist",
  scrubsEnv: true,
  allowlist: ["API_ORIGIN", "ENABLE_HEDGING", "SIGNING_KEY"],
  sourcePath: "scripts/deploy.sh",
  bindings: [
    { name: "API_ORIGIN", action: "forward", kind: "env" },
    { name: "ENABLE_HEDGING", action: "forward", kind: "env" },
    { name: "SIGNING_KEY", action: "forward", kind: "secret" },
  ],
};

const VALID_INPUT: C.EnvBindingInput = {
  schemaVersion: C.ENV_BINDING_SCHEMA_VERSION,
  seamId: "worker-cli-env-seam",
  runtimeBindings: [RT_API, RT_HEDGING, RT_SIGNING],
  stackBindings: [
    {
      name: "API_ORIGIN",
      kind: "env",
      source: "var-ref",
      sourcePath: "alchemy.run.ts",
      symbol: "API_ORIGIN",
    },
    {
      name: "ENABLE_HEDGING",
      kind: "env",
      source: "passthrough",
      sourcePath: "alchemy.run.ts",
      symbol: "ENABLE_HEDGING",
    },
    {
      name: "SIGNING_KEY",
      kind: "secret",
      source: "secret-ref",
      sourcePath: "alchemy.run.ts",
      symbol: "SIGNING_KEY",
    },
  ],
  deployWrappers: [DEPLOY_WRAPPER],
  secretGrants: [
    {
      name: "SIGNING_KEY",
      status: "granted",
      sourcePath: "policy/secrets.ts",
      symbol: "SIGNING_KEY",
    },
  ],
};

const SOURCE_FILES = {
  "src/worker.ts":
    "export const read = (env: any) => [env.API_ORIGIN, env.ENABLE_HEDGING, env.SIGNING_KEY];\n",
  "alchemy.run.ts":
    "export const env = { API_ORIGIN, ENABLE_HEDGING, SIGNING_KEY };\n",
  "scripts/deploy.sh":
    "#!/usr/bin/env bash\n# unset ENABLE_HEDGING\nexec wrangler deploy\n",
  "policy/secrets.ts": "export const GRANTS = [SIGNING_KEY];\n",
} as const;

const RAW_VALID = JSON.stringify(VALID_INPUT);

const MISSING_IN_STACK: C.EnvBindingInput = {
  ...VALID_INPUT,
  stackBindings: VALID_INPUT.stackBindings.slice(0, 2),
};

const SILENT_STRIP: C.EnvBindingInput = {
  ...VALID_INPUT,
  deployWrappers: [
    {
      ...DEPLOY_WRAPPER,
      allowlist: ["API_ORIGIN", "SIGNING_KEY"],
    },
  ],
};

const DEFAULT_ON: C.EnvBindingInput = {
  ...VALID_INPUT,
  runtimeBindings: [
    RT_API,
    {
      ...RT_HEDGING,
      defaultExpression: 'env.ENABLE_HEDGING !== "false"',
    },
    RT_SIGNING,
  ],
};

const MISSING_GRANT: C.EnvBindingInput = {
  ...VALID_INPUT,
  secretGrants: [],
};

const OVERSIZED_SYMBOL_INPUT = {
  ...VALID_INPUT,
  runtimeBindings: [
    {
      ...RT_API,
      symbol: Str.repeat(100_000)("x"),
    },
    RT_HEDGING,
    RT_SIGNING,
  ],
};

type InputFixture =
  | { readonly _tag: "text"; readonly raw: string }
  | { readonly _tag: "bytes"; readonly raw: Buffer }
  | { readonly _tag: "missing" }
  | { readonly _tag: "symlink" }
  | { readonly _tag: "symlinkAncestor" };

type JsonCase = readonly [
  fixture: InputFixture,
  exitCode: number,
  codes: ReadonlyArray<C.EnvBindingViolationCode>,
];

const JSON_CASES = {
  valid: [{ _tag: "text", raw: RAW_VALID }, 0, []],
  missingInStack: [
    { _tag: "text", raw: JSON.stringify(MISSING_IN_STACK) },
    2,
    ["missing-in-stack-iac"],
  ],
  silentStrip: [
    { _tag: "text", raw: JSON.stringify(SILENT_STRIP) },
    2,
    ["wrapper-silent-strip"],
  ],
  defaultOn: [
    { _tag: "text", raw: JSON.stringify(DEFAULT_ON) },
    2,
    ["truthy-default-expression"],
  ],
  missingGrant: [
    { _tag: "text", raw: JSON.stringify(MISSING_GRANT) },
    2,
    ["missing-secret-grant"],
  ],
  oversizedSymbol: [
    { _tag: "text", raw: JSON.stringify(OVERSIZED_SYMBOL_INPUT) },
    2,
    ["invalid-input"],
  ],
  duplicateKey: [
    { _tag: "text", raw: `{"seamId":"dup",${Str.slice(1)(RAW_VALID)}` },
    2,
    ["invalid-input"],
  ],
  unknownKey: [
    { _tag: "text", raw: `{"accepted":true,${Str.slice(1)(RAW_VALID)}` },
    2,
    ["invalid-input"],
  ],
  protoKey: [
    { _tag: "text", raw: `{"__proto__":{},${Str.slice(1)(RAW_VALID)}` },
    2,
    ["invalid-input"],
  ],
  notJson: [{ _tag: "text", raw: "{" }, 2, ["invalid-input"]],
  invalidUtf8: [
    {
      _tag: "bytes",
      raw: Buffer.concat([Buffer.from(RAW_VALID), Buffer.from([0xff])]),
    },
    1,
    [],
  ],
  symlinkInput: [{ _tag: "symlink" }, 1, []],
  symlinkInputAncestor: [{ _tag: "symlinkAncestor" }, 1, []],
  missingFile: [{ _tag: "missing" }, 1, []],
} satisfies Readonly<Record<string, JsonCase>>;

const JSON_CASE_NAMES = [
  "valid",
  "missingInStack",
  "silentStrip",
  "defaultOn",
  "missingGrant",
  "oversizedSymbol",
  "duplicateKey",
  "unknownKey",
  "protoKey",
  "notJson",
  "invalidUtf8",
  "symlinkInput",
  "symlinkInputAncestor",
  "missingFile",
] as const satisfies ReadonlyArray<keyof typeof JSON_CASES>;

const ReportSchema = S.fromJsonString(
  S.Struct({
    gate: S.Literal("env-binding"),
    ok: S.Boolean,
    verdict: S.NullOr(C.EnvBindingVerdict),
    error: S.NullOr(S.Struct({ code: S.String })),
  })
);

it.effect(
  "gates env bindings fail-closed via CLI and enforces strict UTF-8 and unlinked inputs",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const realTarget = path.join(dir, "real-valid.json");
        putFile(dir)("real-valid.json", RAW_VALID);
        const realNested = path.join(dir, "real-nested");
        fs.mkdirSync(realNested, { recursive: true });
        putFile(realNested)("valid.json", RAW_VALID);
        const linkedParent = path.join(dir, "linked-parent");
        fs.symlinkSync(realNested, linkedParent);
        const verdict = yield* exhaustive({
          axes: {
            name: JSON_CASE_NAMES,
            form: ["positional", "--input"],
            json: [false, true],
          } as const,
          prop: ({ name, form, json }) =>
            Effect.gen(function* () {
              const [fixture, exitCode, codes]: JsonCase = JSON_CASES[name];
              let file = path.join(dir, `${name}.json`);
              if (fixture._tag === "symlinkAncestor") {
                file = path.join(linkedParent, "valid.json");
              } else {
                fs.rmSync(file, { force: true });
                if (fixture._tag === "symlink") {
                  fs.symlinkSync(realTarget, file);
                } else if (fixture._tag === "bytes") {
                  fs.writeFileSync(file, fixture.raw);
                } else if (fixture._tag === "text") {
                  putFile(dir)(`${name}.json`, fixture.raw);
                }
              }
              const result = yield* runCli([
                "gate",
                "env-binding",
                ...(form === "positional" ? [file] : [form, file]),
                ...(json ? ["--json"] : []),
              ]);
              assert.strictEqual(result.exitCode, exitCode, result.output);
              const report = yield* S.decodeEffect(ReportSchema)(result.output);
              assert.strictEqual(report.ok, exitCode === 0);
              const ioError = fixture._tag !== "text";
              assert.strictEqual(
                report.error?.code,
                ioError ? "io" : undefined
              );
              if (fixture._tag !== "text") {
                assert.isNull(report.verdict);
                return;
              }
              assert.deepStrictEqual(
                report.verdict,
                C.evaluateEnvBindingSeamJson(fixture.raw)
              );
              assert.sameMembers(
                Arr.dedupe(
                  Arr.map(report.verdict?.violations ?? [], (v) => v.code)
                ),
                [...codes],
                name
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const validFile = path.join(dir, "valid.json");
        const disallowed = yield* exhaustive({
          axes: {
            flag: [
              "--input",
              "--manifest",
              "--base-manifest",
              "--observed",
              "--known-violations",
              "--base-receipt",
              "--head-receipt",
            ],
          } as const,
          prop: ({ flag }) =>
            Effect.gen(function* () {
              const result = yield* Effect.result(
                runCli(["gate", "env-binding", validFile, flag, validFile])
              );
              assert.isTrue(Result.isFailure(result), flag);
              if (Result.isFailure(result))
                assert.strictEqual(result.failure.code, "usage");
            }),
        });
        assert.strictEqual(
          disallowed._tag,
          "Passed",
          JSON.stringify(disallowed)
        );
        const replaceRejected = yield* Effect.result(
          runCli(["gate", "env-binding", validFile, "--replace", "x"])
        );
        assert.isTrue(Result.isFailure(replaceRejected));
        if (Result.isFailure(replaceRejected))
          assert.strictEqual(replaceRejected.failure.code, "usage");

        const help = yield* runCli(["gate", "--help"]);
        assert.include(
          help.output,
          "proofseam gate env-binding [INPUT] [--input PATH] [--cwd DIR] [--json]"
        );
        const usage = yield* runCli(["help"]);
        assert.include(usage.output, "|env-binding");
        assert.strictEqual(
          CliContract.evaluateEnvBindingSeam,
          C.evaluateEnvBindingSeam
        );
        assert.strictEqual(
          CliContract.evaluateEnvBindingSeamJson,
          C.evaluateEnvBindingSeamJson
        );
        assert.strictEqual(
          CliContract.evaluateEnvBindingSeamWithSources,
          C.evaluateEnvBindingSeamWithSources
        );
        assert.strictEqual(
          CliContract.isTruthyDefaultExpression,
          C.isTruthyDefaultExpression
        );
        assert.strictEqual(
          CliContract.refuseEnvBindingSeam,
          C.refuseEnvBindingSeam
        );
        assert.strictEqual(
          CliContract.ENV_BINDING_SCHEMA_VERSION,
          C.ENV_BINDING_SCHEMA_VERSION
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

const DISK_FAULTS = [
  "valid",
  "missingSource",
  "unwiredSymbol",
  "commentOnlySymbol",
  "stringOnlySymbol",
  "shellUnsetStrip",
  "oversizedSource",
  "symlinkSource",
  "symlinkSourceAncestor",
  "invalidUtf8Source",
  "symlinkCwd",
  "symlinkCwdAncestor",
  "malformedJson",
] as const;

const DISK_EXPECTED: Readonly<
  Record<
    (typeof DISK_FAULTS)[number],
    readonly [number, ReadonlyArray<C.EnvBindingViolationCode>]
  >
> = {
  valid: [0, []],
  missingSource: [2, ["unresolved-source"]],
  unwiredSymbol: [2, ["unwired-symbol"]],
  commentOnlySymbol: [2, ["unwired-symbol"]],
  stringOnlySymbol: [2, ["unwired-symbol"]],
  shellUnsetStrip: [2, ["wrapper-silent-strip"]],
  oversizedSource: [2, ["invalid-input"]],
  symlinkSource: [2, ["unresolved-source"]],
  symlinkSourceAncestor: [2, ["unresolved-source"]],
  invalidUtf8Source: [2, ["unresolved-source"]],
  symlinkCwd: [2, ["invalid-input"]],
  symlinkCwdAncestor: [2, ["invalid-input"]],
  malformedJson: [2, ["invalid-input"]],
};

it.effect(
  "verifies declared env-binding sources, symbols, and shell unset directives on disk under --cwd",
  () =>
    withConsumer((root) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { fault: DISK_FAULTS, positional: [false, true] },
          prop: ({ fault, positional }) =>
            Effect.gen(function* () {
              const work = fs.mkdtempSync(path.join(root, "disk-"));
              const realDir = path.join(work, "real");
              fs.mkdirSync(realDir, { recursive: true });
              for (const [rel, text] of Rec.toEntries(SOURCE_FILES))
                putFile(realDir)(rel, text);
              const inputPath = path.join(work, "input.json");
              putFile(work)(
                "input.json",
                fault === "malformedJson" ? "{" : RAW_VALID
              );
              let cwd = realDir;
              if (fault === "missingSource") {
                fs.rmSync(path.join(realDir, "src/worker.ts"));
              } else if (fault === "unwiredSymbol") {
                putFile(realDir)(
                  "src/worker.ts",
                  "export const read = (env: any) => [env.API_ORIGIN, env.SIGNING_KEY];\n"
                );
              } else if (fault === "commentOnlySymbol") {
                putFile(realDir)(
                  "src/worker.ts",
                  "// ENABLE_HEDGING\nexport const read = (env: any) => [env.API_ORIGIN, env.SIGNING_KEY];\n"
                );
              } else if (fault === "stringOnlySymbol") {
                putFile(realDir)(
                  "src/worker.ts",
                  'export const read = (env: any) => [env.API_ORIGIN, "ENABLE_HEDGING", env.SIGNING_KEY];\n'
                );
              } else if (fault === "shellUnsetStrip") {
                putFile(realDir)(
                  "scripts/deploy.sh",
                  "#!/usr/bin/env bash\nunset ENABLE_HEDGING\n"
                );
              } else if (fault === "oversizedSource") {
                fs.writeFileSync(
                  path.join(realDir, "src/worker.ts"),
                  Buffer.alloc(C.MAX_ENV_BINDING_SOURCE_CHARS * 4 + 1, 0x61)
                );
              } else if (fault === "symlinkSource") {
                const outside = path.join(work, "outside.ts");
                putFile(work)("outside.ts", SOURCE_FILES["src/worker.ts"]);
                fs.rmSync(path.join(realDir, "src/worker.ts"));
                fs.symlinkSync(outside, path.join(realDir, "src/worker.ts"));
              } else if (fault === "symlinkSourceAncestor") {
                const outsideSrc = path.join(work, "outside-src");
                fs.mkdirSync(outsideSrc, { recursive: true });
                putFile(outsideSrc)("worker.ts", SOURCE_FILES["src/worker.ts"]);
                fs.rmSync(path.join(realDir, "src"), {
                  recursive: true,
                  force: true,
                });
                fs.symlinkSync(outsideSrc, path.join(realDir, "src"));
              } else if (fault === "invalidUtf8Source") {
                fs.writeFileSync(
                  path.join(realDir, "src/worker.ts"),
                  Buffer.concat([
                    Buffer.from(SOURCE_FILES["src/worker.ts"]),
                    Buffer.from([0xff]),
                  ])
                );
              } else if (fault === "symlinkCwd") {
                const linkDir = path.join(work, "link");
                fs.symlinkSync(realDir, linkDir);
                cwd = linkDir;
              } else if (fault === "symlinkCwdAncestor") {
                const nestedBase = path.join(work, "nested-base");
                const nestedProj = path.join(nestedBase, "proj");
                fs.mkdirSync(nestedProj, { recursive: true });
                for (const [rel, text] of Rec.toEntries(SOURCE_FILES))
                  putFile(nestedProj)(rel, text);
                const linkBase = path.join(work, "link-base");
                fs.symlinkSync(nestedBase, linkBase);
                cwd = path.join(linkBase, "proj");
              }
              const result = yield* runCli([
                "gate",
                "env-binding",
                ...(positional ? [inputPath] : ["--input", inputPath]),
                "--cwd",
                cwd,
                "--json",
              ]);
              const [exitCode, codes] = DISK_EXPECTED[fault];
              assert.strictEqual(result.exitCode, exitCode, result.output);
              const report = yield* S.decodeEffect(ReportSchema)(result.output);
              assert.strictEqual(report.ok, exitCode === 0, fault);
              assert.isNull(report.error, fault);
              assert.isNotNull(report.verdict, fault);
              assert.sameMembers(
                Arr.dedupe(Arr.map(report.verdict.violations, (v) => v.code)),
                [...codes],
                fault
              );
              if (codes[0] === "invalid-input") {
                assert.isNull(report.verdict.sourcesDigest, fault);
              } else {
                assert.isNotNull(report.verdict.sourcesDigest, fault);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
