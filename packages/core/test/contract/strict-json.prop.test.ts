import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

const JSON_FAULTS = [
  "valid",
  "duplicateTop",
  "duplicateNested",
  "duplicateUnicodeEscape",
  "trailingGarbage",
  "leadingZero",
  "empty",
  "nulByte",
  "depthExceeded",
  "trailingComma",
] as const;

type JsonFault = (typeof JSON_FAULTS)[number];

const YAML_FAULTS = [
  "valid",
  "duplicateTopKey",
  "duplicateNestedKey",
  "duplicateFlowKey",
  "tabIndent",
  "tabAfterDash",
  "anchor",
  "alias",
  "mergeKey",
  "multiDoc",
  "empty",
  "nulByte",
] as const;

type YamlFault = (typeof YAML_FAULTS)[number];

const buildWorkflowYaml = (jobName: string, sha: string, fault: YamlFault) => {
  const base = `name: ci-${jobName}
on:
  pull_request: {}
  push:
    branches: [main]
permissions:
  contents: read
concurrency:
  group: \${{ github.workflow }}-\${{ github.event.pull_request.number || github.ref }}
  cancel-in-progress: true
jobs:
  ${jobName}:
    name: ${jobName}
    runs-on: ubuntu-latest
    permissions: { contents: read }
    steps:
      - uses: actions/checkout@${sha}
        with:
          persist-credentials: false
      - name: Run gate
        run: |
          set -euo pipefail
          echo "ok"
`;
  switch (fault) {
    case "valid":
      return base;
    case "duplicateTopKey":
      return `${base}\npermissions:\n  contents: write\n`;
    case "duplicateNestedKey":
      return Str.replace(
        "  contents: read",
        "  contents: read\n  contents: write"
      )(base);
    case "duplicateFlowKey":
      return Str.replace(
        "permissions: { contents: read }",
        "permissions: { contents: read, contents: write }"
      )(base);
    case "tabIndent":
      return Str.replace("  contents: read", "\tcontents: read")(base);
    case "tabAfterDash":
      return Str.replace("- uses:", "-\tuses:")(base);
    case "anchor":
      return Str.replace(
        "permissions: { contents: read }",
        "permissions: &perm { contents: read }"
      )(base);
    case "alias":
      return Str.replace("  contents: read", "  contents: *perm")(base);
    case "mergeKey":
      return `${base}    <<: { contents: write }\n`;
    case "multiDoc":
      return `---\n${base}---\nname: second\n`;
    case "empty":
      return "   \n# only comments\n";
    case "nulByte":
      return `${base}\0`;
  }
};

const EXPECTED_YAML_CODE: Readonly<
  Record<Exclude<YamlFault, "valid">, C.WorkflowYamlErrorCode>
> = {
  duplicateTopKey: "duplicate-yaml-key",
  duplicateNestedKey: "duplicate-yaml-key",
  duplicateFlowKey: "duplicate-yaml-key",
  tabIndent: "tab-indentation-forbidden",
  tabAfterDash: "tab-indentation-forbidden",
  anchor: "anchor-alias-forbidden",
  alias: "anchor-alias-forbidden",
  mergeKey: "merge-key-forbidden",
  multiDoc: "multi-document-unsupported",
  empty: "empty-input",
  nulByte: "ill-formed-string",
};

it.effect(
  "parseStrictJson roundtrips valid JSON and fails closed on duplicate keys and malformed syntax",
  () =>
    Effect.gen(function* () {
      const seen = new Set<JsonFault>();
      const verdict = yield* checkTape({
        seed: 0x571c_7001,
        runs: 260,
        gen: (t) => ({
          fault: t.pick(JSON_FAULTS) ?? "valid",
          num: t.int(-500, 500),
          flag: t.int(0, 1) === 1,
          suffix: t.int(1, 99),
        }),
        prop: ({ fault, num, flag, suffix }) =>
          Effect.sync(() => {
            seen.add(fault);
            const k1 = `k${String(suffix)}`;
            const doc: S.JsonObject = {
              id: suffix,
              count: num,
              ok: flag,
              nested: { [k1]: [1, null, "ok", true] },
            };
            const validRaw = C.canonicalJson(doc);
            if (fault === "valid") {
              const res = C.parseStrictJson(validRaw);
              assert.isTrue(Result.isSuccess(res));
              if (Result.isSuccess(res))
                assert.deepStrictEqual(res.success, doc);
              return;
            }
            if (fault === "depthExceeded") {
              const deep = `${Str.repeat(5)("[")}1${Str.repeat(5)("]")}`;
              const res = C.parseStrictJsonWithLimit({
                raw: deep,
                maxDepth: 3,
              });
              assert.isTrue(Result.isFailure(res));
              if (Result.isFailure(res))
                assert.strictEqual(res.failure.code, "max-depth-exceeded");
              return;
            }
            let raw: string;
            let expected: C.StrictJsonErrorCode;
            switch (fault) {
              case "duplicateTop":
                raw = `{"a":1,"b":${String(num)},"a":2}`;
                expected = "duplicate-json-key";
                break;
              case "duplicateNested":
                raw = `{"outer":{"${k1}":1,"${k1}":2}}`;
                expected = "duplicate-json-key";
                break;
              case "duplicateUnicodeEscape":
                raw = `{"a":1,"\\u0061":2}`;
                expected = "duplicate-json-key";
                break;
              case "trailingGarbage":
                raw = `${validRaw} trailing`;
                expected = "invalid-json";
                break;
              case "leadingZero":
                raw = `{"n":01}`;
                expected = "invalid-json";
                break;
              case "empty":
                raw = "   \n\t  ";
                expected = "empty-input";
                break;
              case "nulByte":
                raw = `{"a":1}\0`;
                expected = "ill-formed-string";
                break;
              case "trailingComma":
                raw = `{"a":1,}`;
                expected = "invalid-json";
                break;
            }
            const res = C.parseStrictJson(raw);
            assert.isTrue(Result.isFailure(res));
            if (Result.isFailure(res)) {
              assert.strictEqual(res.failure.code, expected);
              if (fault === "leadingZero") {
                assert.include(res.failure.message, "Leading zero");
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...JSON_FAULTS]);
    }),
  30_000
);

const isJsonObj = (v: unknown): v is S.JsonObject =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

it.effect(
  "parseWorkflowYaml parses valid GitHub Actions workflows and rejects unsafe YAML constructs",
  () =>
    Effect.gen(function* () {
      const seen = new Set<YamlFault>();
      const sha = "11d5960a326750d5838078e36cf38b85af677262";
      const verdict = yield* checkTape({
        seed: 0x7a31_0002,
        runs: 240,
        gen: (t) => ({
          fault: t.pick(YAML_FAULTS) ?? "valid",
          jobId: `job${String(t.int(1, 30))}`,
        }),
        prop: ({ fault, jobId }) =>
          Effect.sync(() => {
            seen.add(fault);
            const raw = buildWorkflowYaml(jobId, sha, fault);
            const res = C.parseWorkflowYaml(raw);
            if (fault === "valid") {
              assert.isTrue(Result.isSuccess(res));
              if (Result.isSuccess(res)) {
                const doc = res.success;
                assert.isTrue(isJsonObj(doc));
                if (isJsonObj(doc)) {
                  const jobs = doc["jobs"];
                  assert.isTrue(isJsonObj(jobs));
                  if (isJsonObj(jobs)) {
                    assert.isTrue(
                      Arr.contains(
                        Arr.map(Rec.toEntries(jobs), ([k]) => k),
                        jobId
                      )
                    );
                  }
                }
              }
              return;
            }
            assert.isTrue(Result.isFailure(res));
            if (Result.isFailure(res)) {
              assert.strictEqual(res.failure.code, EXPECTED_YAML_CODE[fault]);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...YAML_FAULTS]);
    }),
  30_000
);

const REPO_YAML_MUTATIONS = [
  "none",
  "duplicateKey",
  "tabIndent",
  "mergeKey",
  "nulByte",
] as const;

it.effect(
  "parseWorkflowYaml accepts checked-in repository workflows and rejects injected YAML hazards",
  () =>
    Effect.gen(function* () {
      const repoRoot = path.resolve(import.meta.dirname, "../../../..");
      const wfDir = path.join(repoRoot, ".github/workflows");
      const files = Arr.filter(fs.readdirSync(wfDir), (f) =>
        Str.endsWith(".yml")(f)
      );
      assert.isAtLeast(files.length, 1);
      const contents = new Map(
        Arr.map(
          files,
          (f) => [f, fs.readFileSync(path.join(wfDir, f), "utf8")] as const
        )
      );
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x7a31_9001,
        runs: 100,
        gen: (t) => ({
          file: t.pick(files) ?? files[0] ?? "ready.yml",
          mutation: t.pick(REPO_YAML_MUTATIONS) ?? "none",
        }),
        prop: ({ file, mutation }) =>
          Effect.sync(() => {
            seen.add(mutation);
            const raw = contents.get(file) ?? "";
            let target = raw;
            if (mutation === "duplicateKey")
              target = `${raw}\npermissions:\n  contents: write\n`;
            else if (mutation === "tabIndent") target = `\tname: bad\n${raw}`;
            else if (mutation === "mergeKey") target = `${raw}\n<<: { a: 1 }\n`;
            else if (mutation === "nulByte") target = `${raw}\0`;
            const parsed = C.parseWorkflowYaml(target);
            if (mutation === "none") {
              assert.isTrue(
                Result.isSuccess(parsed),
                `Failed to parse ${file}: ${Result.isFailure(parsed) ? parsed.failure.message : ""}`
              );
              return;
            }
            assert.isTrue(Result.isFailure(parsed));
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...REPO_YAML_MUTATIONS]);
    }),
  30_000
);
