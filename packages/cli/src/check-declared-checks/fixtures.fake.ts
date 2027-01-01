import * as fs from "node:fs";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import { putFile } from "../consumer-harness.fake.ts";

const SHA = "11d5960a326750d5838078e36cf38b85af677262";

export const TRACE_REF =
  '{"tick":0,"state":{"n":0},"actions":[],"events":[]}\n{"tick":1,"state":{"n":1},"actions":[],"events":[]}\n';
export const TRACE_DIVERGED =
  '{"tick":0,"state":{"n":0},"actions":[],"events":[]}\n{"tick":1,"state":{"n":2},"actions":[],"events":[]}\n';

export const WF_YAML = `name: ci
on:
  pull_request: {}
permissions:
  contents: read
concurrency:
  group: \${{ github.workflow }}-\${{ github.ref }}
  cancel-in-progress: true
jobs:
  check:
    runs-on: ubuntu-latest
    permissions:
      contents: read
    steps:
      - uses: actions/checkout@${SHA}
`;

export const readUtf8 = (file: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(file));

export const setupValidRepo = (dir: string) => {
  const files = {
    "src/pool.ts": "export const reserve = (n: number) => Math.min(n, 10);\n",
    "src/app.ts":
      'import { reserve } from "./pool.ts";\nexport const run = () => reserve(3);\n',
    "test/pool.test.ts": 'it("caps every reservation", () => undefined);\n',
  };
  for (const [file, content] of Rec.toEntries(files))
    putFile(dir)(file, content);
  putFile(dir)(
    "src/pure.ts",
    "export const add = (a: number, b: number) => a + b;\n"
  );
  putFile(dir)(
    ".proofseam/boundary.json",
    JSON.stringify({
      cwd: ".",
      roots: ["src/pure.ts"],
      seamDependencies: Rec.fromEntries([["require", true]]),
    })
  );
  putFile(dir)(".github/workflows/ci.yml", WF_YAML);
  const lockManifest = C.makeContractLockManifest({
    workflows: [
      {
        id: "ci",
        path: ".github/workflows/ci.yml",
        maxPermissions: { contents: "read" },
        requireExplicitWorkflowPermissions: true,
        requireExplicitJobPermissions: true,
        requiredConcurrencyGroupPatterns: ["github.workflow"],
        requireCancelInProgress: true,
        requirePinnedActionShas: true,
        requiredJobs: ["check"],
      },
    ],
    invariants: [],
  });
  assert.isTrue(Result.isSuccess(lockManifest));
  if (Result.isFailure(lockManifest)) return;
  const lockJson = C.canonicalJson(lockManifest.success);
  putFile(dir)(".github/contract-lock.json", lockJson);
  putFile(dir)(".proofseam/base-lock.json", lockJson);
  putFile(dir)("traces/ref.jsonl", TRACE_REF);
  putFile(dir)("traces/port.jsonl", TRACE_REF);
  putFile(dir)(
    "formal/trace-seams.json",
    JSON.stringify({
      schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
      seams: [
        {
          seamId: "pool",
          referenceEntrypoint: "src/pool.ts",
          portEntrypoint: "src/app.ts",
          minTicks: 2,
          tolerance: { mode: "exact" },
        },
      ],
    })
  );
  return { lockManifest: lockManifest.success };
};
