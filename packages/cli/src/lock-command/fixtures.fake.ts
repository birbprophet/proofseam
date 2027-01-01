import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  type ContractLockManifest,
  decodeContractLockManifestJson,
  LockReport,
  runCli,
} from "../index.ts";

export const LOCK = ".github/contract-lock.json";
export const CI = ".github/workflows/ci.yml";
export const EXTRA = ".github/workflows/extra.yaml";
export const ACTION = ".github/actions/setup";
export const GOV_AGENTS = "AGENTS.md";

export const FILES = {
  [CI]: `name: ci
on: [pull_request, push]
permissions: { contents: read }
concurrency: { group: ci, cancel-in-progress: true }
jobs:
  gate:
    runs-on: ubuntu-latest
    steps:
      - uses: ./${ACTION}
      - name: Test
        if: github.actor != 'bot'
        run: npm test
      - run: npm run lint
`,
  [`${ACTION}/action.yml`]: `name: setup
runs:
  using: composite
  steps:
    - run: ./lib/install.sh
      shell: bash
`,
  [`${ACTION}/lib/install.sh`]: "npm ci\n",
  [`${ACTION}/lib/data.bin`]: "data\n",
  "package.json": `{"scripts":{"test":"vitest run","lint":"oxlint"}}\n`,
} as const;

export const EXTRA_YAML = Str.replace("name: ci", "name: extra")(FILES[CI]);

const TAMPER = {
  none: [CI, "", ""],
  ignored: [
    CI,
    "        run: npm test\n",
    "        run: npm test\n        continue-on-error: true\n",
  ],
  skipped: [CI, "github.actor != 'bot'", "false"],
  condition: [CI, "!= 'bot'", "== 'bot'"],
  triggers: [CI, "[pull_request, push]", "workflow_dispatch"],
  swallowed: [CI, "run: npm test", "run: npm test || true"],
  echoed: [CI, "run: npm test", "run: echo npm test"],
  action: [`${ACTION}/action.yml`, "./lib/install.sh", "echo skipped"],
  actionScript: [`${ACTION}/lib/install.sh`, "npm ci", "true"],
  actionData: [`${ACTION}/lib/data.bin`, "data", "\u0000\u0001"],
  script: ["package.json", "vitest run", "true"],
  droppedScript: ["package.json", '"test":', '"other":'],
} as const;
type Tamper = keyof typeof TAMPER;
export const TAMPERS = Rec.keys(TAMPER);

const readUtf8 = (file: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(file));

const put = (root: string, file: string, text: string) => {
  const target = path.join(root, file);
  fs.mkdirSync(path.dirname(target), { recursive: true });
  fs.writeFileSync(target, text);
};

const tamper = (root: string, name: Tamper) => {
  const [file, find, replace] = TAMPER[name];
  if (name === "none") return;
  const before = readUtf8(path.join(root, file));
  const after = Str.replace(find, replace)(before);
  assert.notStrictEqual(after, before, name);
  put(root, file, after);
};

export const inRepo = <A, E, R>(
  use: (root: string) => Effect.Effect<A, E, R>
) =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const root = fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-lock-cli-"))
      );
      for (const [file, text] of Rec.toEntries(FILES)) put(root, file, text);
      return root;
    }),
    use,
    (root) =>
      Effect.sync(() => fs.rmSync(root, { recursive: true, force: true }))
  );

const decodeReport = Schema.decodeUnknownEffect(
  Schema.fromJsonString(LockReport)
);

const lock = (root: string, ...args: ReadonlyArray<string>) =>
  Effect.gen(function* () {
    const { output, exitCode } = yield* runCli([
      "lock",
      ...args,
      "--cwd",
      root,
      "--json",
    ]);
    const report = yield* decodeReport(output);
    assert.strictEqual(exitCode, report.ok ? 0 : 2, output);
    assert.strictEqual(report.ok, report.refusals.length === 0, output);
    return report;
  });

const gate = (root: string, ...args: ReadonlyArray<string>) =>
  Effect.map(
    runCli([
      "gate",
      "contract-lock",
      ...args,
      "--manifest",
      path.join(root, LOCK),
      "--cwd",
      root,
      "--json",
    ]),
    ({ exitCode }) => exitCode
  );

export const lockText = (root: string) => readUtf8(path.join(root, LOCK));

export const lockOf = (root: string): ContractLockManifest => {
  const decoded = decodeContractLockManifestJson(lockText(root));
  return Result.isFailure(decoded)
    ? assert.fail(decoded.failure)
    : decoded.success;
};

export const usageError = (args: ReadonlyArray<string>) =>
  Effect.map(Effect.result(runCli(["lock", ...args])), (result) =>
    Result.isFailure(result) ? result.failure.code : undefined
  );

export const lockCommandOps = { gate, lock, put, tamper };
