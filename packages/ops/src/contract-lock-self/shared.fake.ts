import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { LOCK_PATH, LOCK_SOURCES, observeLock } from "../workflow-observer.ts";
import { mutationOf, type Name, type Raw } from "./edits.fake.ts";

export const TIMEOUT = 60_000;
export const ROOT = path.resolve(import.meta.dirname, "../../../..");
export const readFileUtf8 = (filePath: string) =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));
export const read = (file: string) => readFileUtf8(path.join(ROOT, file));
export const settled = <A, E>(result: Result.Result<A, E>): A =>
  Result.isFailure(result)
    ? assert.fail(`unexpected failure: ${JSON.stringify(result.failure)}`)
    : result.success;

export const REAL: Raw = {
  workflow: read(LOCK_SOURCES.workflow),
  checks: read(LOCK_SOURCES.checks),
  scripts: read(LOCK_SOURCES.scripts),
  tasks: read(LOCK_SOURCES.tasks),
};
export const MANIFEST = settled(
  C.decodeContractLockManifestJson(read(LOCK_PATH))
);
const GOVERNANCE_STATUSES = Rec.fromEntries(
  Arr.map(MANIFEST.governanceFiles ?? [], (entry) => [
    entry.path,
    {
      status: "present" as const,
      sha256: C.computeGovernanceSha256(
        fs.readFileSync(path.join(ROOT, entry.path))
      ),
    },
  ])
);

const mutate = (raw: Raw, name: Name): Raw | undefined => {
  const { file = "workflow", find, replace } = mutationOf(name);
  const [before, ...after] = Str.split(find)(raw[file]);
  return after.length > 0
    ? { ...raw, [file]: `${before}${replace}${Arr.join(after, find)}` }
    : undefined;
};

const lock = (
  raw: Raw,
  manifest = MANIFEST,
  baseManifest?: C.ContractLockManifest
) =>
  C.evaluateContractLock({
    manifest,
    ...(baseManifest === undefined ? {} : { baseManifest }),
    workflows: { [LOCK_SOURCES.workflow]: raw.workflow },
    observedInvariants: settled(observeLock({ raw, manifest })),
    ...(manifest.governanceFiles === undefined
      ? {}
      : { governanceFileStatuses: GOVERNANCE_STATUSES }),
  });

export const brokenBy = (verdict: C.ContractLockVerdict) =>
  Arr.dedupe(
    Arr.map(verdict.violations, (v) =>
      Str.startsWith("locked-invariant-")(v.code) ? v.target : v.code
    )
  );

export const remake = (
  edit: Partial<Parameters<typeof C.makeContractLockManifest>[0]>
) =>
  settled(
    C.makeContractLockManifest({
      workflows: MANIFEST.workflows,
      invariants: MANIFEST.invariants,
      ...(MANIFEST.governanceFiles === undefined
        ? {}
        : { governanceFiles: MANIFEST.governanceFiles }),
      ...edit,
    })
  );

export const contractLockSelfOps = {
  lock,
  mutate,
};
