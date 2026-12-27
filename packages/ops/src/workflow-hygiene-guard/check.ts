import { lstatSync, readdirSync, readFileSync } from "node:fs";
import * as path from "node:path";

import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { auditWorkflow, formatFinding } from "./audit.ts";

const WORKFLOWS_DIR = ".github/workflows";
const YAML_FILE = /\.ya?ml$/iu;

const decodeUtf8Fatal = (
  bytes: Buffer,
  file: string
): Result.Result<string, string> =>
  Result.try({
    try: () =>
      new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes),
    catch: () => `${file}: invalid UTF-8 bytes`,
  });

const readWorkflows = (
  root: string
): Result.Result<
  ReadonlyArray<{ readonly file: string; readonly content: string }>,
  ReadonlyArray<string>
> => {
  const githubDir = path.join(root, ".github");
  const workflowsDir = path.join(root, WORKFLOWS_DIR);
  const precheck = Result.try({
    try: () => {
      if (lstatSync(githubDir).isSymbolicLink()) {
        return Result.fail([`.github is a symbolic link`]);
      }
      if (
        !lstatSync(workflowsDir).isDirectory() ||
        lstatSync(workflowsDir).isSymbolicLink()
      ) {
        return Result.fail([`${WORKFLOWS_DIR} is not a regular directory`]);
      }
      const entries = readdirSync(workflowsDir, { withFileTypes: true });
      const names = Arr.sort(
        Arr.map(entries, (entry) => entry.name),
        Str.Order
      );
      const problems: Array<string> = [];
      const workflows: Array<{
        readonly file: string;
        readonly content: string;
      }> = [];

      for (const name of names) {
        const rel = `${WORKFLOWS_DIR}/${name}`;
        const full = path.join(workflowsDir, name);
        const stat = lstatSync(full);
        if (stat.isSymbolicLink()) {
          problems.push(`${rel}: symbolic link is not allowed`);
          continue;
        }
        if (!stat.isFile()) {
          problems.push(`${rel}: not a regular file`);
          continue;
        }
        if (!YAML_FILE.test(name)) continue;
        const decoded = decodeUtf8Fatal(readFileSync(full), rel);
        if (Result.isFailure(decoded)) {
          problems.push(decoded.failure);
          continue;
        }
        workflows.push({ file: rel, content: decoded.success });
      }

      if (problems.length > 0) return Result.fail(problems);
      if (workflows.length === 0) {
        return Result.fail([`${WORKFLOWS_DIR}: no workflow YAML files found`]);
      }
      return Result.succeed(workflows);
    },
    catch: (error) => [`cannot read ${WORKFLOWS_DIR}: ${String(error)}`],
  });

  return Result.flatMap(precheck, (inner) => inner);
};

export const checkWorkflowHygiene = (
  root: string
): { readonly exitCode: 0 | 1; readonly text: string } => {
  const loaded = readWorkflows(root);
  if (Result.isFailure(loaded)) {
    return {
      exitCode: 1,
      text: Arr.join(
        Arr.map(loaded.failure, (line) => `workflow hygiene guard: ${line}\n`),
        ""
      ),
    };
  }

  const findings = Arr.flatMap(loaded.success, (wf) => auditWorkflow(wf));
  if (findings.length === 0) {
    return {
      exitCode: 0,
      text: `workflow hygiene guard: ${String(loaded.success.length)} workflows satisfy release hygiene invariants\n`,
    };
  }

  return {
    exitCode: 1,
    text: Arr.join(
      Arr.map(
        findings,
        (finding) => `workflow hygiene guard: ${formatFinding(finding)}\n`
      ),
      ""
    ),
  };
};
