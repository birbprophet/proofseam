import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { auditWorkflow } from "../workflow-hygiene-guard/audit.ts";

const indentBlock = (text: string, spaces: string): string =>
  Arr.join(
    Arr.map(Str.split("\n")(text), (line) =>
      line === "" ? "" : `${spaces}${line}`
    ),
    "\n"
  );

export const makeWorkflow = (input: {
  readonly jobYaml: string;
  readonly script: string;
}): string => `name: test
on:
  workflow_dispatch: {}
permissions:
  contents: read
jobs:
  check:
${indentBlock(input.jobYaml, "    ")}
    steps:
      - name: Run check
        run: |
${indentBlock(input.script, "          ")}
`;

export const rulesOf = (content: string) =>
  Arr.map(
    auditWorkflow({ file: ".github/workflows/test.yml", content }),
    (finding) => finding.rule
  );

export const workflowHygieneOps = { indentBlock };
