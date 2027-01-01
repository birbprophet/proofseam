import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { parseWorkflowYaml } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  BEFORE,
  FIRST,
  importCommits,
  inTempRoot,
  INVALID_BYTE,
  place,
  problemsOf,
  ROOT,
  seed,
  specsText,
  write,
  writeSpecs,
} from "../specs-anchors-harness.fake.ts";
import { checkAnchors, configuredRefs } from "../specs-anchors.ts";

const LOCKED_WORKFLOW = ".github/workflows/ready.yml";
const Workflow = S.Struct({
  on: S.Struct({
    pull_request: S.Unknown,
    push: S.Struct({ branches: S.Array(S.String) }),
    workflow_dispatch: S.Unknown,
  }),
  jobs: S.Struct({
    select: S.Struct({ env: S.Struct({ BASE: S.String }) }),
    static: S.Struct({
      steps: S.Array(S.Struct({ run: S.optionalKey(S.String) })),
    }),
  }),
});

const SHA = Str.repeat(20)("a1");
const ZERO = Str.repeat(40)("0");
const pushOf = (before: string): string =>
  JSON.stringify({ before, after: SHA });
const pullOf = (sha: string): string =>
  JSON.stringify({ before: "HEAD", pull_request: { base: { sha } } });
const PAYLOADS = {
  missing: undefined,
  empty: "",
  truncated: "{",
  list: "[]",
  "no fields": "{}",
  push: pushOf(SHA),
  "first push": pushOf(ZERO),
  "push from HEAD": pushOf("HEAD"),
  "push from nothing": pushOf(""),
  "push from a short commit": pushOf(Str.slice(0, 39)(SHA)),
  "push from a long commit": pushOf(`${SHA}0`),
  "push from capitals": pushOf(Str.toUpperCase(SHA)),
  "push from a number": '{"before":1}',
  "push with a repeated key": `{"before":"HEAD","before":"${SHA}"}`,
  "push with an invalid byte": `{"before":"${SHA}","ref":"${INVALID_BYTE}"}`,
  pull: pullOf(SHA),
  "pull from HEAD": pullOf("HEAD"),
  "pull from nothing": pullOf(""),
  "pull without a base": '{"pull_request":{}}',
  "pull with a repeated key": `{"pull_request":{"base":{"sha":"HEAD","sha":"${SHA}"}}}`,
  "pull with an invalid byte": `{"pull_request":{"base":{"sha":"${SHA}","ref":"${INVALID_BYTE}"}}}`,
} as const;
const pulls = { pull: SHA };
const others = {
  "no fields": "",
  push: "",
  "first push": "",
  "push from HEAD": "",
  "push from nothing": "",
  "push from a short commit": "",
  "push from a long commit": "",
  "push from capitals": "",
  "push from a number": "",
  pull: "",
  "pull from HEAD": "",
  "pull from nothing": "",
  "pull without a base": "",
};
const EVENTS = {
  push: { push: SHA, "first push": "" },
  pull_request: pulls,
  pull_request_target: pulls,
  workflow_dispatch: others,
  schedule: others,
  release: {},
  "": {},
} as const;

export const registerWorkflowAndEventTests = () => {
  it.effect(
    "compares every commit of a push and a pull request with the base the workflow names",
    () =>
      Effect.gen(function* () {
        const workflowText = new TextDecoder("utf-8", { fatal: true }).decode(
          fs.readFileSync(path.join(ROOT, LOCKED_WORKFLOW))
        );
        const yaml = yield* Effect.fromResult(parseWorkflowYaml(workflowText));
        const { jobs } = yield* S.decodeUnknownEffect(Workflow)(yaml);
        assert.strictEqual(
          jobs.select.env.BASE,
          "${{ github.event.pull_request.base.sha || github.event.before || '' }}"
        );
        assert.isTrue(
          Arr.some(jobs.static.steps, ({ run = "" }) =>
            Str.includes("vp exec toolchain guard")(run)
          )
        );
        const verdict = yield* inTempRoot((root) => {
          seed(root);
          const cut = specsText({ one: FIRST });
          const sha = importCommits({
            root,
            commits: {
              root: { specs: specsText({}) },
              first: { parent: "root", specs: specsText(BEFORE) },
              cut: { parent: "first", specs: cut },
              "last cut": { parent: "cut" },
              "last restored": { parent: "cut", specs: specsText(BEFORE) },
            },
          });
          const eventPath = path.join(root, "event.json");
          return exhaustive({
            axes: {
              event: ["push", "pull_request", "workflow_dispatch"] as const,
              last: ["cut", "restored"] as const,
              base: ["", "root"] as const,
            },
            prop: ({ event, last, base }) =>
              Effect.sync(() => {
                const head = sha(`last ${last}`);
                const first = sha("first");
                place({
                  root,
                  head,
                  main: event === "pull_request" ? undefined : head,
                });
                writeSpecs({
                  root,
                  suites: last === "cut" ? { one: FIRST } : BEFORE,
                });
                fs.writeFileSync(
                  eventPath,
                  JSON.stringify(
                    {
                      push: { before: first, after: head },
                      pull_request: {
                        before: sha("cut"),
                        pull_request: { base: { sha: first } },
                      },
                      workflow_dispatch: { ref: "refs/heads/main" },
                    }[event]
                  )
                );
                const configured = configuredRefs({
                  base: base === "" ? base : sha(base),
                  eventName: event,
                  eventPath,
                });
                assert.isTrue(Result.isSuccess(configured));
                if (Result.isFailure(configured)) return;
                assert.deepStrictEqual(
                  configured.success,
                  Arr.filter(
                    [
                      base === "" ? base : sha(base),
                      event === "workflow_dispatch" ? "" : first,
                    ],
                    Str.isNonEmpty
                  )
                );
                const label = JSON.stringify({ event, last, base });
                const problems = problemsOf(
                  checkAnchors({ root, configured: configured.success })
                );
                assert.deepStrictEqual(
                  problems,
                  last === "cut" && event !== "workflow_dispatch"
                    ? [`mbt two: the suite at ${first} is gone`]
                    : [],
                  label
                );
              }),
          });
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const refused = yield* inTempRoot((root) =>
          exhaustive({
            axes: {
              name: R.keys(EVENTS),
              payload: R.keys(PAYLOADS),
              base: ["", "main"] as const,
            },
            prop: ({ name, payload, base }) =>
              Effect.sync(() => {
                const eventPath = path.join(root, "event.json");
                fs.rmSync(eventPath, { force: true });
                const text = PAYLOADS[payload];
                if (text !== undefined)
                  write({ root, file: "event.json", text });
                const refs = configuredRefs({
                  base,
                  eventName: name,
                  eventPath,
                });
                const accepted: Readonly<Record<string, string>> = EVENTS[name];
                const label = JSON.stringify({ name, payload, refs });
                const sha = accepted[payload];
                assert.strictEqual(
                  Result.isSuccess(refs),
                  sha !== undefined,
                  label
                );
                if (Result.isSuccess(refs))
                  assert.deepStrictEqual(
                    refs.success,
                    Arr.filter([base, String(sha)], Str.isNonEmpty),
                    label
                  );
              }),
          })
        );
        assert.strictEqual(refused._tag, "Passed", JSON.stringify(refused));
      }),
    { timeout: 120_000 }
  );
};
