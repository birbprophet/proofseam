import { existsSync, readFileSync, writeFileSync } from "node:fs";

import { TestRunner } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

type Suite = Parameters<TestRunner["onBeforeRunSuite"]>[0];
type Task = Suite["tasks"][number];

const selected = (suite: Suite): Array<Task> =>
  Arr.flatMap(suite.tasks, (task): Array<Task> => {
    if (task.mode !== "run" && task.mode !== "queued") return [];
    return task.type === "suite" ? selected(task) : [task];
  });

const readText = (file: string) =>
  new TextDecoder("utf-8", { fatal: true }).decode(readFileSync(file));
const decodePlan = S.decodeSync(
  S.fromJsonString(
    S.Struct({
      progress: S.String,
      jobs: S.Array(
        S.Struct({
          test: S.String,
          report: S.String,
          edit: S.optionalKey(S.Struct({ target: S.String })),
          killedBy: S.optionalKey(S.String),
        })
      ),
    })
  )
);

const currentJob = (plan: string, file: string) => {
  const { progress, jobs } = decodePlan(readText(plan));
  const index = existsSync(progress)
    ? Str.split("\n")(readText(progress)).length - 1
    : 0;
  const job = jobs[index];
  if (!job || job.test !== file)
    throw new Error(`Unresolved Formal job ${index} for ${file}`);
  return job;
};

interface Outcome {
  readonly fullName: string;
  readonly result?:
    | {
        readonly state: string;
        readonly errors?:
          | ReadonlyArray<{ readonly name?: string | undefined }>
          | undefined;
      }
    | undefined;
}
const eligible = (task: Outcome) => {
  const errors = task.result?.errors ?? [];
  return (
    task.result?.state === "fail" &&
    errors.length > 0 &&
    Arr.every(
      errors,
      (e) => e.name === "AssertionError" || e.name === "ExhaustiveViolation"
    )
  );
};

export const probeProblem = ({
  name,
  filtered,
  selectedTests,
}: {
  readonly name: string;
  readonly filtered: boolean;
  readonly selectedTests: ReadonlyArray<Outcome>;
}) => {
  if (!filtered) return "diagnostic retry";
  const literal = Str.replace(/[.*+?^${}()|[\]\\]/gu, "\\$&")(name);
  const pattern = new RegExp(
    `(?:^| > )${Str.replaceAll(" ", "(?: >)? ")(literal)}$`,
    "u"
  );
  const [task] = selectedTests;
  if (!task || selectedTests.length !== 1 || !pattern.test(task.fullName))
    return "expected exactly one named test";
  if (eligible(task)) return undefined;
  return task.result?.errors?.[0]?.name ?? task.result?.state ?? "no result";
};

export default class WitnessRunner extends TestRunner {
  private witnesses: Array<Task> = [];

  private readonly plan = Effect.runSync(
    Config.String("FORMAL_MUTANT_PLAN").pipe(Config.withDefault(""))
  );

  override async onBeforeRunSuite(suite: Suite) {
    await super.onBeforeRunSuite(suite);
    if (suite === suite.file) {
      if (this.plan) this.config.bail = 0;
      this.witnesses = selected(suite);
    }
  }

  override async onAfterRunSuite(suite: Suite) {
    await super.onAfterRunSuite(suite);
    if (suite !== suite.file || !suite.result) return;
    const skipped = Arr.filter(
      this.witnesses,
      (task) => task.mode === "skip" || task.result?.state === "skip"
    );
    const job = this.plan
      ? currentJob(this.plan, suite.file.filepath)
      : undefined;
    const record = job && `${job.report}.runtime-skip`;
    const messages = Arr.map(
      skipped,
      (task) => `Runtime skip: ${task.fullName}`
    );
    if (job?.edit) {
      const name = job.killedBy ?? "";
      const problem = probeProblem({
        name,
        filtered: this.config.testNamePattern !== undefined,
        selectedTests: this.witnesses,
      });
      if (problem !== undefined) {
        const failed = Arr.map(
          Arr.filter(this.witnesses, eligible),
          (t) => t.fullName
        );
        messages.push(
          `Named probe "${name}": ${problem}. Assertions: ${Arr.join(failed, " | ")}`
        );
      }
    }
    if (record) {
      if (existsSync(record)) {
        const prior = readText(record);
        if (Arr.join(messages, "\n") !== prior) messages.unshift(prior);
      } else if (messages.length > 0)
        writeFileSync(record, Arr.join(messages, "\n"), { flag: "wx" });
    }
    if (messages.length > 0) {
      suite.result.state = "fail";
      suite.result.errors ??= [];
      suite.result.errors.push({
        name: job?.edit ? "InvalidWitness" : "RuntimeSkip",
        message: Arr.join(messages, "\n"),
      });
    }
  }
}
