import { existsSync, readFileSync, writeFileSync } from "node:fs";

import { TestRunner } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";

type Suite = Parameters<TestRunner["onBeforeRunSuite"]>[0];
type Task = Suite["tasks"][number];

const selected = (suite: Suite): Array<Task> =>
  Arr.flatMap(suite.tasks, (task): Array<Task> => {
    if (task.mode !== "run" && task.mode !== "queued") return [];
    return task.type === "suite" ? selected(task) : [task];
  });

export default class WitnessRunner extends TestRunner {
  private witnesses: Array<Task> = [];

  private readonly plan = Effect.runSync(
    Config.String("FORMAL_MUTANT_PLAN").pipe(Config.withDefault(""))
  );

  override cancel(reason: Parameters<TestRunner["cancel"]>[0]) {
    if (this.plan && reason === "test-failure") return;
    super.cancel(reason);
  }

  override async onBeforeRunSuite(suite: Suite) {
    await super.onBeforeRunSuite(suite);
    if (suite === suite.file) this.witnesses = selected(suite);
  }

  override async onAfterRunSuite(suite: Suite) {
    await super.onAfterRunSuite(suite);
    if (suite !== suite.file || !suite.result) return;
    const skipped = Arr.filter(
      this.witnesses,
      (task) => task.mode === "skip" || task.result?.state === "skip"
    );
    const record = this.plan && `${this.plan}.runtime-skip`;
    const messages = Arr.map(
      skipped,
      (task) => `Runtime skip: ${task.fullName}`
    );
    if (record) {
      if (existsSync(record)) {
        if (messages.length === 0)
          messages.push(
            new TextDecoder("utf-8", { fatal: true }).decode(
              readFileSync(record)
            )
          );
      } else if (messages.length > 0)
        writeFileSync(record, Arr.join(messages, "\n"), { flag: "wx" });
    }
    if (messages.length > 0) {
      suite.result.state = "fail";
      suite.result.errors ??= [];
      suite.result.errors.push({
        name: "RuntimeSkip",
        message: Arr.join(messages, "\n"),
      });
    }
  }
}
