import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { it } from "../../../core/src/split-suite.fake.ts";
import * as driver from "../../../core/src/verifier/lean-driver.ts";
import { helper, isClosed, NAMES } from "./fixtures.fake.ts";
import {
  auditDriver,
  type ComposedRecord,
  DRIVER_PATH,
  DRIVER_PATHS,
  guardVerdict,
} from "./source.ts";

const readUtf8 = (file: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(readFileSync(file));

const ROOT = path.resolve(import.meta.dirname, "../../../..");
const SOURCE = readUtf8(path.join(ROOT, DRIVER_PATH));
const ALL_SOURCES = Arr.map(DRIVER_PATHS, (rel) => ({
  path: rel,
  source: readUtf8(path.join(ROOT, rel)),
}));
const EXTRA_SOURCES = Arr.filter(
  ALL_SOURCES,
  ({ path: rel }) => rel !== DRIVER_PATH
);

const Manifest = Schema.fromJsonString(
  Schema.Struct({
    guard: Schema.Struct({ steps: Schema.Array(Schema.Unknown) }),
  })
);

const COMMANDS = {
  elaborator: [
    "elab",
    '"import_state% "',
    ...Str.split(
      "n : ident : term => Term.mkConst ( mkPrivateNameCore ` Lean.Environment n.getId )",
      " "
    ),
  ],
  instance: Str.split(
    "private local instance : MonadEnv ( ReaderT Environment IO ) := ⟨ read , fun _ => pure ( ) ⟩",
    " "
  ),
  opened: ["open", "Lean"],
  openedTwice: ["open", "Lean", "Elab"],
  entries: Str.split(
    "attribute [ implemented_by checkEntriesUnsafe ] checkEntries",
    " "
  ),
  simp: Str.split(
    "attribute [ implemented_by checkSimpEntriesUnsafe ] checkSimpEntries",
    " "
  ),
  generated: Str.split(
    "attribute [ implemented_by checkGeneratedEntriesUnsafe ] checkGeneratedEntries",
    " "
  ),
  record: Str.split(
    "attribute [ implemented_by codeRecordUnsafe ] codeRecord",
    " "
  ),
};

const COMMAND_SLOTS = Arr.flatMap(Rec.keys(COMMANDS), (form) =>
  Arr.makeBy(COMMANDS[form].length, (nth) => ({ form, slot: nth + 1 }))
);

const STAND_INS = {
  DRV_SRC: "open Lean\ndef main := a\n",
  OLEAN_INSPECTOR: "open Lean\ndef main := a\n",
};

const AFTER = {
  definition: "\ndef x := 1",
  placeholder: "${''}\ndef x := 1",
  value: "${''} throw\ndef x := 1",
  name: "${''} Other\ndef x := 1",
  lines: "\n${''}\nthrow\ndef x := 1",
  hidden: "${'throw'}\ndef x := 1",
};

const FRAGMENTS = {
  ...Rec.map(COMMANDS, (words) => Arr.join(words, " ")),
  letBinding: "def y := do\n  let ${'throw'} := f",
  parameter: "def y (a ${'throw'} : F) := do",
  lambda: "def y := fun ${'throw'} => a",
  declared: "def ${'throw'} := a",
  clause: "def y := f where\n  a := b\n  ${'throw'} (s) := s",
  assigned: "def y := do\n  ${'throw'} := f",
  fetched: "def y := do\n  ${'throw'} ← f",
  quoted: "def y := do\n  «${'throw'}» := f",
};

const audit = (source: string, composed: ComposedRecord) =>
  auditDriver({ source, composed });

const HANDLER =
  /(catch _ =>|\(fun _ =>) (?:\w+\.restore|unresolved "[^"]*"|pure \.bad)/gu;
const WEAK = ["pure false", "return true", "pure none", "pure ()", "pure []"];

const PROGRAMS = {
  DRV_SRC: driver.DRV_SRC,
  OLEAN_INSPECTOR: driver.OLEAN_INSPECTOR,
  EXTRA: "",
};
const HIDDEN = "\ndef soft := try m catch _ => pure false\n";

export const registerCommandAndAuditTests = (): void => {
  it.effect(
    "never takes a template placeholder for the end of an audited command or for a bound name",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { fragment: Rec.keys(FRAGMENTS), after: Rec.keys(AFTER) },
          prop: ({ fragment, after }) =>
            Effect.sync(() => {
              const lean = `${FRAGMENTS[fragment]}${AFTER[after]}`;
              const text = Str.replaceAll(/`/gu, "\\`")(lean);
              const source = `const hidden = \`${text}\`;\n`;
              const isSound =
                after === "definition" &&
                Arr.contains<string>(Rec.keys(COMMANDS), fragment);
              assert.strictEqual(
                audit(source, STAND_INS).length === 0,
                isSound,
                lean
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "fails closed on unreadable modules, missing programs, and handlers assembled from parts",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            source: [
              SOURCE,
              "export const = `",
              "export const x = String.raw`\\u`;",
            ],
            program: ["DRV_SRC", "OLEAN_INSPECTOR", "EXTRA"] as const,
            edit: [
              "keep",
              "drop",
              "blank",
              "soften",
              "cut",
              "open",
              "cross",
              "close",
            ] as const,
          },
          prop: ({ source, program, edit }) =>
            Effect.sync(() => {
              const text = PROGRAMS[program];
              const composed = {
                ...driver,
                [program]: {
                  keep: text,
                  drop: undefined,
                  blank: "",
                  soften: `${text}${HIDDEN}`,
                  cut: `${text}\ndef x := "`,
                  open: `${text}\ndef x := (`,
                  cross: `${text}\ndef x := (]`,
                  close: `${text}\ndef x := )`,
                }[edit],
              };
              const isSound =
                source === SOURCE &&
                (edit === "keep" ||
                  (program === "EXTRA" &&
                    (edit === "drop" || edit === "blank")));
              const problems = audit(source, composed);
              assert.strictEqual(problems.length === 0, isSound, edit);
              assert.strictEqual(
                guardVerdict(problems).exitCode,
                isSound ? 0 : 1
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "runs in toolchain guard, passes on this tree, and refuses the driver after weakening any one handler",
    () =>
      Effect.gen(function* () {
        const manifest = yield* Schema.decodeEffect(Manifest)(
          readUtf8(path.join(ROOT, "toolchain.manifest.json"))
        );
        const script = "packages/ops/src/driver-catch-guard.ts";
        assert.deepInclude(manifest.guard.steps, {
          name: "driver-catch",
          cmd: "bun",
          args: ["run", script],
        });
        const run = spawnSync("bun", ["run", script], {
          cwd: ROOT,
          encoding: "utf8",
        });
        assert.strictEqual(run.status, 0, run.stdout + run.stderr);
        assert.include(run.stdout, "fails closed");
        assert.deepStrictEqual(
          auditDriver({
            source: SOURCE,
            sources: EXTRA_SOURCES,
            composed: driver,
          }),
          []
        );
        const weakened = Arr.flatMap(ALL_SOURCES, ({ path: rel, source }) =>
          Arr.flatMap(
            Arr.fromIterable(Str.matchAll(source, HANDLER)),
            ({ 0: text, 1: head = "", index = 0 }) =>
              Arr.map(WEAK, (value) => ({
                path: rel,
                source: `${Str.slice(0, index)(source)}${head} ${value}${Str.slice(index + text.length)(source)}`,
              }))
          )
        );
        const mentions = Arr.flatMap(ALL_SOURCES, ({ source }) =>
          Arr.fromIterable(
            Str.matchAll(source, /catch _ =>|tryCatchRuntimeEx/gu)
          )
        );
        assert.isAtLeast(mentions.length, 15);
        assert.strictEqual(weakened.length, mentions.length * WEAK.length);
        const verdict = yield* exhaustive({
          axes: { weakened },
          prop: ({ weakened: sample }) =>
            Effect.sync(() => {
              assert.isNotEmpty(
                auditDriver({
                  source: sample.path === DRIVER_PATH ? sample.source : SOURCE,
                  sources: Arr.map(EXTRA_SOURCES, (item) =>
                    item.path === sample.path ? sample : item
                  ),
                  composed: driver,
                })
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "accepts an audited command only complete, alone, and with nothing added at any position",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            place: COMMAND_SLOTS,
            before: [0, 1, 2, 3],
            name: ["", ...Rec.keys(NAMES), "«throw»", "(throw)", "Other"],
          },
          prop: ({ place: { form, slot }, before, name }) =>
            Effect.sync(() => {
              const added = [
                ...Arr.makeBy(name === "" ? 0 : before, (n) => `g${String(n)}`),
                ...(name === "" ? [] : [name]),
              ];
              const command = [
                ...Arr.take(COMMANDS[form], slot),
                ...added,
                ...Arr.drop(COMMANDS[form], slot),
              ];
              const lean = helper(`  m\n${Arr.join(command, " ")}\ndef x := m`);
              assert.strictEqual(isClosed(lean), added.length === 0, lean);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );
};
