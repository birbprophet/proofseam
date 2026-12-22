import { Schema } from "effect";

import records from "./boundaries.json" with { type: "json" };
import type { Edit } from "./frames.ts";

const Finding = Schema.Struct({ code: Schema.String });
const audit = Schema.decodeSync(
  Schema.fromJsonString(
    Schema.Struct({
      blocking: Schema.Boolean,
      crates: Schema.NonEmptyArray(
        Schema.Struct({ diagnostics: Schema.NonEmptyArray(Finding) })
      ),
    })
  )
)(records.rust.stdout);
const analysis = Schema.decodeSync(
  Schema.fromJsonString(
    Schema.Struct({
      ok: Schema.Boolean,
      findings: Schema.NonEmptyArray(
        Schema.Struct({
          code: Schema.String,
          remediation: Schema.Struct({ after: Schema.String }),
        })
      ),
    })
  )
)(records.effect.stdout);

export interface Boundary {
  readonly title: string;
  readonly copy: string;
  readonly command: string;
  readonly item: Edit;
}

export const boundaries: readonly Boundary[] = [
  {
    title: "The crate stops forbidding unsafe code.",
    copy: "One attribute changes and a raw pointer read follows it in. The audit holds `#![no_std]` crates to `#![forbid(unsafe_code)]`.",
    command: records.rust.command,
    item: {
      file: "src/lib.rs",
      language: "Rust",
      base: records.rust.base,
      head: records.rust.head,
      verdict: audit.crates[0].diagnostics[0].code,
      exit: records.rust.code,
      blocking: audit.blocking,
    },
  },
  {
    title: "One reading skips the Effect clock.",
    copy: `The end time now comes from \`Date.now()\`, so a test clock no longer controls the result. The finding names the fix: \`${analysis.findings[0].remediation.after}\`.`,
    command: records.effect.command,
    item: {
      file: "src/timed.ts",
      language: "Effect 4",
      base: records.effect.base,
      head: records.effect.head,
      verdict: analysis.findings[0].code,
      exit: records.effect.code,
      blocking: !analysis.ok,
    },
  },
];
