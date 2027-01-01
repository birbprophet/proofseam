import { it } from "@effect/vitest";

import {
  testDeterministicCoverageEvaluation,
  testInvalidConfigRejection,
} from "./coverage/config-and-evaluation.fake.ts";
import { testGenericImplsAndDefaultExports } from "./coverage/generics-and-defaults.fake.ts";
import { testR2SoundnessFixes } from "./coverage/r2-soundness.fake.ts";
import {
  testRustExportLexing,
  testTsJsExportExtraction,
} from "./coverage/ts-rust-extractors.fake.ts";

it.live(
  "extracts TS and JS exports accurately with exact lines, kind filtering, and parse-error refusal",
  testTsJsExportExtraction
);

it.live(
  "lexes Rust exports cleanly across comments, raw strings, lifetimes, attributes, and visibility modifiers",
  testRustExportLexing
);

it.live(
  "rejects invalid configs, duplicate keys, prototype pollution, and escaping globs fail-closed",
  testInvalidConfigRejection
);

it.live(
  "evaluates seam coverage deterministically with deduping, required kinds, empty refusals, and digest sensitivity",
  testDeterministicCoverageEvaluation
);

it.live(
  "enforces R2 soundness fixes for TS exports, Rust lexer/scoping/visibility, evidence validation, empty-glob groups, canonical diagnostics, and NUL rejection",
  testR2SoundnessFixes
);

it.live(
  "preserves canonical generic impl targets, restricted-module inherent impls, balanced const-generic impl headers, and type-only default identifier exports",
  testGenericImplsAndDefaultExports
);
