import * as path from "node:path";

import { it } from "@effect/vitest";

import { testGhReleaseView } from "./workflow-hygiene/gh-release-view.fake.ts";
import {
  testPortableGrep,
  testRetiredMacos,
} from "./workflow-hygiene/grep-and-macos.fake.ts";
import {
  testGuardIntegration,
} from "./workflow-hygiene/guard-integration.fake.ts";
import {
  testKcheckException,
  testShaWildcards,
} from "./workflow-hygiene/kcheck-exception-and-sha.fake.ts";
import { testRunnerPolicy } from "./workflow-hygiene/runner-policy.fake.ts";

const ROOT = path.resolve(import.meta.dirname, "../../..");

it.effect(
  "enforces portable grep across runner and command matrices",
  testPortableGrep
);

it.effect(
  "rejects retired macOS runner labels in every placement",
  testRetiredMacos
);

it.effect(
  "refuses non-ubuntu-latest runners across strings, lists, objects, matrices, and unresolvable expressions",
  testRunnerPolicy
);

it.effect(
  "scopes the macos-15 exception strictly to aarch64-apple-darwin in tag-only kcheck-release.yml",
  testKcheckException
);

it.effect(
  "rejects wildcard sha256sum inputs and permits explicit lists",
  testShaWildcards
);

it.effect(
  "enforces fail-closed gh release view error handling",
  testGhReleaseView
);

it.effect(
  "wires into toolchain guard, passes real workflows including kcheck-release.yml, and fails closed on mutant and unreadable inputs",
  () => testGuardIntegration(ROOT),
  { timeout: 60_000 }
);
