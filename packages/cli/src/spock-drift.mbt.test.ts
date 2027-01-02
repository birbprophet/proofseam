import { it } from "@effect/vitest";

import {
  testAggregateStatefulDriftPeer,
  testRelativeSpockBinAndPath,
} from "./spock-drift/cli-execution.fake.ts";
import {
  testFormalPreflight,
  testSpockBinaryDiscovery,
  testSpockDriftOutputParser,
} from "./spock-drift/discovery-and-parser.fake.ts";

it.live(
  "spock binary discovery resolves SPOCK_BIN, peer packages, formal-shared spock-cli, and PATH while refusing mismatches fail-closed",
  testSpockBinaryDiscovery
);

it.live(
  "spock drift output parser enforces strict schema, model, spec, exit code, and trace invariants",
  testSpockDriftOutputParser
);

it.live(
  "relative SPOCK_BIN and PATH run only the caller binary from the drift spec directory",
  testRelativeSpockBinAndPath,
  { timeout: 120_000 }
);

it.live(
  "aggregate stateful-drift runs with peer z3-solver and spock-cli without @milkenjoyer/formal and refuses missing or mismatched spock-cli",
  testAggregateStatefulDriftPeer,
  { timeout: 120_000 }
);

it.live(
  "formal preflight refuses mismatched SPOCK_BIN and missing or mismatched formal spock-cli",
  testFormalPreflight
);
