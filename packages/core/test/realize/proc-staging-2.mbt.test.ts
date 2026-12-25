import { splitSuite } from "../split-suite.ts";

await splitSuite({
  tests: [
    "pins the tool that toolchain resolution returned until it is resolved again",
    "never runs a command whose oversized view was not completely filled",
    "moves the links of an oversized directory out of the bwrap arguments and keeps every other mount",
    "reports a setup without a usable view as a staging error and stops its runner",
    "separates a failed oversized setup from a command that exits with the same code",
    "runs the verified bytes in one sealed view beside more siblings than bwrap accepts arguments for",
    "runs a command at most once and only believes a complete bwrap report",
  ],
  suite: () => import("./proc-staging.mbt.test.ts"),
});
