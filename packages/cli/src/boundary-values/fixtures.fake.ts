export const unsafe = "PROOFSEAM_UNSAFE_CODE";
export const ambient = "PROOFSEAM_NONDETERMINISM";
export const unresolved = "PROOFSEAM_UNVERIFIED_DEPENDENCY";
export const allow = [
  "effect",
  "effect/Effect",
  "effect/ManagedRuntime",
  "node:module",
  "node:process",
];
export const runners = [
  "runSync",
  "runSyncExit",
  "runPromise",
  "runPromiseExit",
  "runCallback",
  "runFork",
  "runForkWith",
];
export const sources = ["eval", "require", "createRequire", "getBuiltinModule"];
export const roots = ["self", "global", "window", "globalThis"];

export const origins = [
  ["Date", "new Date()", ambient],
  ["Math", "Math.random()", ambient],
  ["process", "process.env", ambient],
  ["performance", "performance.now()", ambient],
  ["Function", "Function('')", unsafe],
  ["require", "require('lib')", unsafe],
] as const;
