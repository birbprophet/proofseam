import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "@proofseam/core Zero-Magic-Constant Rust analyzer lifecycle MBT refuses Rust while unavailable and recovers on demand",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT requires governed import or live-state call provenance for trusted names",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT imports without WASM and refuses Rust before either language",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT resolves Rust names through module scopes, re-exports, and associated items",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT fails closed on unparseable files, unsupported targets, empty math scope, and restricted trivial policies",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT refuses imported constants under any name without governed provenance",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT refuses renamed, re-exported, and name-colliding Rust imports in value and const generic positions",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT keeps glob, generic, and call-only trust from vouching for external Rust values",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT refuses inline require and dynamic import values without a binding",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT accepts versioned governed config, live chain state, and explicit trivial identities in TS/JS and Rust",
  ],
  suite: () => import("./zero-magic-constant.mbt.test.ts"),
});
