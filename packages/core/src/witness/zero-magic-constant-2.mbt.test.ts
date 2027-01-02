import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT refuses inline require and dynamic import values without a binding",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT follows createRequire loaders and statically keyed promise settlement",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT inspects executable children of external loads",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT refuses imported constants under any name without governed provenance",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT refuses renamed, re-exported, and name-colliding Rust imports in value and const generic positions",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT requires governed import or live-state call provenance for trusted names",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT refuses a governed value once its alias chain reaches the hop limit",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT keeps glob, generic, and call-only trust from vouching for external Rust values",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT refuses computed access to the node:module loader namespace",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT scopes blocks lexically and refuses exhausted, macro-made, and prelude-named Rust values",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT accepts versioned governed config, live chain state, and explicit trivial identities in TS/JS and Rust",
  ],
  suite: () => import("./zero-magic-constant.mbt.test.ts"),
});
