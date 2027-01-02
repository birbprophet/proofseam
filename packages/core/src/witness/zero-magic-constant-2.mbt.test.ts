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
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT honors visible names, inner block imports, and macro path origins in Rust",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT bounds resolver work per lookup across globs and members",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT tracks node:module members through unrecognized properties",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT resolves crate paths and prelude names through every enclosing Rust scope",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT refuses names read after the resolver has spent its work for the file",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT refuses opaque array and nested destructuring of node:module",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT refuses opaque destructuring of loader namespaces at any depth",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT lets only glob-reachable modules rename a crate in a use path",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT searches glob-reachable modules completely, linearly, and up to the hop limit",
    "@proofseam/core Zero-Magic-Constant Formula Gate MBT charges every request and supplier pairing and adds up hops across globs",
  ],
  suite: () => import("./zero-magic-constant.mbt.test.ts"),
});
