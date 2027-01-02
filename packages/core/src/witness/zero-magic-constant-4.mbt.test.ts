import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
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
