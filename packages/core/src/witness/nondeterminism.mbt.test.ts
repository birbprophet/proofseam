import { partitionControls } from "../split-suite.fake.ts";
import {
  testConstantFolding,
  testEquivalentAlternatives,
  testIndirectDateReads,
  testUnresolvedComputedAccess,
} from "./nondeterminism/folding-and-computed.fake.ts";
import {
  testModuleLoaderAliasChains,
  testNodeModuleImports,
  testShadowedLoaderName,
  testTypeOnlyAndAmbientImports,
} from "./nondeterminism/imports-and-shadowing.fake.ts";
import {
  testDateCallAndConstruction,
  testMixedFileLines,
  testOverwritingVsReading,
  testWrappedAndAliasedSources,
} from "./nondeterminism/sources-and-dates.fake.ts";

const DELEGATED = [
  "ignores a type-only or ambient import and follows the same import at run time",
  "separates overwriting a source from reading it",
  "follows a module loader through any chain of aliases",
  "holds each reachable global once however many equivalent alternatives lead to it",
  "folds constant expressions and local const strings for dynamic member access and module loads",
  "detects indirect wall-clock reads via Reflect and Date invocation helpers",
  "fails closed on unresolved computed property accesses on tracked globals and modules",
] as const;

const it = partitionControls(DELEGATED);

it.effect(
  "follows Node modules through every import form",
  testNodeModuleImports,
  { timeout: 60_000 }
);

it.effect(
  "ignores a type-only or ambient import and follows the same import at run time",
  testTypeOnlyAndAmbientImports,
  { timeout: 60_000 }
);

it.effect(
  "ignores a local function that only shares the loader's name",
  testShadowedLoaderName,
  { timeout: 60_000 }
);

it.effect(
  "reports a date exactly when it is called as a function or may be built without a value",
  testDateCallAndConstruction,
  { timeout: 60_000 }
);

it.effect(
  "finds a source through any mix of spellings, wrappers, and aliases, only on the line that obtains it",
  testWrappedAndAliasedSources,
  { timeout: 60_000 }
);

it.effect(
  "separates overwriting a source from reading it",
  testOverwritingVsReading,
  { timeout: 60_000 }
);

it.effect(
  "reports exactly the nondeterministic lines of a mixed file",
  testMixedFileLines,
  { timeout: 60_000 }
);

it.effect(
  "follows a module loader through any chain of aliases",
  testModuleLoaderAliasChains,
  { timeout: 60_000 }
);

it.effect(
  "holds each reachable global once however many equivalent alternatives lead to it",
  testEquivalentAlternatives,
  { timeout: 60_000 }
);

it.effect(
  "folds constant expressions and local const strings for dynamic member access and module loads",
  testConstantFolding,
  { timeout: 60_000 }
);

it.effect(
  "detects indirect wall-clock reads via Reflect and Date invocation helpers",
  testIndirectDateReads,
  { timeout: 60_000 }
);

it.effect(
  "fails closed on unresolved computed property accesses on tracked globals and modules",
  testUnresolvedComputedAccess,
  { timeout: 60_000 }
);
