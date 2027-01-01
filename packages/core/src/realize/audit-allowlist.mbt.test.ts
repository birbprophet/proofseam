import { assert, it } from "@effect/vitest";
import { AllowedNoStdDep } from "@proofseam/core/contract";
import {
  mergeCrateAllowlists,
  parseAllowedDepFlag,
  prepareRustSyntax,
} from "@proofseam/core/realize";
import * as Arbitrary from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import {
  runManifestShapesRefused,
  runRefusesDuplicateConfigKeys,
  runRefusesMalformedAllowlist,
} from "./audit-allowlist/config-and-manifest.fake.ts";
import {
  runDevCrateLikeNames,
  runProductionModuleFiles,
  runUnlistedCratePaths,
  runUnlistedDepsAndDigests,
} from "./audit-allowlist/paths-and-modules.fake.ts";

await Effect.runPromise(prepareRustSyntax());

const pins = Arbitrary.array(
  Arbitrary.schema(
    Schema.Struct({
      name: Schema.Literals(["libm", "bitflags", "fixed"]),
      patch: Schema.Literals([0, 1]),
    })
  ),
  { maxLength: 5 }
);

it.effect(
  "refuses malformed or conflicting allowlist input before auditing",
  runRefusesMalformedAllowlist,
  { timeout: 60_000 }
);

it.effect(
  "refuses duplicate config keys in decodeProofseamConfig and realize audit and verify",
  runRefusesDuplicateConfigKeys,
  { timeout: 60_000 }
);

it.effect(
  "keeps malformed, undeclared, and unsupported manifest shapes refused under a full allowlist",
  runManifestShapesRefused,
  { timeout: 60_000 }
);

it.effect(
  "accepts names that only look like a dev crate, except where macros could turn them into paths",
  runDevCrateLikeNames,
  { timeout: 60_000 }
);

it.effect(
  "refuses every spelling of a path into a crate that production code does not depend on",
  runUnlistedCratePaths,
  { timeout: 60_000 }
);

it.effect(
  "refuses each unlisted dependency, feature, and crate type and records what was allowed",
  runUnlistedDepsAndDigests,
  { timeout: 60_000 }
);

it.effect(
  "checks a module file whenever production code declares it, with or without r#",
  runProductionModuleFiles,
  { timeout: 60_000 }
);

it.prop(
  "merges allowlists as an order-free union that never picks between two pins",
  [pins, pins],
  ([left, right]) => {
    const list = (xs: typeof left) => ({
      allowedNoStdDeps: Arr.map(xs, (x) =>
        Schema.decodeSync(AllowedNoStdDep)({
          name: x.name,
          exactVersion: `=1.0.${String(x.patch)}`,
        })
      ),
    });
    const rows = Arr.dedupe(
      Arr.map([...left, ...right], (x) => `${x.name}@=1.0.${String(x.patch)}`)
    );
    const clash =
      new Set(Arr.map([...left, ...right], (x) => x.name)).size !== rows.length;
    const expected = clash
      ? "conflict"
      : Result.getOrElse(
          Result.all(
            Arr.map(Arr.sort(rows, Order.String), parseAllowedDepFlag)
          ),
          () => "unparsed"
        );
    for (const lists of [
      [list(left), list(right)],
      [list(right), list(left)],
    ])
      assert.deepStrictEqual(
        Result.match(mergeCrateAllowlists(lists), {
          onFailure: () => "conflict" as const,
          onSuccess: (merged) => [...merged.allowedNoStdDeps],
        }),
        expected
      );
  },
  30_000
);
