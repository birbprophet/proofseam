import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { validateConfigPairTexts } from "../../realize/config-pair.ts";
import { readTraceDeclarations } from "../../realize/trace-declaration.ts";
import {
  decodeMutationUniquenessToml,
  evaluateMutationUniquenessTomlWithSources,
} from "../mutation-uniqueness.ts";
import { encodeTraceJson } from "../transcript.ts";
import { BASE_SOURCES } from "./suite-seam-fixtures.fake.ts";

export const registerSeamTomlSuite = (): void => {
  it.live(
    "decodes declarative proofseam.toml seam-mutation and proof-claim sections fail-closed",
    () =>
      Effect.gen(function* () {
        const unifiedToml = `[[trace-diff]]
name = "step_seam"
reference = ["node", "src/ref.ts"]
candidate = ["python3", "src/cand.py"]
rows = 1
timeout_ms = 1000
max_bytes = 4096
fields = [{ name = "ok", type = "boolean" }]
must_hit = [{ name = "hit", field = "ok", value = true }]

[[seam-mutation]]
name = "cand_offset"
seam = "step_seam"
side = "candidate"
file = "src/cand.py"
reference_file = "src/ref.ts"
candidate_file = "src/cand.py"
find = "x + 1"
replace = "x + 2"
oracle = { kind = "mbt", target = "tests/seam.mbt.test.ts", check = "seam step agrees" }
observation = { killed = true, exit_code = 1, killed_by = "seam step agrees" }

[[proof-claim]]
name = "step_gt_universal"
file = "lean/Seam.lean"
theorem = "step_gt"
claimed_scope = "universal"
`;
        const decodedToml = decodeMutationUniquenessToml(unifiedToml);
        assert.isTrue(Result.isSuccess(decodedToml));

        const verdict = evaluateMutationUniquenessTomlWithSources({
          toml: unifiedToml,
          sources: BASE_SOURCES,
          requireUniversal: true,
        });
        assert.isTrue(verdict.accepted, encodeTraceJson(verdict));
        assert.strictEqual(verdict.totals.seamMutations, 1);
        assert.strictEqual(verdict.totals.universalProofs, 1);
        assert.strictEqual(verdict.totals.verifiedOracles, 1);

        const traceRes = readTraceDeclarations(unifiedToml);
        assert.isTrue(Result.isSuccess(traceRes));

        const pairOk = validateConfigPairTexts({
          tomlText: unifiedToml,
          jsonText: JSON.stringify({ version: 1 }),
        });
        assert.isTrue(Result.isSuccess(pairOk));

        const jsonWrongFile = validateConfigPairTexts({
          tomlText: unifiedToml,
          jsonText: JSON.stringify({ version: 1, "seam-mutation": [] }),
        });
        assert.isTrue(Result.isFailure(jsonWrongFile));
        if (Result.isFailure(jsonWrongFile))
          assert.include(
            jsonWrongFile.failure.message,
            "seam-mutation belongs in proofseam.toml"
          );

        const seamOnlyBlock = `
[[seam-mutation]]
name = "cand_offset"
seam = "undeclared_seam"
side = "candidate"
file = "src/cand.py"
find = "x + 1"
replace = "x + 2"
oracle = { kind = "mbt", target = "tests/seam.mbt.test.ts", check = "seam step agrees" }
observation = { killed = true, exit_code = 1, killed_by = "seam step agrees" }
`;

        const validAbsTraceToml = `[[trace-diff]]
name = "step_seam"
reference = ["node", "src/ref.ts"]
candidate = ["python3", "src/cand.py"]
rows = 2
timeout_ms = 1000
max_bytes = 4096
fields = [{ name = "val", type = "float", comparator = "abs", epsilon = 0.1, range = { min = 0.0, max = 10.0 } }]
must_hit = [{ name = "hit", field = "val", value = 5.0, op = "gte" }]
faults = [{ name = "bump", field = "val", value = 1.0, tick = 0 }]
${seamOnlyBlock.replace('seam = "undeclared_seam"', 'seam = "step_seam"')}`;
        assert.isTrue(
          Result.isSuccess(decodeMutationUniquenessToml(validAbsTraceToml))
        );
        assert.isTrue(
          Result.isSuccess(
            decodeMutationUniquenessToml(
              validAbsTraceToml
                .replace("epsilon = 0.1", "epsilon = 6.0")
                .replace("value = 1.0", "value = 3.0")
            )
          )
        );
        assert.isTrue(
          Result.isSuccess(
            decodeMutationUniquenessToml(
              validAbsTraceToml
                .replace("rows = 2", "rows = 1")
                .replace("epsilon = 0.1", "epsilon = 3.5")
                .replace(
                  'must_hit = [{ name = "hit", field = "val", value = 5.0, op = "gte" }]',
                  'must_hit = [{ name = "hit", field = "val", value = 5.0 }]'
                )
            )
          )
        );

        const badTomls = [
          unifiedToml.replace('seam = "step_seam"', 'seam = "unknown_seam"'),
          "version = 1\n" + unifiedToml,
          unifiedToml + "\n[bogus]\na = 1\n",
          unifiedToml +
            '\n[[seam-mutation]]\nname = "cand_offset"\nseam = "step_seam"\nside = "candidate"\nfile = "src/cand.py"\nfind = "x"\nreplace = "y"\noracle = { kind = "mbt", target = "tests/seam.mbt.test.ts", check = "seam step agrees" }\n',
          `[[trace-diff]]\nname = "only_trace"\nreference = ["a"]\ncandidate = ["b"]\nrows = 1\ntimeout_ms = 100\nmax_bytes = 100\nfields = [{ name = "h", type = "boolean" }]\nmust_hit = [{ name = "m", field = "h", value = true }]\n`,
          '[[seam-mutation]]\nname = "bad_occ"\nseam = "s"\nside = "candidate"\nfile = "src/cand.py"\nfind = "x"\nreplace = "y"\noccurrence = 1.5\noracle = { kind = "mbt", target = "tests/seam.mbt.test.ts", check = "c" }\n',
          `trace-diff = [{}]\n${seamOnlyBlock}`,
          `trace-diff = []\n${seamOnlyBlock}`,
          `trace-diff = []\n[[proof-claim]]\nname = "step_gt_universal"\nfile = "lean/Seam.lean"\ntheorem = "step_gt"\nclaimed_scope = "universal"\n`,
          unifiedToml.replace(
            'must_hit = [{ name = "hit", field = "ok", value = true }]',
            "must_hit = []"
          ),
          unifiedToml.replace(
            'must_hit = [{ name = "hit", field = "ok", value = true }]',
            'must_hit = [{ name = "hit", field = "missing", value = true }]'
          ),
          unifiedToml.replace(
            'must_hit = [{ name = "hit", field = "ok", value = true }]',
            'must_hit = [{ name = "hit", field = "ok", value = "not_bool" }]'
          ),
          unifiedToml.replace(
            'must_hit = [{ name = "hit", field = "ok", value = true }]',
            'must_hit = [{ name = "hit", field = "ok", value = true, op = "gte" }]'
          ),
          validAbsTraceToml.replace("value = 5.0", "value = 0.0"),
          unifiedToml.replace(
            'fields = [{ name = "ok", type = "boolean" }]',
            'fields = [{ name = "ok", type = "boolean", comparator = "exact", epsilon = 0.1 }]'
          ),
          validAbsTraceToml.replace(", epsilon = 0.1", ""),
          validAbsTraceToml.replace("epsilon = 0.1", "epsilon = -0.1"),
          validAbsTraceToml.replace(
            'comparator = "abs", epsilon = 0.1',
            'comparator = "rel", epsilon = 1.0'
          ),
          validAbsTraceToml.replace(
            'comparator = "abs", epsilon = 0.1',
            'comparator = "angle", epsilon = 0.1'
          ),
          validAbsTraceToml.replace(
            'faults = [{ name = "bump", field = "val", value = 1.0, tick = 0 }]',
            ""
          ),
          validAbsTraceToml
            .replace("epsilon = 0.1", "epsilon = 6.0")
            .replace("value = 1.0", "value = 5.0"),
          validAbsTraceToml
            .replace("epsilon = 0.1", "epsilon = 5.0")
            .replace("value = 1.0", "value = 5.0"),
          validAbsTraceToml
            .replace("rows = 2", "rows = 1")
            .replace("epsilon = 0.1", "epsilon = 5.0")
            .replace(
              'must_hit = [{ name = "hit", field = "val", value = 5.0, op = "gte" }]',
              'must_hit = [{ name = "hit", field = "val", value = 5.0 }]'
            ),
          validAbsTraceToml
            .replace("rows = 2", "rows = 1")
            .replace("epsilon = 0.1", "epsilon = 5.0")
            .replace(
              'must_hit = [{ name = "hit", field = "val", value = 5.0, op = "gte" }]',
              'must_hit = [{ name = "hit", field = "val", value = 6.0, op = "lte" }]'
            ),
          validAbsTraceToml
            .replace("epsilon = 0.1", "epsilon = 5.0")
            .replace(
              'must_hit = [{ name = "hit", field = "val", value = 5.0, op = "gte" }]',
              'must_hit = [{ name = "lo", field = "val", value = 4.0 }, { name = "hi", field = "val", value = 6.0 }]'
            ),
          validAbsTraceToml.replace("epsilon = 0.1", "epsilon = 10.0"),
          unifiedToml.replace(
            'fields = [{ name = "ok", type = "boolean" }]',
            'fields = [{ name = "ok", type = "boolean", comparator = "bogus" }]'
          ),
        ] as const;

        const badMatrix = yield* exhaustive({
          axes: { bad: badTomls },
          prop: ({ bad }) =>
            Effect.sync(() => {
              assert.isTrue(
                Result.isFailure(decodeMutationUniquenessToml(bad)),
                bad
              );
            }),
        });
        assert.strictEqual(
          badMatrix._tag,
          "Passed",
          encodeTraceJson(badMatrix)
        );

        const wrongOwner = decodeMutationUniquenessToml(
          "version = 1\n" + unifiedToml
        );
        assert.isTrue(Result.isFailure(wrongOwner));
        if (Result.isFailure(wrongOwner)) {
          assert.include(wrongOwner.failure, "belongs in proofseam.json");
        }

        const badTraceRef = readTraceDeclarations(
          unifiedToml.replace('seam = "step_seam"', 'seam = "undeclared_seam"')
        );
        assert.isTrue(Result.isFailure(badTraceRef));
      })
  );
};
