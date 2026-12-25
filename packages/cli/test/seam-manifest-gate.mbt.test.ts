import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { runCli } from "../src/index.ts";
import { putFile, withConsumer } from "./consumer-harness.ts";

const FILES = {
  "src/pool.ts": "export const reserve = (n: number) => Math.min(n, 10);\n",
  "src/app.ts":
    'import { reserve } from "./pool.ts";\nexport const run = () => reserve(3);\n',
  "test/pool.test.ts": 'it("caps every reservation", () => undefined);\n',
};
const MANIFEST: C.SeamManifest = {
  schemaVersion: C.SEAM_MANIFEST_RATCHET_SCHEMA_VERSION,
  seams: [
    {
      id: "pool",
      guarantees: [{ kind: "invariant", name: "Solvent" }],
      entrypoints: [
        {
          file: "src/pool.ts",
          symbol: "reserve",
          exercisedBy: ["src/app.ts"],
        },
      ],
      controls: [
        {
          _tag: "mutation",
          id: "uncapped",
          targetFile: "src/pool.ts",
          find: "Math.min(n, 10)",
          replace: "n",
          testFile: "test/pool.test.ts",
          expectedFailure: "caps every reservation",
        },
      ],
      parity: [],
      openObligations: [],
    },
  ],
};
const REQUEST: C.SeamRatchetRequest = {
  schemaVersion: C.SEAM_MANIFEST_RATCHET_SCHEMA_VERSION,
  manifest: MANIFEST,
  anchor: { _tag: "baseManifest", manifest: MANIFEST },
  evidence: {
    manifestDigest: C.computeSeamManifestDigest(MANIFEST),
    sourcesDigest: C.computeSeamSourcesDigest(
      Arr.map(Rec.toEntries(FILES), ([file, content]) => ({
        path: file,
        content,
      }))
    ),
    guarantees: [
      { seam: "pool", kind: "invariant", name: "Solvent", outcome: "proved" },
    ],
    mutations: [{ seam: "pool", id: "uncapped", outcome: "killed" }],
    runs: [],
    paired: [],
  },
};
const onOff = [false, true] as const;
const FAULTS = [
  "none",
  "edited",
  "missing",
  "symlink",
  "duplicateKey",
  "suppliedSources",
  "unreadable",
] as const;
const EXPECTED: Readonly<
  Record<
    (typeof FAULTS)[number],
    readonly [number, ReadonlyArray<C.SeamRatchetViolationCode>]
  >
> = {
  none: [0, []],
  edited: [2, ["stale-evidence", "unwired-entrypoint"]],
  missing: [2, ["stale-evidence", "unresolved-source"]],
  symlink: [2, ["stale-evidence", "unresolved-source"]],
  duplicateKey: [2, ["invalid-input"]],
  suppliedSources: [2, ["invalid-input"]],
  unreadable: [1, []],
};

it.effect(
  "gates a seam manifest against the sources on disk and never against supplied text",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const app = path.join(dir, "src/app.ts");
        const envelope = path.join(dir, "seams.json");
        const json = JSON.stringify(REQUEST);
        const verdict = yield* exhaustive({
          axes: { fault: FAULTS, positional: onOff },
          prop: ({ fault, positional }) =>
            Effect.gen(function* () {
              fs.rmSync(app, { force: true });
              for (const [file, text] of Rec.toEntries(FILES))
                putFile(dir)(file, text);
              let raw = json;
              if (fault === "duplicateKey")
                raw = `{"anchor":null,${Str.slice(1)(json)}`;
              if (fault === "suppliedSources")
                raw = `{"sources":[],${Str.slice(1)(json)}`;
              putFile(dir)("seams.json", raw);
              if (fault === "edited")
                putFile(dir)("src/app.ts", "export const run = () => 3;\n");
              if (fault === "missing" || fault === "symlink") fs.rmSync(app);
              if (fault === "symlink") {
                putFile(dir)("other.ts", FILES["src/app.ts"]);
                fs.symlinkSync(path.join(dir, "other.ts"), app);
              }
              const input =
                fault === "unreadable"
                  ? path.join(dir, "absent.json")
                  : envelope;
              const result = yield* runCli([
                "gate",
                "seam-manifest",
                ...(positional ? [input] : ["--input", input]),
                "--cwd",
                dir,
                "--json",
              ]);
              const [exitCode, codes] = EXPECTED[fault];
              assert.strictEqual(result.exitCode, exitCode, result.output);
              assert.strictEqual(result.gate?.gate, "seam-manifest");
              assert.strictEqual(result.gate?.ok, exitCode === 0);
              if (fault === "unreadable") {
                assert.strictEqual(result.gate?.error?.code, "io");
                return;
              }
              const judged = yield* S.decodeUnknownEffect(C.SeamRatchetVerdict)(
                result.gate?.verdict
              );
              assert.sameMembers(
                Arr.dedupe(Arr.map(judged.violations, (v) => v.code)),
                [...codes],
                fault
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        putFile(dir)("seams.json", json);
        const elsewhere = yield* runCli([
          "gate",
          "seam-manifest",
          envelope,
          "--cwd",
          path.join(dir, "src"),
        ]);
        assert.strictEqual(elsewhere.exitCode, 2);
        for (const extra of [
          ["--input", envelope],
          ["--manifest", envelope],
          ["--known-violations", envelope],
        ]) {
          const result = yield* Effect.result(
            runCli(["gate", "seam-manifest", envelope, ...extra])
          );
          assert.isTrue(Result.isFailure(result), extra[0]);
          if (Result.isFailure(result))
            assert.strictEqual(result.failure.code, "usage");
        }
        const [seam] = MANIFEST.seams;
        const other: C.SeamManifest = {
          ...MANIFEST,
          seams: [{ ...seam, openObligations: [{ id: "o", reason: "r" }] }],
        };
        const bootstrap = { _tag: "bootstrap", reason: "first" };
        putFile(dir)("folder/same.json", JSON.stringify(MANIFEST));
        putFile(dir)("same.json", JSON.stringify(MANIFEST));
        fs.symlinkSync(
          path.join(dir, "same.json"),
          path.join(dir, "linked.json")
        );
        fs.symlinkSync(
          path.join(dir, "folder"),
          path.join(dir, "linkedFolder")
        );
        const anchored = yield* exhaustive({
          axes: {
            anchor: ["same", "bootstrap", "other"],
            base: [
              "none",
              "same",
              "absent",
              "broken",
              "linked",
              "folder/same",
              "linkedFolder/same",
            ],
          } as const,
          prop: ({ anchor, base }) =>
            Effect.gen(function* () {
              const chosen = {
                same: REQUEST.anchor,
                bootstrap,
                other: { _tag: "baseManifest", manifest: other },
              }[anchor];
              putFile(dir)(
                "seams.json",
                JSON.stringify({ ...REQUEST, anchor: chosen })
              );
              putFile(dir)(
                "broken.json",
                `{"seams":[],${Str.slice(1)(JSON.stringify(MANIFEST))}`
              );
              const result = yield* runCli([
                "gate",
                "seam-manifest",
                envelope,
                "--cwd",
                dir,
                ...(base === "none"
                  ? []
                  : ["--base-manifest", path.join(dir, `${base}.json`)]),
              ]);
              const holds =
                base === "none" ||
                (/^(?:folder\/)?same$/u.test(base) && anchor === "same");
              assert.strictEqual(
                result.exitCode,
                holds ? 0 : 2,
                `${anchor} ${base} ${result.output}`
              );
            }),
        });
        assert.strictEqual(anchored._tag, "Passed", JSON.stringify(anchored));
        putFile(dir)("seams.json", json);
        yield* withConsumer((outside) =>
          Effect.gen(function* () {
            putFile(outside)("base.json", JSON.stringify(MANIFEST));
            const result = yield* runCli([
              "gate",
              "seam-manifest",
              envelope,
              "--cwd",
              dir,
              "--base-manifest",
              path.join(outside, "base.json"),
            ]);
            assert.strictEqual(result.exitCode, 0, result.output);
          })
        );
        const help = yield* runCli(["gate", "--help"]);
        assert.include(help.output, "proofseam gate seam-manifest [INPUT]");
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
