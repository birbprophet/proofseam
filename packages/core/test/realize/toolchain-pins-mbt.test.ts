import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import { sha256Digest } from "@proofseam/core/contract";
import {
  matchesFullCommitPin,
  parseCharonVersion,
  runCrateRustRealization,
  ToolchainProvenance,
  verifyToolchainProvenance,
} from "@proofseam/core/realize";
import {
  CrateVerifyOutcome,
  resolveExpectedPins,
  runCli,
} from "@proofseam/core/realize/cli";
import { parseToml } from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { RUST_TOOLCHAIN_CHANNEL } from "../../src/realize/rust-guard.ts";
import type { Tape } from "../tape-replay.ts";
import { tinyWorkspace } from "./tiny-crate.ts";

const HEX = Arr.fromIterable("0123456789abcdef");
const FORGED_DIGEST = sha256Digest("forged");
const AENEAS = "nightly-2026.11.26-69280e0";

const drawSha = (t: Tape) =>
  `a${Arr.join(
    Arr.makeBy(39, () => HEX[t.int(0, 15)] ?? "0"),
    ""
  )}`;

const flipAt = (sha: string, at: number) => {
  const digit = HEX.indexOf(sha[at] ?? "0");
  return `${Str.slice(0, at)(sha)}${HEX[(digit + 1) % 16] ?? "0"}${Str.slice(at + 1)(sha)}`;
};

const PIN_KINDS = [
  "absent",
  "exact",
  "upperCase",
  "observedPrefix12",
  "prefix",
  "flippedDigit",
  "flippedTail",
  "extended",
  "empty",
  "observedShort",
  "fullPinShortObserved",
  "absentShortObserved",
  "absentUpperObserved",
  "upperPinUpperObserved",
  "aeneasExact",
  "aeneasPrefix",
  "aeneasBlank",
] as const;
type PinKind = (typeof PIN_KINDS)[number];

const ACCEPTED: ReadonlyArray<PinKind> = ["absent", "exact", "aeneasExact"];

const SHORT_OBSERVED: ReadonlyArray<PinKind> = [
  "observedShort",
  "fullPinShortObserved",
  "absentShortObserved",
];
const UPPER_OBSERVED: ReadonlyArray<PinKind> = [
  "absentUpperObserved",
  "upperPinUpperObserved",
];

const pinsOf = (kind: PinKind, sha: string, at: number) => {
  switch (kind) {
    case "absent":
    case "absentShortObserved":
    case "absentUpperObserved":
      return {};
    case "exact":
    case "fullPinShortObserved":
      return { charonCommit: sha };
    case "upperCase":
    case "upperPinUpperObserved":
      return { charonCommit: Str.toUpperCase(sha) };
    case "observedPrefix12":
    case "observedShort":
      return { charonCommit: Str.slice(0, 12)(sha) };
    case "prefix":
      return { charonCommit: Str.slice(0, 7 + (at % 33))(sha) };
    case "flippedDigit":
      return { charonCommit: flipAt(sha, at) };
    case "flippedTail":
      return { charonCommit: flipAt(sha, 12 + (at % 28)) };
    case "extended":
      return { charonCommit: `${sha}${Str.slice(0, 1)(sha)}` };
    case "empty":
      return { charonCommit: "" };
    case "aeneasExact":
      return { aeneasVersion: AENEAS };
    case "aeneasPrefix":
      return { aeneasVersion: Str.slice(0, 8 + (at % 18))(AENEAS) };
    case "aeneasBlank":
      return { aeneasVersion: " " };
  }
};

it.effect(
  "Charon and Aeneas pins accept only the exact full commit and version",
  () =>
    Effect.gen(function* () {
      const seen = new Set<PinKind>();
      const verdict = yield* checkTape({
        seed: 0xc4a2_0245,
        runs: 500,
        gen: (t) => ({
          kind: t.pick(PIN_KINDS) ?? "absent",
          sha: drawSha(t),
          at: t.int(0, 39),
        }),
        prop: ({ kind, sha, at }) =>
          Effect.sync(() => {
            seen.add(kind);
            const lower = Arr.contains(SHORT_OBSERVED, kind)
              ? Str.slice(0, 7 + (at % 33))(sha)
              : sha;
            const reported = Arr.contains(UPPER_OBSERVED, kind)
              ? Str.toUpperCase(lower)
              : lower;
            const expected = pinsOf(kind, sha, at);
            const canonical = reported === sha;
            assert.deepStrictEqual(
              parseCharonVersion(`0.1.328 (${reported})\n`),
              canonical ? { version: "0.1.328", commit: sha } : undefined
            );
            const provenance = verifyToolchainProvenance({
              leanCommit: "611c117bfaf7",
              kernelVersion: "leanchecker:test",
              cargoVersion: "1.98.0",
              charonVersion: "0.1.328",
              charonCommit: reported,
              aeneasVersion: AENEAS,
              expected,
            });
            const label = JSON.stringify({ kind, sha, at, provenance });
            const reports = (prefix: string) =>
              Arr.some(provenance.issues, Str.startsWith(prefix));
            assert.strictEqual(
              provenance.coherent,
              Arr.contains(ACCEPTED, kind),
              label
            );
            assert.strictEqual(
              "digest" in provenance,
              Arr.contains(ACCEPTED, kind),
              label
            );
            assert.isTrue(Schema.is(ToolchainProvenance)(provenance), label);
            const sealed = {
              ...provenance,
              coherent: true,
              issues: [],
              digest: FORGED_DIGEST,
            };
            assert.strictEqual(
              Schema.is(ToolchainProvenance)(sealed),
              canonical,
              label
            );
            for (const forged of [
              { ...sealed, coherent: false, issues: ["drift"] },
              { ...sealed, issues: ["drift"] },
              { ...provenance, coherent: !provenance.coherent },
            ])
              assert.isFalse(Schema.is(ToolchainProvenance)(forged), label);
            assert.strictEqual(
              reports("Invalid Charon commit pin"),
              !canonical,
              label
            );
            const pin =
              "charonCommit" in expected ? expected.charonCommit : undefined;
            if (pin !== undefined)
              assert.strictEqual(
                matchesFullCommitPin(reported, pin),
                kind === "exact",
                label
              );
            assert.strictEqual(
              reports("Charon commit drift"),
              pin !== undefined && kind !== "exact",
              label
            );
            assert.strictEqual(
              reports("Aeneas version drift"),
              kind === "aeneasPrefix" || kind === "aeneasBlank",
              label
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...PIN_KINDS]);
    }),
  30_000
);

const SOURCES = ["none", "flag", "config", "both"] as const;
const SHAPES = ["full", "short", "upper", "blankAeneas"] as const;

it.effect(
  "realize verify enforces flag and config pins and refuses disagreement",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const cwd = yield* tinyWorkspace;
        fs.writeFileSync(path.join(cwd, "request.json"), "{}");
        const seen = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0xc4a2_c11f,
          runs: 160,
          gen: (t) => ({
            source: t.pick(SOURCES) ?? "none",
            shape: t.pick(SHAPES) ?? "full",
            clash: t.int(0, 1) === 1,
            sha: drawSha(t),
            at: t.int(0, 39),
          }),
          prop: ({ source, shape, clash, sha, at }) =>
            Effect.gen(function* () {
              const pins = {
                full: { charonCommit: sha },
                short: { charonCommit: Str.slice(0, 7 + (at % 33))(sha) },
                upper: { charonCommit: Str.toUpperCase(sha) },
                blankAeneas: { aeneasVersion: "a b" },
              }[shape];
              const recased = shape === "upper" ? sha : Str.toUpperCase(sha);
              const clashing =
                "charonCommit" in pins
                  ? { charonCommit: at % 2 === 0 ? recased : flipAt(sha, at) }
                  : { aeneasVersion: "A B" };
              const agreeing = clash ? clashing : pins;
              const flags = source === "both" ? agreeing : pins;
              const useConfig = source === "config" || source === "both";
              const useFlags = source === "flag" || source === "both";
              fs.writeFileSync(
                path.join(cwd, "proofseam.json"),
                JSON.stringify({
                  version: 1,
                  mode: "gate",
                  realize: {
                    crates: [],
                    ...(useConfig ? { toolchainPins: pins } : {}),
                  },
                })
              );
              const got = yield* Effect.result(
                runCli([
                  "verify",
                  ".",
                  "--cwd",
                  cwd,
                  "--request",
                  "request.json",
                  ...(useFlags && "charonCommit" in flags
                    ? ["--expected-charon-commit", flags.charonCommit ?? ""]
                    : []),
                  ...(useFlags && "aeneasVersion" in flags
                    ? ["--expected-aeneas-version", flags.aeneasVersion ?? ""]
                    : []),
                ])
              );
              const label = JSON.stringify({ source, shape, clash, got });
              if (source === "both" && clash) {
                seen.add("clash");
                assert.isTrue(Result.isFailure(got), label);
                if (Result.isFailure(got))
                  assert.strictEqual(got.failure.code, "usage", label);
                return;
              }
              assert.isTrue(Result.isSuccess(got), label);
              if (Result.isFailure(got)) return;
              const outcome = got.success.verify?.outcome;
              assert.strictEqual(got.success.exitCode, 2, label);
              const malformed = source !== "none" && shape !== "full";
              seen.add(`${source}:${malformed ? "malformed" : "wellFormed"}`);
              assert.strictEqual(
                outcome?._tag === "Rejected" ? outcome.stage : undefined,
                malformed ? "toolchain" : "validate",
                label
              );
              const direct = yield* runCrateRustRealization({
                workspaceRoot: cwd,
                request: {},
                config: { expectedToolchainPins: malformed ? pins : undefined },
              });
              assert.strictEqual(
                direct._tag === "Rejected" ? direct.stage : undefined,
                malformed ? "toolchain" : "validate",
                label
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers(
          [...seen],
          [
            "none:wellFormed",
            "flag:wellFormed",
            "flag:malformed",
            "config:wellFormed",
            "config:malformed",
            "both:wellFormed",
            "both:malformed",
            "clash",
          ]
        );
      })
    ),
  30_000
);

it.effect(
  "resolved pins keep every pin that either the config or the flags supply",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0xc4a2_9e1d,
        runs: 300,
        gen: (t) => {
          const shas = [drawSha(t), drawSha(t)] as const;
          const side = () => ({
            charonCommit: [undefined, ...shas][t.int(0, 2)],
            aeneasVersion: [undefined, "v1", "V1"][t.int(0, 2)],
          });
          return { config: side(), flags: side() };
        },
        prop: ({ config, flags }) =>
          Effect.sync(() => {
            const got = resolveExpectedPins({ config, flags });
            const wanted = (key: "charonCommit" | "aeneasVersion") =>
              Arr.dedupe(
                Arr.filter(
                  [config[key], flags[key]],
                  (x): x is string => x !== undefined
                )
              );
            const [charon, aeneas] = [
              wanted("charonCommit"),
              wanted("aeneasVersion"),
            ];
            assert.strictEqual(
              Result.isFailure(got),
              charon.length > 1 || aeneas.length > 1
            );
            if (Result.isSuccess(got))
              assert.deepStrictEqual(got.success, {
                charonCommit: charon[0],
                aeneasVersion: aeneas[0],
              });
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

const OUTCOME_KINDS = [
  "sealed",
  "sealedWithoutVectors",
  "missingProvenance",
  "undefinedProvenance",
  "driftedProvenance",
  "incoherent",
  "issuesOnly",
  "missingDigest",
  "malformedDigest",
  "shortCommit",
  "upperCommit",
  "zeroVectors",
  "negativeVectors",
  "fractionalVectors",
  "nonFiniteVectors",
  "missingVectorsDigest",
  "noneWithCount",
  "noneWithNegative",
  "noneWithFraction",
  "noneWithDigest",
] as const;
type OutcomeKind = (typeof OUTCOME_KINDS)[number];

type Fields = Readonly<Record<string, unknown>>;

const withoutKey = (key: string) => (record: Fields) =>
  Rec.filter(record, (_, name) => name !== key);

const outcomeOf = (kind: OutcomeKind, sha: string, at: number): unknown => {
  const probe = (expected: string) =>
    verifyToolchainProvenance({
      leanCommit: "611c117bfaf7",
      kernelVersion: "leanchecker:test",
      cargoVersion: "1.98.0",
      charonVersion: "0.1.328",
      charonCommit: sha,
      aeneasVersion: AENEAS,
      expected: { charonCommit: expected },
    });
  const provenance = probe(sha);
  const digest = sha256Digest(sha);
  const verified = {
    _tag: "Verified",
    crateSourceHash: digest,
    leanBundleHash: digest,
    extractionDigest: digest,
    crateSpecHash: digest,
    verifiedFunctions: ["pick"],
    vectorsChecked: at + 1,
    vectorPolicy: at % 2 === 0 ? "required" : "kernel",
    vectorsDigest: digest,
    coverage: {
      policy: "strict",
      definedFunctions: ["pick"],
      provenFunctions: ["pick"],
      uncoveredFunctions: [],
      missingProvenFunctions: [],
    },
    wasmChecked: false,
    kernelVersion: "leanchecker:test",
    leancheckerModules: ["Spec"],
    toolchainProvenance: provenance,
  };
  const claim = (change: Fields) => ({
    ...verified,
    toolchainProvenance: { ...provenance, ...change },
  });
  const none = { ...verified, vectorPolicy: "none", vectorsChecked: 0 };
  switch (kind) {
    case "sealed":
      return verified;
    case "sealedWithoutVectors":
      return withoutKey("vectorsDigest")(none);
    case "missingProvenance":
      return withoutKey("toolchainProvenance")(verified);
    case "undefinedProvenance":
      return { ...verified, toolchainProvenance: undefined };
    case "driftedProvenance":
      return { ...verified, toolchainProvenance: probe(flipAt(sha, at)) };
    case "incoherent":
      return claim({ coherent: false });
    case "issuesOnly":
      return claim({ issues: ["drift"] });
    case "missingDigest":
      return {
        ...verified,
        toolchainProvenance: withoutKey("digest")(provenance),
      };
    case "malformedDigest":
      return claim({ digest: "" });
    case "shortCommit":
      return claim({ charonCommit: Str.slice(0, 7 + (at % 33))(sha) });
    case "upperCommit":
      return claim({ charonCommit: Str.toUpperCase(sha) });
    case "zeroVectors":
      return { ...verified, vectorsChecked: 0 };
    case "negativeVectors":
      return { ...verified, vectorsChecked: -1 - at };
    case "fractionalVectors":
      return { ...verified, vectorsChecked: at + 0.5 };
    case "nonFiniteVectors":
      return { ...verified, vectorsChecked: Infinity };
    case "missingVectorsDigest":
      return withoutKey("vectorsDigest")(verified);
    case "noneWithCount":
      return withoutKey("vectorsDigest")({ ...none, vectorsChecked: at + 1 });
    case "noneWithNegative":
      return withoutKey("vectorsDigest")({ ...none, vectorsChecked: -1 - at });
    case "noneWithFraction":
      return withoutKey("vectorsDigest")({
        ...none,
        vectorsChecked: -0.5 - at,
      });
    case "noneWithDigest":
      return none;
  }
};

it.effect(
  "a Verified outcome decodes only with coherent provenance and matching vector evidence",
  () =>
    Effect.gen(function* () {
      const seen = new Set<OutcomeKind>();
      const decode = Schema.decodeUnknownResult(CrateVerifyOutcome);
      const verdict = yield* checkTape({
        seed: 0xc4a2_5ea1,
        runs: 500,
        gen: (t) => ({
          kind: t.pick(OUTCOME_KINDS) ?? "sealed",
          sha: drawSha(t),
          at: t.int(0, 39),
        }),
        prop: ({ kind, sha, at }) =>
          Effect.sync(() => {
            seen.add(kind);
            const got = decode(outcomeOf(kind, sha, at));
            assert.strictEqual(
              Result.isSuccess(got),
              kind === "sealed" || kind === "sealedWithoutVectors",
              JSON.stringify({ kind, sha, at, got })
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...OUTCOME_KINDS]);
    }),
  30_000
);

const RustToolchainFile = Schema.Struct({
  toolchain: Schema.Struct({
    channel: Schema.String,
    targets: Schema.Array(Schema.String),
  }),
});

it.effect(
  "realize runs cargo on the repository Rust channel and that channel installs the wasm32 target",
  () =>
    Effect.gen(function* () {
      const file = path.join(
        import.meta.dirname,
        "../../../../rust-toolchain.toml"
      );
      const parsed = yield* Effect.fromResult(
        parseToml(fs.readFileSync(file, "utf8"))
      );
      const { toolchain } =
        yield* Schema.decodeUnknownEffect(RustToolchainFile)(parsed);
      const verdict = yield* exhaustive({
        axes: { pin: ["channel", "target"] },
        prop: ({ pin }) =>
          Effect.sync(() =>
            pin === "channel"
              ? assert.strictEqual(RUST_TOOLCHAIN_CHANNEL, toolchain.channel)
              : assert.include(toolchain.targets, "wasm32-unknown-unknown")
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
