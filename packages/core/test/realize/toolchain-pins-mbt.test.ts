import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import {
  parseCharonVersion,
  runCrateRustRealization,
  verifyToolchainProvenance,
} from "@proofseam/core/realize";
import { resolveExpectedPins, runCli } from "@proofseam/core/realize/cli";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import type { Tape } from "../tape-replay.ts";
import { tinyWorkspace } from "./tiny-crate.ts";

const HEX = Arr.fromIterable("0123456789abcdef");
const AENEAS = "nightly-2026.11.26-69280e0";

const drawSha = (t: Tape) =>
  Arr.join(
    Arr.makeBy(40, () => HEX[t.int(0, 15)] ?? "0"),
    ""
  );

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
  "aeneasExact",
  "aeneasPrefix",
  "aeneasBlank",
] as const;
type PinKind = (typeof PIN_KINDS)[number];

const ACCEPTED: ReadonlyArray<PinKind> = [
  "absent",
  "exact",
  "upperCase",
  "aeneasExact",
];

const SHORT_OBSERVED: ReadonlyArray<PinKind> = [
  "observedShort",
  "fullPinShortObserved",
];

const pinsOf = (kind: PinKind, sha: string, at: number) => {
  switch (kind) {
    case "absent":
      return {};
    case "exact":
    case "fullPinShortObserved":
      return { charonCommit: sha };
    case "upperCase":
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
            const reported = Arr.contains(SHORT_OBSERVED, kind)
              ? Str.slice(0, 12)(sha)
              : sha;
            const parsed = parseCharonVersion(`0.1.328 (${reported})\n`);
            assert.deepStrictEqual(parsed, {
              version: "0.1.328",
              commit: reported,
            });
            const provenance = verifyToolchainProvenance({
              leanCommit: "611c117bfaf7",
              kernelVersion: "leanchecker:test",
              cargoVersion: "1.98.0",
              charonVersion: parsed?.version ?? "",
              charonCommit: parsed?.commit ?? "",
              aeneasVersion: AENEAS,
              expected: pinsOf(kind, sha, at),
            });
            const label = JSON.stringify({ kind, sha, at, provenance });
            assert.strictEqual(provenance.charonCommit, reported, label);
            assert.strictEqual(
              provenance.coherent,
              Arr.contains(ACCEPTED, kind),
              label
            );
            assert.strictEqual(
              Arr.some(
                provenance.issues,
                Str.startsWith(
                  Str.startsWith("aeneas")(kind)
                    ? "Aeneas version drift"
                    : "Charon commit drift"
                )
              ),
              !provenance.coherent,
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
const SHAPES = ["full", "short", "blankAeneas"] as const;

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
                blankAeneas: { aeneasVersion: "a b" },
              }[shape];
              const other = clash
                ? {
                    charonCommit: flipAt(sha, at),
                    aeneasVersion: Str.toUpperCase("a b"),
                  }
                : {
                    charonCommit: Str.toUpperCase(
                      "charonCommit" in pins ? pins.charonCommit : sha
                    ),
                    aeneasVersion: "a b",
                  };
              const agreeing =
                "charonCommit" in pins
                  ? { charonCommit: other.charonCommit }
                  : { aeneasVersion: other.aeneasVersion };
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
