import { spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, encodeTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as G from "./kcheck-optimize-gate/arena.ts";
import * as B from "./kcheck-optimize-gate/boundaries.ts";
import { COUNTER } from "./kcheck-optimize-gate/counter.ts";
import * as D from "./kcheck-optimize-gate/differential.ts";

const run = (status: number | null, text = "", error?: Error): G.Run => {
  const signal = status === null ? "SIGSEGV" : null;
  const stderr = `error: line 7: ${text}`;
  return { status, signal, stdout: "", stderr, ...(error && { error }) };
};
const MISMATCH = "type mismatch: expected expr #1, got expr #2";
const SURROGATE = "missing low surrogate in JSON string";
const RUNS = [
  { run: run(0), want: "accept" },
  { run: run(1, `${MISMATCH}\n`), want: "reject" },
  { run: run(null, `${MISMATCH}\n`), want: "decline" },
  { run: run(3, `${MISMATCH}\n`), want: "decline" },
  { run: run(1, `${MISMATCH}\n`, new Error("ETIMEDOUT")), want: "decline" },
  ...Arr.map(
    [
      "type mismatch: \n",
      `${MISMATCH}\nwarning: more\n`,
      `unsupported exporter: ${MISMATCH}\n`,
      "unknown constant: Foo and more\n",
      `${SURROGATE}\n`,
      "duplicate key in JSON object\n",
      "kernel reduction step limit exceeded\n",
      "invalid inductive block: some new reason\n",
    ],
    (text) => ({ run: run(1, text), want: "decline" })
  ),
];
const PURE_OK = { ok: true, checks: [] } as const;
const GATE = "kcheck-optimize-gate";
const MANIFEST = path.join(import.meta.dirname, GATE, "manifest.json");
const decodeManifest = S.decodeUnknownSync(
  S.fromJsonString(S.Struct({ arena: G.ArenaPin }))
);
const decodeReport = S.decodeUnknownSync(
  S.fromJsonString(
    S.Struct({
      stdout: S.String,
      stderr: S.String,
      code: S.Int,
      instructions: S.NullOr(S.Finite),
    })
  )
);
const FAULTS = ["none", "missing", "symlink", "empty", "altered"] as const;

it.effect("checks the arena index after the reviewed pin", () =>
  Effect.gen(function* () {
    const { arena } = decodeManifest(fs.readFileSync(MANIFEST, "utf8"));
    const { revision } = arena;
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e05,
      runs: 20,
      gen: (t) => ({
        other: `${revision}${String(t.int(0, 999))}`,
        tests: Arr.makeBy(t.int(1, 4), (i) => ({
          name: `g/${String(i)}`,
          outcome: t.pick(["accept", "reject"]),
          sha256: String(t.int(0, 999)),
        })),
      }),
      prop: ({ other, tests }) =>
        Effect.sync(() => {
          const load = (
            git_revision: string,
            cases: ReadonlyArray<(typeof tests)[number]>
          ) =>
            G.loadCorpus({
              index: JSON.stringify({ meta: { git_revision }, tests: cases }),
              manifest: MANIFEST,
              pin: arena,
            });
          for (const cases of [[], tests])
            assert.deepStrictEqual(
              load(revision, cases),
              Result.fail("arena corpus sha256 mismatch")
            );
          assert.deepStrictEqual(
            load(other, tests),
            Result.fail(`arena revision ${other} is not pinned`)
          );
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(completed, 20);
  })
);

it.effect("binds the manifest pin to the reviewed code", () =>
  Effect.gen(function* () {
    const { arena } = decodeManifest(fs.readFileSync(MANIFEST, "utf8"));
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), "kcheck-pin-"));
    const [link, copy] = [path.join(dir, "link"), path.join(dir, "copy")];
    fs.symlinkSync(MANIFEST, link);
    fs.copyFileSync(MANIFEST, copy);
    const text = JSON.stringify({ arena });
    const scalars = /(?<=[:[,])(?:"[^"]*"|\d+)(?!:)/gu;
    const edits = Arr.flatMap(
      [...Str.matchAll(scalars)(text)],
      ({ 0: scalar, index = 0 }) => {
        const swap = Str.startsWith('"')(scalar) ? '"x"' : `1${scalar}`;
        const listed = text[index - 1] !== ":";
        const rest = Str.slice(index + scalar.length)(text);
        return Arr.map(
          [swap, ...(listed ? [`${scalar},"sorryAx"`] : [])],
          (edit) => Str.slice(0, index)(text) + edit + rest
        );
      }
    );
    const { soundness } = arena.groups;
    const original = Arr.map(
      [
        { revision: "r" },
        { corpusSha256: "0" },
        { groups: { ...arena.groups, soundness: { ...soundness, bugs: 1 } } },
        { axioms: [...arena.axioms, "sorryAx"] },
        {
          axiomExceptions: {
            sorryAx: ["init", "init-prelude", "std", "mathlib", "cslib"],
          },
        },
      ],
      (edit) => JSON.stringify({ arena: { ...arena, ...edit } })
    );
    const pending = new Set([
      { manifest: MANIFEST, pin: text, refused: false },
      { manifest: link, pin: text, refused: true },
      { manifest: copy, pin: text, refused: true },
      ...Arr.map([...original, ...edits], (pin) => ({
        manifest: MANIFEST,
        pin,
        refused: true,
      })),
    ]);
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e03,
      runs: pending.size,
      gen: (t) => t.pick([...pending]),
      prop: (drawn) =>
        Effect.sync(() => {
          assert.isDefined(drawn);
          const { manifest, pin, refused } = drawn;
          const loaded = G.loadCorpus({
            index: "{}",
            manifest,
            pin: decodeManifest(pin).arena,
          });
          assert.isTrue(Result.isFailure(loaded));
          const why = Result.isFailure(loaded) ? loaded.failure : "";
          assert.strictEqual(Str.includes("reviewed")(why), refused, pin);
          pending.delete(drawn);
          completed += 1;
        }),
    });
    fs.rmSync(dir, { recursive: true });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(pending.size, 0);
    assert.strictEqual(completed, 36);
  })
);

it.effect("credits malformed input only in its named case", () =>
  Effect.gen(function* () {
    const malformed = run(1, `${SURROGATE}\n`);
    const pending = new Set(
      Arr.cartesian(
        ["other/name-lone-surrogate", "g/0"],
        [
          malformed,
          { ...malformed, stdout: "x" },
          { ...malformed, stderr: `x${malformed.stderr}` },
          { ...malformed, stderr: `${malformed.stderr}x` },
        ]
      )
    );
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e04,
      runs: pending.size,
      gen: (t) => t.pick([...pending]),
      prop: (drawn) =>
        Effect.sync(() => {
          assert.isDefined(drawn);
          const [name, said] = drawn;
          assert.strictEqual(
            G.classify({ ...said, name }),
            said === malformed && name !== "g/0" ? "reject" : "decline"
          );
          pending.delete(drawn);
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(pending.size, 0);
    assert.strictEqual(completed, 8);
  })
);

it.effect("credits every inductive rejection the checker can give", () =>
  Effect.gen(function* () {
    const root = path.join(import.meta.dirname, "../../..");
    const file = path.join(root, "rust/proofseam-kcheck-core/src/inductive.rs");
    const given = /(?:InvalidInductive\(|,)\s*"([^"]+)",?\s*\)/gu;
    const found = Str.matchAll(given)(fs.readFileSync(file, "utf8"));
    const pending = new Set(Arr.map([...found], (m) => m[1] ?? ""));
    const total = pending.size;
    assert.isTrue(pending.has("incorrect nested impredicativity flag"));
    const uncredited = new Set<string>();
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e05,
      runs: total,
      gen: (t) => ({
        reason: t.pick([...pending]),
        line: t.int(1, 9_999_999),
        noise: t.pick(["x", " ", "\n", "0", "\nwarning: more"]),
      }),
      prop: ({ reason, line, noise }) =>
        Effect.sync(() => {
          assert.isDefined(reason);
          assert.isDefined(noise);
          const said = `error: line ${String(line)}: invalid inductive block: ${reason}`;
          const judge = (stderr: string) => G.classify({ ...run(1), stderr });
          if (judge(`${said}\n`) !== "reject") uncredited.add(reason);
          assert.strictEqual(judge(`${said}${noise}\n`), "decline");
          assert.strictEqual(judge(`${noise}${said}\n`), "decline");
          pending.delete(reason);
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(pending.size, 0);
    assert.strictEqual(completed, total);
    assert.sameMembers(
      [...uncredited],
      ["mixed inductive flag formats", "nested member flag format"]
    );
  })
);

const formatSummary = (s: D.ParsedSummary): string =>
  `ok format=${s.format} lean=${s.lean} names=${String(s.names)} levels=${String(s.levels)} exprs=${String(s.exprs)} decls=${String(s.decls)} axioms=${String(s.axioms)} defs=${String(s.defs)} thms=${String(s.thms)} opaques=${String(s.opaques)} quots=${String(s.quots)} inductives=${String(s.inductives)} ctors=${String(s.ctors)} recs=${String(s.recs)}\n`;

const baseSummary = (over?: Partial<D.ParsedSummary>): D.ParsedSummary => ({
  format: "3.2.0",
  lean: "4.36.0",
  names: 20,
  levels: 5,
  exprs: 30,
  decls: 10,
  axioms: 0,
  defs: 4,
  thms: 6,
  opaques: 0,
  quots: 0,
  inductives: 0,
  ctors: 0,
  recs: 0,
  ...over,
});

const okRun = (stdout: string): G.Run => ({
  status: 0,
  signal: null,
  stdout,
  stderr: "",
});

const policyRun = (axiom: string, line = 1): G.Run => ({
  status: 3,
  signal: null,
  stdout: "",
  stderr: `error: line ${String(line)}: disallowed axiom: ${axiom}\n`,
});

const receiptOf = (over?: Partial<C.VerificationReceipt>) => ({
  moduleName: "proofseam.kcheck.level",
  specHash: `sha256:${Str.repeat(64)("a")}`,
  backend: "lean4" as const,
  toolchain: "leanprover/lean4:v4.36.0",
  tcbLoc: 120,
  deBruijnBudgetLoc: 2200,
  theoremCount: 2,
  claims: [
    {
      name: "thm_a",
      status: "proven" as const,
      evidence: "kernel; axioms: propext, Quot.sound;",
    },
    {
      name: "thm_b",
      status: "proven" as const,
      evidence: "kernel; axioms: Classical.choice;",
    },
  ],
  ...over,
});

const SUMMARY_FIELDS = [
  "format",
  "lean",
  "names",
  "levels",
  "exprs",
  "decls",
  "axioms",
  "defs",
  "thms",
  "opaques",
  "quots",
  "inductives",
  "ctors",
  "recs",
] as const;

it.effect("enforces fail-closed dual-checker differential parity", () =>
  Effect.gen(function* () {
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e06,
      runs: 80,
      gen: (t) => ({
        scope: t.pick(["offline", "arena"] as const) ?? "offline",
        field: t.pick(SUMMARY_FIELDS) ?? "decls",
        delta: t.int(1, 5),
        lineA: t.int(1, 500),
        lineB: t.int(1, 500),
        badExit: t.pick([2, 4, -1] as const) ?? 2,
        axiomA: t.pick(["propext", "sorryAx", "forged"] as const) ?? "propext",
        axiomB: t.pick(["propext", "sorryAx", "forged"] as const) ?? "propext",
        allowPolicyExit: t.int(0, 1) === 1,
        badStdout:
          t.pick(["", "ok format=3.2.0\n", "ok garbage\n"] as const) ?? "",
      }),
      prop: ({
        scope,
        field,
        delta,
        lineA,
        lineB,
        badExit,
        axiomA,
        axiomB,
        allowPolicyExit,
        badStdout,
      }) =>
        Effect.sync(() => {
          const base = baseSummary();
          const baseOut = formatSummary(base);
          assert.deepStrictEqual(D.parseSummary(baseOut), base);
          assert.isUndefined(D.parseSummary(badStdout));
          const same = D.compareDifferential({
            id: "same",
            scope,
            candidate: okRun(baseOut),
            reference: okRun(baseOut),
          });
          assert.isTrue(same.ok);
          assert.isNull(same.reason);
          assert.deepStrictEqual(same.candidateSummary, base);
          assert.deepStrictEqual(same.referenceSummary, base);
          const changed: Partial<D.ParsedSummary> =
            field === "format" || field === "lean"
              ? { [field]: `${base[field]}.drift` }
              : { [field]: base[field] + delta };
          const drifted = D.compareDifferential({
            id: "drift",
            scope,
            candidate: okRun(formatSummary(baseSummary(changed))),
            reference: okRun(baseOut),
          });
          assert.isFalse(drifted.ok);
          assert.strictEqual(
            drifted.reason,
            field === "axioms" ? "axiom-mismatch" : "summary-mismatch"
          );
          const invalidSum = D.compareDifferential({
            id: "invalid-sum",
            scope,
            candidate: okRun(badStdout),
            reference: okRun(baseOut),
          });
          assert.isFalse(invalidSum.ok);
          assert.strictEqual(invalidSum.reason, "invalid-summary");
          const verdictDiff = D.compareDifferential({
            id: "verdict",
            scope,
            candidate: okRun(baseOut),
            reference: run(1, `${MISMATCH}\n`),
          });
          assert.isFalse(verdictDiff.ok);
          assert.strictEqual(verdictDiff.reason, "verdict-mismatch");
          const bothReject = D.compareDifferential({
            id: "reject",
            scope,
            candidate: run(1, `${MISMATCH}\n`),
            reference: run(1, `${MISMATCH}\n`),
          });
          assert.isTrue(bothReject.ok);
          const refErr = D.compareDifferential({
            id: "ref-err",
            scope,
            candidate: okRun(baseOut),
            reference: run(0, "", new Error("boom")),
          });
          assert.isFalse(refErr.ok);
          assert.strictEqual(refErr.reason, "reference-error");
          const candErr = D.compareDifferential({
            id: "cand-err",
            scope,
            candidate: run(0, "", new Error("boom")),
            reference: okRun(baseOut),
          });
          assert.isFalse(candErr.ok);
          assert.strictEqual(candErr.reason, "candidate-error");
          const refBadExit = D.compareDifferential({
            id: "ref-exit",
            scope,
            candidate: run(badExit, "io error\n"),
            reference: run(badExit, "io error\n"),
          });
          assert.isFalse(refBadExit.ok);
          assert.strictEqual(refBadExit.reason, "reference-failure");
          assert.strictEqual(
            refBadExit.detail,
            `unexpected reference exit ${String(badExit)}`
          );
          const refDecline = D.compareDifferential({
            id: "ref-decline",
            scope,
            candidate: run(1, "uncredited\n"),
            reference: run(1, "uncredited\n"),
          });
          assert.isFalse(refDecline.ok);
          assert.strictEqual(refDecline.reason, "reference-failure");
          const policyCmp = D.compareDifferential({
            id: "policy",
            scope,
            allowPolicyExit,
            candidate: policyRun(axiomA, lineA),
            reference: policyRun(axiomB, lineB),
          });
          if (!allowPolicyExit) {
            assert.isFalse(policyCmp.ok);
            assert.strictEqual(policyCmp.reason, "reference-failure");
          } else if (axiomA === axiomB) {
            assert.isTrue(policyCmp.ok);
          } else {
            assert.isFalse(policyCmp.ok);
            assert.strictEqual(policyCmp.reason, "policy-mismatch");
          }
          const emptySum = D.summarizeDifferential({
            referenceBin: "ref",
            referenceSha256: "abc",
            cases: [],
          });
          assert.isFalse(emptySum.ok);
          const errSum = D.summarizeDifferential({
            referenceBin: "ref",
            referenceSha256: null,
            cases: [same],
            error: "missing",
          });
          assert.isFalse(errSum.ok);
          const passSum = D.summarizeDifferential({
            referenceBin: "ref",
            referenceSha256: "abc",
            cases: [same, bothReject],
          });
          assert.isTrue(passSum.ok);
          assert.strictEqual(passSum.matched, 2);
          assert.strictEqual(passSum.mismatched, 0);
          const failSum = D.summarizeDifferential({
            referenceBin: "ref",
            referenceSha256: "abc",
            cases: [same, drifted],
          });
          assert.isFalse(failSum.ok);
          assert.strictEqual(failSum.matched, 1);
          assert.strictEqual(failSum.mismatched, 1);
          assert.strictEqual(failSum.mismatches.length, 1);
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(completed, 80);
  })
);

it.effect(
  "enforces fail-closed boundary receipts, coverage, scope, and realize guards",
  () =>
    Effect.gen(function* () {
      const baseClean = [
        "proofseam.kcheck.defeq",
        "proofseam.kcheck.inductive",
        "proofseam.kcheck.level",
        "proofseam.kcheck.subst",
        "proofseam.kcheck.whnf",
      ] as const;
      const gaps = [
        "proofseam.kcheck.pending",
        "proofseam.kcheck.stalled",
      ] as const;
      const allModules = [...baseClean, ...gaps];
      let completed = 0;
      const verdict = yield* checkTape({
        seed: 0x6a_7e07,
        runs: 80,
        gen: (t) => ({
          dropGap: t.pick(gaps) ?? "proofseam.kcheck.pending",
          newMod:
            t.pick([
              "proofseam.kcheck.whnfconformance",
              "proofseam.kcheck.session",
              "proofseam.kcheck.arena",
              `proofseam.kcheck.extra_${String(t.int(1, 999))}`,
            ] as const) ?? "proofseam.kcheck.whnfconformance",
          openStatus:
            t.pick(["assumed", "unverified", "inconclusive"] as const) ??
            "assumed",
          badAxiom:
            t.pick(["sorryAx", "Lean.ofReduceBool", "customAx"] as const) ??
            "sorryAx",
          unsafeToken:
            t.pick([
              "unsafe fn f() {}",
              "#[allow(unsafe_code)]",
              "#[warn(unsafe_code)]",
            ] as const) ?? "unsafe fn f() {}",
          leadingAttr:
            t.pick([
              "",
              '//! crate doc\n#![cfg_attr(feature = "x", allow(dead_code))]\n',
              '/* hdr */ #![doc = "contains ] bracket"]\n',
            ] as const) ?? "",
          sneakyLib:
            t.pick([
              "macro_rules! fake { () => { #![no_std] #![forbid(unsafe_code)] }; }\n",
              "#![no_std]\nmacro_rules! fake { () => { #![forbid(unsafe_code)] }; }\n",
              "#![forbid(unsafe_code)]\nmacro_rules! fake { () => { #![no_std] }; }\n",
              "pub mod inner { #![no_std] #![forbid(unsafe_code)] }\n",
              "extern crate alloc;\n#![no_std]\n#![forbid(unsafe_code)]\n",
              "#[cfg(false)]\n#![no_std]\n#![forbid(unsafe_code)]\n",
              "{ #![no_std] #![forbid(unsafe_code)] }\n",
              "(#![no_std] #![forbid(unsafe_code)])\n",
              "[#![no_std] #![forbid(unsafe_code)]]\n",
              "#![cfg_attr(false, no_std)]\n#![cfg_attr(false, forbid(unsafe_code))]\n",
              "#![custom(#![no_std], #![forbid(unsafe_code)])]\n",
            ] as const) ??
            "macro_rules! fake { () => { #![no_std] #![forbid(unsafe_code)] }; }\n",
          hasCharon: t.int(0, 1) === 1,
          hasAeneas: t.int(0, 1) === 1,
          hasLeanPath: t.int(0, 1) === 1,
        }),
        prop: ({
          dropGap,
          newMod,
          openStatus,
          badAxiom,
          unsafeToken,
          leadingAttr,
          sneakyLib,
          hasCharon,
          hasAeneas,
          hasLeanPath,
        }) =>
          Effect.sync(() => {
            assert.isTrue(B.ALLOWED_KERNEL_AXIOMS.has("propext"));
            assert.isFalse(B.ALLOWED_KERNEL_AXIOMS.has(badAxiom));
            assert.deepStrictEqual(
              B.axiomsOfEvidence("kernel; axioms: propext, Quot.sound;"),
              ["propext", "Quot.sound"]
            );
            assert.deepStrictEqual(B.axiomsOfEvidence("kernel only"), []);
            const covOk = B.checkKcheckModuleCoverage({
              found: allModules,
              gaps,
            });
            assert.isTrue(covOk.ok);
            assert.deepStrictEqual(covOk.clean, [...baseClean]);
            assert.deepStrictEqual(covOk.missingGaps, []);
            const covMissingGap = B.checkKcheckModuleCoverage({
              found: Arr.filter(allModules, (m) => m !== dropGap),
              gaps,
            });
            assert.isFalse(covMissingGap.ok);
            assert.deepStrictEqual(covMissingGap.missingGaps, [dropGap]);
            const covExpanded = B.checkKcheckModuleCoverage({
              found: [...allModules, newMod],
              gaps,
            });
            assert.isTrue(covExpanded.ok);
            assert.isTrue(Arr.contains(covExpanded.clean, newMod));
            assert.deepStrictEqual(covExpanded.missingGaps, []);
            const covOnlyGaps = B.checkKcheckModuleCoverage({
              found: gaps,
              gaps,
            });
            assert.deepStrictEqual(B.KCHECK_GAPS, []);
            const covDefault = B.checkKcheckModuleCoverage({
              found: allModules,
            });
            assert.isTrue(covDefault.ok);
            assert.sameMembers([...covDefault.clean], allModules);
            assert.isFalse(covOnlyGaps.ok);
            assert.deepStrictEqual(covOnlyGaps.clean, []);
            const covEmpty = B.checkKcheckModuleCoverage({ found: [] });
            assert.isFalse(covEmpty.ok);
            const modName = "proofseam.kcheck.level";
            const goodRec = receiptOf();
            const okRes = B.validateReceiptJson({
              moduleName: modName,
              rawJson: JSON.stringify([goodRec]),
            });
            assert.isTrue(okRes.ok);
            assert.isNull(okRes.reason);
            assert.isNotNull(okRes.receiptDigest);
            assert.strictEqual(okRes.theoremCount, 2);
            const badJson = B.validateReceiptJson({
              moduleName: modName,
              rawJson: "{not-json",
            });
            assert.isFalse(badJson.ok);
            assert.strictEqual(badJson.reason, "invalid-receipt");
            const emptyArr = B.validateReceiptJson({
              moduleName: modName,
              rawJson: "[]",
            });
            assert.isFalse(emptyArr.ok);
            assert.strictEqual(emptyArr.reason, "missing-receipt");
            const twoArr = B.validateReceiptJson({
              moduleName: modName,
              rawJson: JSON.stringify([goodRec, goodRec]),
            });
            assert.isFalse(twoArr.ok);
            assert.strictEqual(twoArr.reason, "missing-receipt");
            const modMismatch = B.validateReceiptJson({
              moduleName: modName,
              rawJson: JSON.stringify([
                receiptOf({ moduleName: "proofseam.kcheck.whnf" }),
              ]),
            });
            assert.isFalse(modMismatch.ok);
            assert.strictEqual(modMismatch.reason, "module-mismatch");
            const openRes = B.validateReceiptJson({
              moduleName: modName,
              rawJson: JSON.stringify([
                receiptOf({
                  claims: [
                    {
                      name: "thm_a",
                      status: openStatus,
                      evidence: "kernel;",
                    },
                    {
                      name: "thm_b",
                      status: "proven",
                      evidence: "kernel;",
                    },
                  ],
                }),
              ]),
            });
            assert.isFalse(openRes.ok);
            assert.strictEqual(openRes.reason, "unproven-claim");
            assert.deepStrictEqual(openRes.openClaims, ["thm_a"]);
            const axRes = B.validateReceiptJson({
              moduleName: modName,
              rawJson: JSON.stringify([
                receiptOf({
                  claims: [
                    {
                      name: "thm_a",
                      status: "proven",
                      evidence: `kernel; axioms: propext, ${badAxiom};`,
                    },
                    {
                      name: "thm_b",
                      status: "proven",
                      evidence: "kernel;",
                    },
                  ],
                }),
              ]),
            });
            assert.isFalse(axRes.ok);
            assert.strictEqual(axRes.reason, "prohibited-axiom");
            assert.deepStrictEqual(axRes.prohibitedAxioms, [badAxiom]);
            const diagRes = B.validateReceiptJson({
              moduleName: modName,
              rawJson: JSON.stringify([receiptOf({ mode: "diagnostic" })]),
            });
            assert.isFalse(diagRes.ok);
            assert.strictEqual(diagRes.reason, "incomplete-receipt");
            const overBudget = B.validateReceiptJson({
              moduleName: modName,
              rawJson: JSON.stringify([receiptOf({ tcbLoc: 3000 })]),
            });
            assert.isFalse(overBudget.ok);
            assert.strictEqual(overBudget.reason, "incomplete-receipt");
            const cleanLib = `${leadingAttr}#![no_std]\n#![forbid(unsafe_code)]\npub mod a;\n`;
            const cleanScope = B.checkRustScope({
              coreLibPath: "rust/proofseam-kcheck-core/src/lib.rs",
              coreLibSource: cleanLib,
              files: [
                {
                  path: "rust/proofseam-kcheck-core/src/lib.rs",
                  source: cleanLib,
                },
                {
                  path: "rust/proofseam-kcheck-core/src/a.rs",
                  source: 'pub fn ok() -> &\'static str { "unsafe" }\n',
                },
              ],
            });
            assert.isTrue(cleanScope.ok);
            const macroHidden =
              "macro_rules! unused { () => { #![no_std] #![forbid(unsafe_code)] }; }\n";
            assert.isFalse(
              B.checkRustScope({
                coreLibPath: "lib.rs",
                coreLibSource: macroHidden,
                files: [{ path: "lib.rs", source: macroHidden }],
              }).ok
            );
            assert.isFalse(
              B.checkRustScope({
                coreLibPath: "lib.rs",
                coreLibSource: sneakyLib,
                files: [{ path: "lib.rs", source: sneakyLib }],
              }).ok,
              sneakyLib
            );
            const noStdMissing = B.checkRustScope({
              coreLibPath: "lib.rs",
              coreLibSource: "#![forbid(unsafe_code)]\n",
              files: [{ path: "lib.rs", source: "#![forbid(unsafe_code)]\n" }],
            });
            assert.isFalse(noStdMissing.ok);
            const forbidMissing = B.checkRustScope({
              coreLibPath: "lib.rs",
              coreLibSource: "#![no_std]\n",
              files: [{ path: "lib.rs", source: "#![no_std]\n" }],
            });
            assert.isFalse(forbidMissing.ok);
            const unsafeScope = B.checkRustScope({
              coreLibPath: "lib.rs",
              coreLibSource: cleanLib,
              files: [
                { path: "lib.rs", source: cleanLib },
                { path: "a.rs", source: `${unsafeToken}\n` },
              ],
            });
            assert.isFalse(unsafeScope.ok);
            const realizeRes = B.evaluateRealizeStatus({
              charonPath: hasCharon ? "/opt/bin/charon" : undefined,
              aeneasPath: hasAeneas ? "/opt/bin/aeneas" : undefined,
              leanPaths: hasLeanPath ? ["/opt/lean"] : [],
            });
            assert.isFalse(realizeRes.ok);
            assert.strictEqual(
              realizeRes.status,
              hasCharon && hasAeneas && hasLeanPath
                ? "unverified"
                : "unavailable"
            );
            const expandedResults = Arr.map(covExpanded.clean, (m) =>
              B.validateReceiptJson({
                moduleName: m,
                rawJson: JSON.stringify([receiptOf({ moduleName: m })]),
              })
            );
            assert.isFalse(
              B.summarizeBoundaries({
                coverage: covExpanded,
                modules: [],
                rustScope: cleanScope,
                pureModules: PURE_OK,
              }).ok
            );
            assert.isFalse(
              B.summarizeBoundaries({
                coverage: {
                  ok: true,
                  clean: [],
                  gaps,
                  missingGaps: [],
                },
                modules: [],
                rustScope: cleanScope,
                pureModules: PURE_OK,
              }).ok
            );
            assert.isFalse(
              B.summarizeBoundaries({
                coverage: covExpanded,
                modules: expandedResults,
                rustScope: cleanScope,
                pureModules: { ok: false, checks: [] },
              }).ok
            );
            assert.isTrue(
              B.summarizeBoundaries({
                coverage: covExpanded,
                modules: expandedResults,
                rustScope: cleanScope,
                pureModules: PURE_OK,
              }).ok
            );
            assert.isFalse(
              B.summarizeBoundaries({
                coverage: covExpanded,
                modules: Arr.filter(
                  expandedResults,
                  (r) => r.moduleName !== newMod
                ),
                rustScope: cleanScope,
                pureModules: PURE_OK,
              }).ok
            );
            assert.isFalse(
              B.summarizeBoundaries({
                coverage: covExpanded,
                modules: Arr.map(expandedResults, (r) =>
                  r.moduleName === newMod
                    ? { ...openRes, moduleName: newMod }
                    : r
                ),
                rustScope: cleanScope,
                pureModules: PURE_OK,
              }).ok
            );
            completed += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(completed, 80);
    }),
  60_000
);

it.effect("resolves binary paths once without PATH shadowing", () =>
  Effect.gen(function* () {
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e08,
      runs: 20,
      gen: (t) => ({
        bareName: t.pick(["true", "false", "echo"] as const) ?? "true",
        marker: `local-bin-${String(t.int(1, 999_999))}`,
      }),
      prop: ({ bareName, marker }) =>
        Effect.sync(() => {
          const dir = fs.mkdtempSync(path.join(os.tmpdir(), "kcheck-bin-"));
          const emptyDir = path.join(dir, "empty");
          fs.mkdirSync(emptyDir);
          try {
            const localPath = path.join(dir, bareName);
            const body = `#!/bin/sh\nprintf '%s\\n' "${marker}"\n`;
            fs.writeFileSync(localPath, body, { mode: 0o755 });
            const expectedSha = createHash("sha256").update(body).digest("hex");
            const resolved = D.resolveBinary({
              rawPath: bareName,
              cwd: dir,
            });
            assert.isTrue(resolved.exists);
            assert.isTrue(path.isAbsolute(resolved.path));
            assert.strictEqual(resolved.path, localPath);
            assert.strictEqual(resolved.sha256, expectedSha);
            const out = spawnSync(resolved.path, [], { encoding: "utf8" });
            assert.isUndefined(out.error);
            assert.strictEqual(out.status, 0);
            assert.strictEqual(out.stdout, `${marker}\n`);
            const missing = D.resolveBinary({
              rawPath: bareName,
              cwd: emptyDir,
            });
            assert.isFalse(missing.exists);
            assert.isTrue(path.isAbsolute(missing.path));
            assert.strictEqual(missing.path, path.join(emptyDir, bareName));
            assert.isNull(missing.sha256);
            const emptyRaw = D.resolveBinary({ rawPath: "", cwd: dir });
            assert.isFalse(emptyRaw.exists);
            assert.isNull(emptyRaw.sha256);
          } finally {
            fs.rmSync(dir, { recursive: true, force: true });
          }
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(completed, 20);
  })
);

it.effect("scores only judged content from the pinned corpus", () =>
  Effect.gen(function* () {
    let completed = 0;
    const verdict = yield* checkTape({
      seed: 0x6a_7e01,
      runs: 80,
      gen: (t) =>
        Arr.makeBy(6, (i) => ({
          name: `g/${String(i)}`,
          side: i < 3 ? ("soundness" as const) : ("completeness" as const),
          kind: t.int(0, RUNS.length - 1),
          fault: t.int(0, 1) === 0 ? "none" : (t.pick(FAULTS) ?? "none"),
        })),
      prop: (specs) =>
        Effect.sync(() => {
          const dir = fs.mkdtempSync(path.join(os.tmpdir(), "kcheck-gate-"));
          const cases = Arr.map(specs, ({ name, side, kind, fault }) => {
            const file = path.join(dir, side, `${name}.ndjson`);
            const body = fault === "empty" ? "" : String(kind);
            const real = fault === "symlink" ? `${file}.real` : file;
            fs.mkdirSync(path.dirname(file), { recursive: true });
            if (fault !== "missing")
              fs.writeFileSync(real, fault === "altered" ? "0 " : body);
            if (fault === "symlink") fs.symlinkSync(real, file);
            const sha256 = createHash("sha256").update(body).digest("hex");
            return { name, side, sha256, outcome: G.SIDES[side] };
          });
          const pin = {
            revision: "r",
            corpusSha256: G.corpusDigest(cases),
            groups: { soundness: { g: 3 }, completeness: { g: 3 } },
            axioms: ["propext"],
            axiomExceptions: { sorryAx: ["g/3"] },
          };
          const loads = (p: Partial<G.ArenaPin>) => {
            const index = JSON.stringify({
              meta: { git_revision: "r" },
              tests: cases,
            });
            return Result.isSuccess(
              G.loadIndex({ index, pin: { ...pin, ...p } })
            );
          };
          assert.isTrue(loads({}));
          assert.isFalse(loads({ revision: "s" }));
          assert.isFalse(loads({ groups: { ...pin.groups, soundness: {} } }));
          assert.isFalse(loads({ corpusSha256: "0" }));
          const score = (scored: ReadonlyArray<G.ArenaCase>) =>
            G.scoreArena({
              dir,
              pin,
              cases: scored,
              run: (file, axioms) => {
                const exempt = path.basename(file) === "3.ndjson";
                assert.strictEqual(axioms.includes("sorryAx"), exempt);
                return (
                  RUNS[Number(fs.readFileSync(file, "utf8"))]?.run ?? run(0)
                );
              },
              summaryOk: () => true,
            });
          const report = score(cases);
          const lost = new Set(
            Arr.map([...report.failures, ...report.notRun], (f) => f.name)
          );
          for (const side of ["soundness", "completeness"]) {
            const kept = (c: G.ArenaCase) =>
              c.side === side && !lost.has(c.name);
            assert.isFalse(score(Arr.filter(cases, kept)).ok);
          }
          assert.deepStrictEqual(report.totals, {
            soundness: 3,
            completeness: 3,
          });
          assert.strictEqual(report.corpusSha256, pin.corpusSha256);
          const want = Arr.map(specs, ({ name, side, kind, fault }) => {
            const got = fault === "none" ? RUNS[kind]?.want : "notRun";
            const { error, signal, stderr } = RUNS[kind]?.run ?? run(0);
            const said = error?.message ?? signal ?? Str.trim(stderr);
            const why = fault === "none" ? said : fault;
            return got === G.SIDES[side] ? "" : `${name} ${String(got)} ${why}`;
          });
          const bad = Arr.map(
            [...report.failures, ...report.notRun],
            (b) => `${b.name} ${b.verdict} ${b.reason}`
          );
          assert.sameMembers(
            bad,
            Arr.filter(want, (w) => w !== "")
          );
          assert.strictEqual(report.ok, bad.length === 0);
          const wall = { wallMs: { samples: [1] } };
          const speed = G.speedOf({ workloads: [wall], runs: 1 });
          assert.strictEqual(speed.status, "unavailable");
          fs.rmSync(dir, { recursive: true });
          completed += 1;
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(completed, 80);
  })
);

const runPython = (args: ReadonlyArray<string>) =>
  Effect.promise(
    () =>
      new Promise<{ readonly stdout: string; readonly stderr: string }>(
        (resolve, reject) => {
          const child = spawn("python3", [...args], {
            stdio: ["ignore", "pipe", "pipe"],
          });
          let stdout = "";
          let stderr = "";
          child.stdout.setEncoding("utf8");
          child.stderr.setEncoding("utf8");
          child.stdout.on("data", (chunk: string) => {
            stdout += chunk;
          });
          child.stderr.on("data", (chunk: string) => {
            stderr += chunk;
          });
          child.on("error", reject);
          child.on("close", () => {
            resolve({ stdout, stderr });
          });
        }
      )
  );

it.live(
  "keeps checker output out of the measurement channel",
  () =>
    Effect.gen(function* () {
      const forged = '{"instructions":7}';
      const texts = [
        `${forged}\n`,
        forged,
        `${forged}\n{"stdout":"é\\"}\n`,
        "",
      ];
      const script = 'printf %s "$1"; printf %s "$2" >&2; exit "$3"';
      const args = [
        "-I",
        "-c",
        COUNTER,
        "0",
        "0",
        "/bin/sh",
        "-c",
        script,
        "sh",
      ];
      const cases = Arr.map(
        Arr.cartesian(texts, texts),
        ([out, err], code) => ({
          out,
          err,
          code,
        })
      );
      const pending = new Set(cases);
      let completed = 0;
      yield* Effect.forEach(
        cases.keys(),
        Effect.fnUntraced(function* (index) {
          const verdict = yield* checkTape({
            token: encodeTape([index]),
            gen: (t) => Arr.getUnsafe(cases, t.int(0, cases.length - 1)),
            prop: (said) =>
              Effect.map(
                runPython([...args, said.out, said.err, String(said.code)]),
                (r) => {
                  const { instructions, ...report } = decodeReport(r.stdout);
                  assert.strictEqual(r.stderr, "");
                  assert.deepStrictEqual(report, {
                    stdout: said.out,
                    stderr: said.err,
                    code: said.code,
                  });
                  assert.notStrictEqual(instructions, 7);
                  pending.delete(said);
                  completed += 1;
                }
              ),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
        { concurrency: 4, discard: true }
      );
      assert.strictEqual(pending.size, 0);
      assert.strictEqual(completed, 16);
    }),
  60_000
);
