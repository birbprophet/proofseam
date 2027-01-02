import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { checkTapeRuns } from "../tape-replay.fake.ts";
import { checkForbiddenDecls } from "./forbidden-decls.ts";
import { auditReceipt, scanClosure } from "./lean-audit.ts";
import { resolveDepPolicy } from "./olean-deps.ts";

const TIMEOUT = 30_000;
const attempt = <A>(f: () => A) => Result.try({ try: f, catch: (e) => e });
const codeOf = <A>(result: Result.Result<A, unknown>) => {
  if (Result.isSuccess(result)) return "accepted";
  assert.isTrue(
    Schema.is(V.VerifierError)(result.failure),
    String(result.failure)
  );
  return Schema.is(V.VerifierError)(result.failure)
    ? result.failure.code
    : "untyped";
};
const text = (lines: ReadonlyArray<string>) => `${Arr.join(lines, "\n")}\n`;
const START = `n:START:${V.KERNEL_VERSION}`;

const SEAMS = ["Seam.a", "Seam.b", "Seam.c"] as const;
const THEOREMS = ["T.one", "T.two", "T.three"] as const;
const FORBID_FAULTS = [
  "none",
  "nonce",
  "version",
  "end",
  "noFinalNewline",
  "seamMissing",
  "seamRenamed",
  "theoremMissing",
  "theoremRenamed",
  "theoremTwice",
  "foreignHit",
  "swappedKinds",
  "retagged",
  "extra",
] as const;

it.effect(
  "trusts a forbidden-declaration check only when it covers every name and theorem, then refuses unknown names and hits",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      let expectedAccepted = 0;
      let expectedRefused = 0;
      let completedAccepted = 0;
      let completedRefused = 0;
      const verdict = yield* checkTape({
        seed: 0x243_005,
        runs: 3_000,
        gen: (t) => ({
          fault: t.int(0, 1) === 0 ? "none" : (t.pick(FORBID_FAULTS) ?? "none"),
          names: t.int(1, SEAMS.length),
          theorems: t.int(1, THEOREMS.length),
          unknown: t.int(0, 5),
          hits: Arr.makeBy(9, () => t.int(0, 5) === 0),
        }),
        prop: ({ fault, names, theorems, unknown, hits }) =>
          Effect.sync(() => {
            const asked = Arr.take(SEAMS, names);
            const audited = Arr.take(THEOREMS, theorems);
            const forbid = Arr.map(
              asked,
              (s, i) =>
                `n:FORBID:${s}:${i === unknown ? "" : `${s},_private.M.0.${s}`}`
            );
            const found = Arr.map(audited, (_, i) =>
              Arr.filter(asked, (_s, j) => hits[i * 3 + j] === true)
            );
            const seam = Arr.map(
              audited,
              (name, i) => `n:SEAM:${name}:${Arr.join(found[i] ?? [], ",")}`
            );
            const rename = (rows: ReadonlyArray<string>) => [
              ...Arr.drop(rows, 1),
              Str.replace(/:(?:Seam|T)\./u, ":Other.")(rows[0] ?? ""),
            ];
            const lines = {
              none: [START, ...forbid, ...seam, "n:END"],
              nonce: ["m:START:0", ...forbid, ...seam, "n:END"],
              version: ["n:START:4.0.0", ...forbid, ...seam, "n:END"],
              end: [START, ...forbid, ...seam, "n:STOP"],
              noFinalNewline: [START, ...forbid, ...seam, "n:END"],
              seamMissing: [START, ...Arr.drop(forbid, 1), ...seam, "n:END"],
              seamRenamed: [START, ...rename(forbid), ...seam, "n:END"],
              theoremMissing: [START, ...forbid, ...Arr.drop(seam, 1), "n:END"],
              theoremRenamed: [START, ...forbid, ...rename(seam), "n:END"],
              theoremTwice: [
                START,
                ...forbid,
                ...Arr.map(seam, () => seam[0] ?? ""),
                "n:END",
              ],
              foreignHit: [
                START,
                ...forbid,
                ...Arr.drop(seam, 1),
                `n:SEAM:${audited[0]}:Seam.z`,
                "n:END",
              ],
              swappedKinds: [START, ...seam, ...forbid, "n:END"],
              retagged: [
                START,
                ...Arr.map(forbid, (row) => Str.replace("FORBID", "SEAM")(row)),
                ...Arr.map(seam, (row) => Str.replace("SEAM", "FORBID")(row)),
                "n:END",
              ],
              extra: [START, ...forbid, ...seam, "n:SEAM:T.four:", "n:END"],
            }[fault];
            const out =
              fault === "noFinalNewline" ? Arr.join(lines, "\n") : text(lines);
            const honest =
              fault === "none" || (fault === "theoremTwice" && theorems === 1);
            const [expected = "accepted"] = [
              ...(honest ? [] : ["spoofing"]),
              ...(unknown < names ? ["unresolved-dependency"] : []),
              ...(Arr.some(found, (f) => f.length > 0)
                ? ["forbidden-dependency"]
                : []),
            ];
            if (expected === "accepted") expectedAccepted += 1;
            else expectedRefused += 1;
            const label = JSON.stringify({ fault, names, theorems, unknown });
            assert.strictEqual(
              codeOf(
                attempt(() =>
                  checkForbiddenDecls({
                    out,
                    nonce: "n",
                    names: asked,
                    theorems: audited,
                  })
                )
              ),
              expected,
              label
            );
            if (expected === "accepted") completedAccepted += 1;
            else completedRefused += 1;
            seen.add(honest ? expected : fault);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(expectedAccepted, 1);
      assert.isAtLeast(expectedRefused, 1);
      assert.strictEqual(completedAccepted, expectedAccepted);
      assert.strictEqual(completedRefused, expectedRefused);
      assert.strictEqual(completedAccepted + completedRefused, 3_000);
      for (const kind of [
        ...Arr.drop(FORBID_FAULTS, 1),
        "accepted",
        "unresolved-dependency",
        "forbidden-dependency",
      ])
        assert.isTrue(seen.has(kind), kind);
    }),
  TIMEOUT
);

const withModule = <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
  Effect.scoped(
    Effect.flatMap(
      Effect.acquireRelease(
        Effect.sync(() => {
          const dir = fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "audit-rows-"))
          );
          fs.writeFileSync(
            path.join(dir, "Main.lean"),
            "theorem Main.ok (h : 0 < 1) : 0 < 1 := h\n"
          );
          return dir;
        }),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      ),
      use
    )
  );
const REQUEST = {
  moduleName: "Main",
  specHash: "unpinned",
  sourcePath: "Main.lean",
} as const;

const PREM = "n:PREM:Main.ok:";
const PREMISE_ROWS = {
  listed: [`${PREM}[["h","0 < 1","RAW"]]`],
  empty: [`${PREM}[]`],
  missing: [],
  renamed: ['n:PREM:Main.other:[["h","0 < 1","RAW"]]'],
  foreignNonce: ['m:PREM:Main.ok:[["h","0 < 1","RAW"]]'],
  truncated: [`${PREM}[["h","0 < 1","RAW"]`],
  untyped: [`${PREM}[["h","0 < 1",7]]`],
  short: [`${PREM}[["h","0 < 1"]]`],
  long: [`${PREM}[["h","0 < 1","RAW","more"]]`],
  object: [`${PREM}{}`],
  twice: [`${PREM}[]`, `${PREM}[]`],
} as const;
const PREMISE_KEYS = [
  "listed",
  "empty",
  "missing",
  "renamed",
  "foreignNonce",
  "truncated",
  "untyped",
  "short",
  "long",
  "object",
  "twice",
] as const satisfies ReadonlyArray<keyof typeof PREMISE_ROWS>;

it.effect(
  "records the checked names on every receipt and exactly the driver's premises in the claim, and refuses any other row",
  () =>
    withModule((dir) =>
      Effect.gen(function* () {
        const cfg = { workspaceDir: dir, projectDir: dir };
        const rows = [...PREMISE_KEYS, "blank"] as const;
        const outcomes = [
          "1:unwitnessed",
          "0:unconditioned",
          "1:unconditioned",
          "0:unwitnessed",
        ] as const;
        const sizes = [0, 1, 2] as const;
        const completedSpoofing = new Set<string>();
        const completedBlank = new Set<string>();
        const completedClaim = new Set<string>();
        const verdict = yield* exhaustive({
          axes: {
            row: rows,
            outcome: outcomes,
            size: sizes,
          },
          prop: ({ row, size, outcome }) =>
            Effect.gen(function* () {
              const key = `${row}:${outcome}:${String(size)}`;
              const forbidden = Arr.take(SEAMS, size);
              const vacuity = row === "listed" ? outcome : "1:unwitnessed";
              const report = attempt(() =>
                auditReceipt({
                  req: REQUEST,
                  sc: scanClosure({ c: cfg, dir, req: REQUEST }),
                  build: { tcbLoc: 1, meta: new Map(), auxSet: new Set() },
                  cfg,
                  strictInternal: true,
                  tags: [
                    text([
                      START,
                      "n:MOD:Main",
                      ...(row === "blank"
                        ? []
                        : [
                            "n:ROW:Main:theorem:1:0:'Main.ok':'Main.ok'::::",
                            ...PREMISE_ROWS[row],
                            `n:VAC:Main.ok:${vacuity}::groundRfl:0:0`,
                          ]),
                      "n:END",
                    ]),
                    "n",
                    "bwrap",
                    "systemd",
                  ],
                  budgetLoc: 9,
                  oleans: [],
                  forbidden,
                })
              );
              if (
                vacuity !== "1:unwitnessed" ||
                (row !== "listed" && row !== "empty" && row !== "blank")
              ) {
                assert.strictEqual(codeOf(report), "spoofing", row);
                completedSpoofing.add(key);
                return;
              }
              const audited = yield* Effect.fromResult(report);
              const premises =
                row === "empty"
                  ? []
                  : [
                      {
                        binder: "h",
                        statement: "0 < 1",
                        digest: C.sha256Digest("RAW"),
                      },
                    ];
              assert.deepStrictEqual(
                audited.receipt.forbiddenDecls,
                size === 0 ? undefined : forbidden
              );
              if (row === "blank") {
                assert.deepStrictEqual(audited.receipt.claims, []);
                assert.isTrue(
                  Schema.is(C.VerificationReceipt)(audited.receipt)
                );
                completedBlank.add(key);
                return;
              }
              assert.deepStrictEqual(audited.receipt.claims, [
                {
                  name: "Main.ok",
                  status: "proven",
                  evidence: `lean4 kernel: axiom-free proof; non-vacuity=unwitnessed; ${C.premisesEvidence(premises)}; mem=systemd; sandbox=bwrap`,
                  premises,
                },
              ]);
              assert.isTrue(
                Schema.is(C.VerificationReceipt)(audited.receipt),
                row
              );
              const extracted = V.extractAssumptionsFromAuditReport({
                report: audited,
              });
              assert.isTrue(
                Result.isSuccess(extracted),
                JSON.stringify(extracted)
              );
              assert.isTrue(
                V.compareStatementImmutability({
                  baseReceipt: audited.receipt,
                  headReceipt: audited.receipt,
                }).accepted
              );
              completedClaim.add(key);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const expectedSpoofing: Array<string> = [];
        const expectedBlank: Array<string> = [];
        const expectedClaim: Array<string> = [];
        for (const row of rows) {
          for (const outcome of outcomes) {
            const vacuity = row === "listed" ? outcome : "1:unwitnessed";
            const spoofing =
              vacuity !== "1:unwitnessed" ||
              (row !== "listed" && row !== "empty" && row !== "blank");
            for (const size of sizes) {
              const key = `${row}:${outcome}:${String(size)}`;
              if (spoofing) expectedSpoofing.push(key);
              else if (row === "blank") expectedBlank.push(key);
              else expectedClaim.push(key);
            }
          }
        }
        assert.sameMembers([...completedSpoofing], expectedSpoofing);
        assert.sameMembers([...completedBlank], expectedBlank);
        assert.sameMembers([...completedClaim], expectedClaim);
      })
    ),
  TIMEOUT
);

const NAMES = [
  ["Seam.a", true],
  ["Seam.b", true],
  ["α.β'", true],
  ["_private.Main.0.helper", true],
  ["", false],
  ["Seam a", false],
  ["Seam.a,Seam.b", false],
  ["Seam;x", false],
  ["--", false],
  ["1a", false],
  ["sorryAx", false],
  ["Lean.ofReduceBool", false],
  ["Main.foo._native.bar", false],
] as const;

it.effect(
  "accepts only well-formed forbidden names and gives each name set its own spec hash",
  () =>
    withModule((dir) =>
      Effect.gen(function* () {
        const hashOf = (forbiddenDecls: ReadonlyArray<string>) =>
          attempt(
            () =>
              scanClosure({
                c: { workspaceDir: dir },
                dir,
                req: REQUEST,
                policy: resolveDepPolicy({ forbiddenDecls }),
              }).specHash
          );
        const bare = scanClosure({
          c: { workspaceDir: dir },
          dir,
          req: REQUEST,
        }).specHash;
        const seen = new Set<string>();
        let expectedValidPairs = 0;
        let completedValidPairs = 0;
        let completedSamePairs = 0;
        let completedDiffPairs = 0;
        let invalidPairs = 0;
        yield* checkTapeRuns({
          seed: 0x243_006,
          runs: 1_500,
          concurrency: 1,
          gen: (t) =>
            Arr.makeBy(2, () => ({
              size: t.int(0, 3),
              picks: Arr.makeBy(3, () =>
                t.int(0, t.int(0, 2) === 0 ? NAMES.length - 1 : 3)
              ),
            })),
          prop: (sides) =>
            Effect.sync(() => {
              const [a, b] = Arr.map(sides, ({ size, picks }) => {
                const picked = Arr.map(
                  Arr.take(picks, size),
                  (i) => NAMES[i] ?? NAMES[0]
                );
                const names = Arr.map(picked, ([name]) => name);
                const valid = Arr.every(picked, ([, ok]) => ok);
                const hash = hashOf(names);
                assert.strictEqual(
                  codeOf(hash),
                  valid ? "accepted" : "invalid-input",
                  JSON.stringify(names)
                );
                return {
                  valid,
                  hash: Result.getOrUndefined(hash),
                  key: Arr.join(Arr.dedupe(Arr.sort(names, Order.String)), " "),
                };
              });
              assert.isDefined(a);
              assert.isDefined(b);
              if (a.valid && b.valid) expectedValidPairs += 1;
              else invalidPairs += 1;
              if (a.hash === undefined || b.hash === undefined) return;
              const same = a.key === b.key;
              assert.strictEqual(a.hash === b.hash, same, `${a.key} ${b.key}`);
              assert.strictEqual(a.hash === bare, a.key === "", a.key);
              completedValidPairs += 1;
              if (same) completedSamePairs += 1;
              else completedDiffPairs += 1;
              seen.add(String(same));
            }),
        });
        assert.isAbove(expectedValidPairs, 0);
        assert.isAbove(invalidPairs, 0);
        assert.isAbove(completedSamePairs, 0);
        assert.isAbove(completedDiffPairs, 0);
        assert.strictEqual(completedValidPairs, expectedValidPairs);
        assert.strictEqual(
          completedSamePairs + completedDiffPairs,
          completedValidPairs
        );
        assert.strictEqual(completedValidPairs + invalidPairs, 1_500);
        assert.sameMembers([...seen], ["true", "false"]);
      })
    ),
  TIMEOUT
);
