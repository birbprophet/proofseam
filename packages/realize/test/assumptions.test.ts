import {
  existsSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import {
  type AssumptionsAuditInput,
  auditAssumptionsLedger,
  makeArtifactProvenanceManifest,
  verifyArtifactProvenance,
  verifyArtifactProvenanceManifest,
  writeGeneratedArtifactWithProvenance,
} from "@proofseam/realize/assumptions";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

const cid = Schema.decodeSync(C.CaseId);
const h = C.sha256Digest;

const vecA: C.ConformanceVector = {
  caseId: cid("vec-a"),
  inputJson: '{"a":1,"b":2}',
  expectedJson: "3",
};
const vecB: C.ConformanceVector = {
  caseId: cid("vec-b"),
  inputJson: '{"a":10,"b":0}',
  expectedJson: "10",
};
const thmAdd: typeof C.AssuranceTheorem.Type = {
  name: "checked_add_equiv",
  digest: h("theorem:checked_add_equiv"),
};
const thmSub: typeof C.AssuranceTheorem.Type = {
  name: "checked_sub_equiv",
  digest: h("theorem:checked_sub_equiv"),
};

const baseInput = (): AssumptionsAuditInput => ({
  moduleName: "Proofseam.Arith",
  vectors: [vecA, vecB],
  bridgeAssumptions: [
    {
      id: "bridge-u64-json",
      scope: "Proofseam.Arith",
      statement: "JSON integer encoding matches u64 scalar range",
      vectorCaseIds: [vecA.caseId],
      loweringRuleId: "lower-u64-scalar",
    },
  ],
  loweringRules: [
    {
      ruleId: "lower-u64-scalar",
      description: "Lower Lean Nat bounded by u64 to Rust u64",
      exercisedByCaseIds: [vecA.caseId, vecB.caseId],
    },
  ],
  provenTheorems: [thmAdd, thmSub],
  exportedFunctions: [
    {
      name: "checked_add",
      moduleName: "arith_kernel",
      claimedTheoremBacked: true,
      theoremName: thmAdd.name,
      vectorCaseIds: [vecA.caseId],
    },
  ],
});

const withTmpDir = <A>(fn: (dir: string) => A): A => {
  const dir = mkdtempSync(join(tmpdir(), "proofseam-assumptions-"));
  try {
    return fn(dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};

const unwrapFailure = <A, E>(r: Result.Result<A, E>): E => {
  if (Result.isFailure(r)) return r.failure;
  throw new Error("Expected Result failure");
};

const unwrapSuccess = <A, E>(r: Result.Result<A, E>): A => {
  if (Result.isSuccess(r)) return r.success;
  throw new Error("Expected Result success");
};

const unwrapExitError = <A, E>(exit: Exit.Exit<A, E>): E => {
  if (Exit.isFailure(exit)) {
    const reason = exit.cause.reasons[0];
    if (reason?._tag === "Fail") return reason.error;
  }
  throw new Error("Expected Effect failure exit");
};

describe("audited ASSUMPTIONS ledger and uncovered-export gate", () => {
  it("accepts fully covered assumptions, live rules, and theorem-backed exports deterministically", () => {
    const clean = baseInput();
    const report = unwrapSuccess(auditAssumptionsLedger(clean));
    expect(report.accepted).toBe(true);
    expect(report.refusals).toStrictEqual([]);
    expect(report.uncoveredAssumptions).toStrictEqual([]);
    expect(report.deadLoweringRules).toStrictEqual([]);
    expect(report.exportsWithoutTheorem).toStrictEqual([]);
    expect(report.ledger.status).toBe("assumed");
    expect(report.ledger.sealed).toBe(true);
    expect(report.bridgeAssumptions[0]?.backingVectors).toStrictEqual([
      { caseId: vecA.caseId, digest: C.conformanceVectorDigest(vecA) },
    ]);

    const permuted: AssumptionsAuditInput = {
      ...clean,
      vectors: [vecB, vecA],
      provenTheorems: [thmSub, thmAdd],
      loweringRules: [
        {
          ruleId: "lower-u64-scalar",
          description: "Lower Lean Nat bounded by u64 to Rust u64",
          exercisedByCaseIds: [vecB.caseId, vecA.caseId],
        },
      ],
    };
    const report2 = unwrapSuccess(auditAssumptionsLedger(permuted));
    expect(report2).toStrictEqual(report);

    const zeroBridge = unwrapSuccess(
      auditAssumptionsLedger({
        ...clean,
        bridgeAssumptions: [],
      })
    );
    expect(zeroBridge.accepted).toBe(true);
    expect(zeroBridge.ledger.status).toBe("verified");
    expect(zeroBridge.ledger.sealed).toBe(true);
  });

  it("fails closed on empty exportedFunctions, bridgeAssumptions, and provenTheorems", () => {
    const empty = unwrapSuccess(
      auditAssumptionsLedger({
        moduleName: "Proofseam.Empty",
        vectors: [],
        bridgeAssumptions: [],
        loweringRules: [],
        provenTheorems: [],
        exportedFunctions: [],
      })
    );
    expect(empty.accepted).toBe(false);
    expect(empty.ledger.status).toBe("inconclusive");
    expect(empty.ledger.sealed).toBe(false);
    expect(empty.ledger.entries).toStrictEqual([]);
    expect(empty.refusals).toStrictEqual([
      { code: "empty-exports", subject: "Proofseam.Empty" },
    ]);
  });

  it("returns a failure Result rather than throwing on invalid ledger schema fields", () => {
    const invalid = auditAssumptionsLedger({
      ...baseInput(),
      bridgeAssumptions: [
        {
          id: "blank-scope",
          scope: "",
          statement: "Invalid empty scope must return Result failure",
          vectorCaseIds: [vecA.caseId],
        },
      ],
    });
    expect(Result.isFailure(invalid)).toBe(true);
  });

  it("fails closed on uncovered bridge assumptions and missing vector or rule references", () => {
    const uncovered = unwrapSuccess(
      auditAssumptionsLedger({
        ...baseInput(),
        bridgeAssumptions: [
          {
            id: "untested-abi",
            scope: "Proofseam.Arith",
            statement: "Unbacked runtime bridge assumption",
            vectorCaseIds: [],
          },
        ],
      })
    );
    expect(uncovered.accepted).toBe(false);
    expect(uncovered.uncoveredAssumptions).toStrictEqual(["untested-abi"]);
    expect(uncovered.ledger.status).toBe("inconclusive");
    expect(uncovered.ledger.sealed).toBe(false);
    expect(Arr.map(uncovered.refusals, (r) => r.code)).toContain(
      "uncovered-assumption"
    );

    const missingVecAndRule = unwrapSuccess(
      auditAssumptionsLedger({
        ...baseInput(),
        bridgeAssumptions: [
          {
            id: "dangling-bridge",
            scope: "Proofseam.Arith",
            statement: "References missing vector and rule",
            vectorCaseIds: [cid("vec-missing")],
            loweringRuleId: "rule-missing",
          },
        ],
      })
    );
    expect(missingVecAndRule.accepted).toBe(false);
    expect(missingVecAndRule.uncoveredAssumptions).toStrictEqual([
      "dangling-bridge",
    ]);
    const codes = Arr.map(missingVecAndRule.refusals, (r) => r.code);
    expect(codes).toContain("unknown-vector-reference");
    expect(codes).toContain("unknown-lowering-rule");
    expect(codes).toContain("uncovered-assumption");
  });

  it("detects dead lowering rules and fails closed", () => {
    const withDead = unwrapSuccess(
      auditAssumptionsLedger({
        ...baseInput(),
        loweringRules: [
          ...baseInput().loweringRules,
          {
            ruleId: "lower-unused-branch",
            description: "Dead lowering branch never hit by any vector",
            exercisedByCaseIds: [],
          },
        ],
      })
    );
    expect(withDead.accepted).toBe(false);
    expect(withDead.deadLoweringRules).toStrictEqual(["lower-unused-branch"]);
    expect(withDead.ledger.status).toBe("inconclusive");
    expect(Arr.map(withDead.refusals, (r) => r.code)).toContain(
      "dead-lowering-rule"
    );

    const withGhostVec = unwrapSuccess(
      auditAssumptionsLedger({
        ...baseInput(),
        loweringRules: [
          {
            ruleId: "lower-ghost",
            description: "References nonexistent vector only",
            exercisedByCaseIds: [cid("no-such-vec")],
          },
        ],
        bridgeAssumptions: [],
      })
    );
    expect(withGhostVec.accepted).toBe(false);
    expect(withGhostVec.deadLoweringRules).toStrictEqual(["lower-ghost"]);
    expect(Arr.map(withGhostVec.refusals, (r) => r.code)).toContain(
      "unknown-vector-reference"
    );
  });

  it("detects exported functions without backing theorems and blocks masquerading differential-only exports", () => {
    const masquerading = unwrapSuccess(
      auditAssumptionsLedger({
        ...baseInput(),
        allowDifferentialOnlyExports: true,
        exportedFunctions: [
          ...baseInput().exportedFunctions,
          {
            name: "diff_only_fn",
            moduleName: "arith_kernel",
            claimedTheoremBacked: true,
            vectorCaseIds: [vecB.caseId],
          },
        ],
      })
    );
    expect(masquerading.accepted).toBe(false);
    expect(
      Arr.map(masquerading.exportsWithoutTheorem, (f) => f.name)
    ).toStrictEqual(["diff_only_fn"]);
    expect(masquerading.exportsWithoutTheorem[0]?.backingStatus).toBe(
      "differential-only"
    );
    expect(Arr.map(masquerading.refusals, (r) => r.code)).toContain(
      "masquerading-export"
    );

    const strictNoThm = unwrapSuccess(
      auditAssumptionsLedger({
        ...baseInput(),
        exportedFunctions: [
          ...baseInput().exportedFunctions,
          {
            name: "helper_diff",
            moduleName: "arith_kernel",
            claimedTheoremBacked: false,
            vectorCaseIds: [vecB.caseId],
          },
        ],
      })
    );
    expect(strictNoThm.accepted).toBe(false);
    expect(
      Arr.map(strictNoThm.exportsWithoutTheorem, (f) => f.name)
    ).toStrictEqual(["helper_diff"]);
    expect(Arr.map(strictNoThm.refusals, (r) => r.code)).toContain(
      "export-without-theorem"
    );

    const disclosedDiff = unwrapSuccess(
      auditAssumptionsLedger({
        ...baseInput(),
        bridgeAssumptions: [],
        allowDifferentialOnlyExports: true,
        exportedFunctions: [
          ...baseInput().exportedFunctions,
          {
            name: "helper_diff",
            moduleName: "arith_kernel",
            claimedTheoremBacked: false,
            vectorCaseIds: [vecB.caseId],
          },
        ],
      })
    );
    expect(disclosedDiff.accepted).toBe(true);
    expect(
      Arr.map(disclosedDiff.exportsWithoutTheorem, (f) => f.name)
    ).toStrictEqual(["helper_diff"]);
    expect(disclosedDiff.ledger.status).toBe("assumed");
    expect(disclosedDiff.ledger.entries[0]?.trustStatus).toBe("unreviewed");

    const unverifiedThmName = unwrapSuccess(
      auditAssumptionsLedger({
        ...baseInput(),
        allowDifferentialOnlyExports: true,
        exportedFunctions: [
          {
            name: "ghost_thm_fn",
            moduleName: "arith_kernel",
            claimedTheoremBacked: true,
            theoremName: "nonexistent_theorem",
            vectorCaseIds: [vecA.caseId],
          },
        ],
      })
    );
    expect(unverifiedThmName.accepted).toBe(false);
    expect(Arr.map(unverifiedThmName.refusals, (r) => r.code)).toContain(
      "masquerading-export"
    );
  });

  it("rejects duplicate identifiers fail-closed", () => {
    const dup = unwrapSuccess(
      auditAssumptionsLedger({
        ...baseInput(),
        vectors: [vecA, vecA, vecB],
      })
    );
    expect(dup.accepted).toBe(false);
    expect(Arr.map(dup.refusals, (r) => r.code)).toContain("duplicate-id");
  });
});

describe("comment-free content-hash provenance verification", () => {
  it.effect(
    "writes comment-free artifacts, updates untouched files, and refuses hand-edited overwrites or deleted tracked files",
    () =>
      Effect.gen(function* () {
        const ws = mkdtempSync(join(tmpdir(), "proofseam-prov-"));
        try {
          const rel = "generated/arith.ts";
          const specV1 = h("spec:v1");
          const specV2 = h("spec:v2");
          const codeV1 =
            'export const endpoint = "https://example.com/spec";\nexport const add = (a: number, b: number) => a + b;\n';
          const codeV2 =
            'export const endpoint = "https://example.com/spec";\nexport const add = (a: number, b: number) => a + b + 0;\n';

          const first = yield* writeGeneratedArtifactWithProvenance({
            workspaceRoot: ws,
            relativePath: rel,
            moduleName: "Proofseam.Arith",
            specHash: specV1,
            content: codeV1,
          });
          expect(first.status).toBe("created");
          expect(readFileSync(join(ws, rel), "utf8")).toBe(codeV1);
          expect(
            Result.isSuccess(
              verifyArtifactProvenance({
                workspaceRoot: ws,
                manifest: first.manifest,
              })
            )
          ).toBe(true);

          const unchanged = yield* writeGeneratedArtifactWithProvenance({
            workspaceRoot: ws,
            relativePath: rel,
            moduleName: "Proofseam.Arith",
            specHash: specV1,
            content: codeV1,
            manifest: first.manifest,
          });
          expect(unchanged.status).toBe("unchanged");

          const updated = yield* writeGeneratedArtifactWithProvenance({
            workspaceRoot: ws,
            relativePath: rel,
            moduleName: "Proofseam.Arith",
            specHash: specV2,
            content: codeV2,
            manifest: first.manifest,
          });
          expect(updated.status).toBe("updated");
          expect(readFileSync(join(ws, rel), "utf8")).toBe(codeV2);

          const handEdited = `${codeV2}export const custom = 42;\n`;
          writeFileSync(join(ws, rel), handEdited, "utf8");

          const verifyErrs = unwrapFailure(
            verifyArtifactProvenance({
              workspaceRoot: ws,
              manifest: updated.manifest,
            })
          );
          expect(verifyErrs[0]?.code).toBe("hand-edited-file");
          expect(verifyErrs[0]?.expectedHash).toBe(h(codeV2));
          expect(verifyErrs[0]?.actualHash).toBe(h(handEdited));

          const overwriteErr = unwrapExitError(
            yield* Effect.exit(
              writeGeneratedArtifactWithProvenance({
                workspaceRoot: ws,
                relativePath: rel,
                moduleName: "Proofseam.Arith",
                specHash: specV2,
                content: codeV1,
                manifest: updated.manifest,
              })
            )
          );
          expect(overwriteErr.code).toBe("hand-edited-file");
          expect(overwriteErr.expectedHash).toBe(h(codeV2));
          expect(overwriteErr.actualHash).toBe(h(handEdited));
          expect(readFileSync(join(ws, rel), "utf8")).toBe(handEdited);

          rmSync(join(ws, rel));
          const deletedErr = unwrapExitError(
            yield* Effect.exit(
              writeGeneratedArtifactWithProvenance({
                workspaceRoot: ws,
                relativePath: rel,
                moduleName: "Proofseam.Arith",
                specHash: specV2,
                content: codeV2,
                manifest: updated.manifest,
              })
            )
          );
          expect(deletedErr.code).toBe("missing-file");
          expect(deletedErr.expectedHash).toBe(h(codeV2));
          expect(existsSync(join(ws, rel))).toBe(false);
        } finally {
          rmSync(ws, { recursive: true, force: true });
        }
      })
  );

  it.effect(
    "rejects comments per extension (TS, Lean, Rust, TOML/shell, HTML/MD) and fails closed on unknown extensions",
    () =>
      Effect.gen(function* () {
        const ws = mkdtempSync(join(tmpdir(), "proofseam-prov-ext-"));
        try {
          const specHash = h("spec");
          const write = (relativePath: string, content: string) =>
            writeGeneratedArtifactWithProvenance({
              workspaceRoot: ws,
              relativePath,
              moduleName: "Proofseam.Arith",
              specHash,
              content,
            });

          const tsErr = unwrapExitError(
            yield* Effect.exit(write("gen.ts", "export const x = 1; // bad\n"))
          );
          expect(tsErr.code).toBe("comment-forbidden");

          const leanLineErr = unwrapExitError(
            yield* Effect.exit(
              write("gen/Spec.lean", "def x' : Nat := 1 -- forbidden\n")
            )
          );
          expect(leanLineErr.code).toBe("comment-forbidden");

          const leanBlockErr = unwrapExitError(
            yield* Effect.exit(
              write("gen/Spec.lean", "/- forbidden -/\ndef x : Nat := 1\n")
            )
          );
          expect(leanBlockErr.code).toBe("comment-forbidden");

          const leanClean = yield* write(
            "gen/Spec.lean",
            'def tag : String := "-- literal"\ndef x\' : Nat := 1\n'
          );
          expect(leanClean.status).toBe("created");

          const rustLifetimeCommentErr = unwrapExitError(
            yield* Effect.exit(
              write(
                "gen/lib.rs",
                "pub fn id<'a>(x: &'a u64) -> &'a u64 { x } // bad\n"
              )
            )
          );
          expect(rustLifetimeCommentErr.code).toBe("comment-forbidden");

          const rustClean = yield* write(
            "gen/lib.rs",
            "#![no_std]\npub fn id<'a>(x: &'a u64) -> &'a u64 { x }\n"
          );
          expect(rustClean.status).toBe("created");

          const tomlErr = unwrapExitError(
            yield* Effect.exit(write("gen/config.toml", 'name = "a" # bad\n'))
          );
          expect(tomlErr.code).toBe("comment-forbidden");

          const shErr = unwrapExitError(
            yield* Effect.exit(write("gen/run.sh", "# forbidden\necho ok\n"))
          );
          expect(shErr.code).toBe("comment-forbidden");

          const mdErr = unwrapExitError(
            yield* Effect.exit(write("gen/doc.md", "# Title\n<!-- bad -->\n"))
          );
          expect(mdErr.code).toBe("comment-forbidden");

          const unknownExtErr = unwrapExitError(
            yield* Effect.exit(write("gen/notes.txt", "plain text\n"))
          );
          expect(unknownExtErr.code).toBe("unsupported-extension");
        } finally {
          rmSync(ws, { recursive: true, force: true });
        }
      })
  );

  it.effect("refuses untracked existing files and path escapes", () =>
    Effect.gen(function* () {
      const ws = mkdtempSync(join(tmpdir(), "proofseam-prov-guard-"));
      try {
        const manualPath = "manual.ts";
        const manualCode = "export const kept = 1;\n";
        writeFileSync(join(ws, manualPath), manualCode, "utf8");

        const untrackedErr = unwrapExitError(
          yield* Effect.exit(
            writeGeneratedArtifactWithProvenance({
              workspaceRoot: ws,
              relativePath: manualPath,
              moduleName: "Proofseam.Arith",
              specHash: h("spec"),
              content: "export const replaced = 2;\n",
            })
          )
        );
        expect(untrackedErr.code).toBe("untracked-existing-file");
        expect(readFileSync(join(ws, manualPath), "utf8")).toBe(manualCode);

        const escapeErr = unwrapExitError(
          yield* Effect.exit(
            writeGeneratedArtifactWithProvenance({
              workspaceRoot: ws,
              relativePath: "../escape.ts",
              moduleName: "Proofseam.Arith",
              specHash: h("spec"),
              content: "export const x = 1;\n",
            })
          )
        );
        expect(escapeErr.code).toBe("invalid-path");
      } finally {
        rmSync(ws, { recursive: true, force: true });
      }
    })
  );

  it("rejects tampered provenance manifests and missing artifacts on disk", () => {
    withTmpDir((ws) => {
      const manifest = unwrapSuccess(
        makeArtifactProvenanceManifest([
          {
            relativePath: "gen/a.ts",
            moduleName: "Proofseam.Arith",
            specHash: h("spec:a"),
            contentHash: h("export const a = 1;\n"),
          },
        ])
      );
      const missingErrs = unwrapFailure(
        verifyArtifactProvenance({ workspaceRoot: ws, manifest })
      );
      expect(missingErrs[0]?.code).toBe("missing-file");

      const tampered = { ...manifest, manifestDigest: h("forged-digest") };
      const tamperErr = unwrapFailure(
        verifyArtifactProvenanceManifest(tampered)
      );
      expect(tamperErr.code).toBe("tampered-provenance");
    });
  });
});
