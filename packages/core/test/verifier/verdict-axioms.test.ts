import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as VA from "@proofseam/core/verifier/verdict-axioms";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const ROOT = fileURLToPath(new URL("../../../../", import.meta.url));
const DW = process.platform === "darwin";
const LIN = process.platform === "linux";
const REQ_SB =
  DW ||
  (LIN &&
    (process.env.CI === "true" ||
      process.env.PROOFSEAM_REQUIRE_SANDBOX === "1"));
const LIVE_MODE: V.SandboxMode = REQ_SB ? "strict" : "auto";

const okResult = <A, E>(r: Result.Result<A, E>): A =>
  Result.isSuccess(r) ? r.success : assert.fail(String(r.failure));

const failCode = <A>(
  r: Result.Result<A, VA.VerdictAxiomsError>,
  code: VA.VerdictAxiomsErrorCode
) => {
  if (Result.isSuccess(r)) assert.fail(`expected failure ${code}`);
  assert.strictEqual(r.failure.code, code, r.failure.message);
};

const okExit = <A>(e: Exit.Exit<A, unknown>): A =>
  Exit.isSuccess(e) ? e.value : assert.fail(String(Cause.squash(e.cause)));

const build = (
  targets: ReadonlyArray<string>,
  entries: ReadonlyArray<VA.VerdictAxiomEntry>
) => okResult(VA.buildVerdictAxiomsLedger({ targets, entries }));

const auditLive = (
  projectDir: string,
  workspaceDir: string,
  moduleName: string,
  sourcePath: string,
  ov: Partial<V.Lean4VerifierConfig> = {}
) => {
  const layer = V.makeLean4VerifierLayer({
    projectDir,
    workspaceDir,
    sandboxMode: LIVE_MODE,
    ...ov,
  }).pipe(Layer.provide(NodeServices.layer));
  const eff = Effect.flatMap(V.VerifierBackend, (backend) =>
    backend.auditModule({ moduleName, specHash: "unpinned", sourcePath })
  );
  return Effect.exit(eff.pipe(Effect.provide(layer)));
};

describe("verdict-axioms canonical ledger", () => {
  it("serializes identically across reordered and duplicated inputs", () => {
    const e1: VA.VerdictAxiomEntry = {
      target: "proofseam.b",
      kind: "trust-boundary",
      name: "sandbox:none",
    };
    const e2: VA.VerdictAxiomEntry = {
      target: "proofseam.a",
      kind: "axiom",
      name: "propext",
    };
    const e3: VA.VerdictAxiomEntry = {
      target: "proofseam.a",
      kind: "axiom",
      name: "Classical.choice",
    };
    const e4: VA.VerdictAxiomEntry = {
      target: "proofseam.a",
      kind: "extern",
      name: "c_hash",
    };
    const e5: VA.VerdictAxiomEntry = {
      target: "proofseam.a",
      kind: "ffi",
      name: "libcrypto:sha256",
    };
    const e6: VA.VerdictAxiomEntry = {
      target: "proofseam.a",
      kind: "opaque",
      name: "hiddenImpl",
    };

    const first = build(
      ["proofseam.z", "proofseam.a", "proofseam.b"],
      [e1, e2, e3, e4, e5, e6]
    );
    const reordered = build(
      ["proofseam.b", "proofseam.z", "proofseam.a", "proofseam.b"],
      [e6, e2, e5, e1, e3, e2, e4, e6]
    );
    const implicitTargets = build(["proofseam.z"], [e3, e6, e4, e1, e5, e2]);

    assert.deepStrictEqual(reordered, first);
    assert.deepStrictEqual(implicitTargets, first);
    assert.strictEqual(
      VA.formatVerdictAxioms(reordered),
      VA.formatVerdictAxioms(first)
    );
    assert.strictEqual(
      VA.formatVerdictAxiomsJson(reordered),
      VA.formatVerdictAxiomsJson(first)
    );

    const text = VA.formatVerdictAxioms(first);
    const json = VA.formatVerdictAxiomsJson(first);
    assert.deepStrictEqual(okResult(VA.parseVerdictAxioms(text)), first);
    assert.deepStrictEqual(okResult(VA.parseVerdictAxiomsJson(json)), first);
    assert.strictEqual(
      text,
      `${Arr.join(
        [
          "verdict-axioms/1",
          "target\tproofseam.a",
          "target\tproofseam.b",
          "target\tproofseam.z",
          "entry\tproofseam.a\taxiom\tClassical.choice",
          "entry\tproofseam.a\taxiom\tpropext",
          "entry\tproofseam.a\textern\tc_hash",
          "entry\tproofseam.a\tffi\tlibcrypto:sha256",
          "entry\tproofseam.a\topaque\thiddenImpl",
          "entry\tproofseam.b\ttrust-boundary\tsandbox:none",
          `digest\t${first.ledgerDigest}`,
        ],
        "\n"
      )}\n`
    );
  });

  it("supports an axiom-free ledger with declared checked targets", () => {
    const ledger = build(["proofseam.clean"], []);
    const text = VA.formatVerdictAxioms(ledger);
    const json = VA.formatVerdictAxiomsJson(ledger);
    assert.deepStrictEqual(okResult(VA.parseVerdictAxioms(text)), ledger);
    assert.deepStrictEqual(okResult(VA.parseVerdictAxiomsJson(json)), ledger);
  });

  it("passes identical and strictly shrinking ledgers", () => {
    const base = build(
      ["ps.a", "ps.b"],
      [
        { target: "ps.a", kind: "axiom", name: "Classical.choice" },
        { target: "ps.a", kind: "axiom", name: "propext" },
        { target: "ps.a", kind: "extern", name: "c_fast" },
        { target: "ps.b", kind: "axiom", name: "Quot.sound" },
      ]
    );
    const sameDiff = VA.diffVerdictAxioms({
      base: VA.formatVerdictAxioms(base),
      head: VA.formatVerdictAxiomsJson(base),
    });
    assert.isTrue(sameDiff.ok);
    assert.deepStrictEqual(sameDiff.added, []);
    assert.deepStrictEqual(sameDiff.removed, []);
    assert.match(VA.formatVerdictAxiomsDiff(sameDiff), /^PASS verdict-axioms/u);

    const shrunk = build(
      ["ps.a", "ps.c"],
      [{ target: "ps.a", kind: "axiom", name: "propext" }]
    );
    const shrunkDiff = VA.diffVerdictAxioms({ base, head: shrunk });
    assert.isTrue(shrunkDiff.ok);
    assert.strictEqual(shrunkDiff.removed.length, 3);
    assert.deepStrictEqual(shrunkDiff.addedTargets, ["ps.c"]);
    assert.deepStrictEqual(shrunkDiff.removedTargets, ["ps.b"]);
    assert.match(VA.formatVerdictAxiomsDiff(shrunkDiff), /removed:/u);
  });

  it("fails closed on newly introduced axioms, extern, ffi, opaque, and trust-boundary entries", () => {
    const base = build(
      ["ps.a"],
      [{ target: "ps.a", kind: "axiom", name: "propext" }]
    );
    const additions: ReadonlyArray<VA.VerdictAxiomEntry> = [
      { target: "ps.a", kind: "axiom", name: "Classical.choice" },
      { target: "ps.a", kind: "axiom", name: "CustomAx" },
      { target: "ps.b", kind: "axiom", name: "propext" },
      { target: "ps.a", kind: "extern", name: "c_mul" },
      { target: "ps.a", kind: "ffi", name: "libfoo:bar" },
      { target: "ps.a", kind: "opaque", name: "secret_fn" },
      { target: "ps.a", kind: "trust-boundary", name: "sandbox:none" },
    ];
    for (const added of additions) {
      const head = build(["ps.a"], [...base.entries, added]);
      const diff = VA.diffVerdictAxioms({
        base: VA.formatVerdictAxioms(base),
        head: VA.formatVerdictAxioms(head),
      });
      assert.isFalse(diff.ok, `${added.target}:${added.kind}:${added.name}`);
      assert.deepStrictEqual(diff.unapproved, [added]);
      assert.strictEqual(diff.findings[0]?.code, "new-assumption");
      assert.match(VA.formatVerdictAxiomsDiff(diff), /^FAIL verdict-axioms/u);
    }
  });

  it("accepts only exact typed approvals and blocks wildcard, mismatched, duplicate, and forbidden approvals", () => {
    const base = build(
      ["ps.a"],
      [{ target: "ps.a", kind: "axiom", name: "propext" }]
    );
    const custom: VA.VerdictAxiomEntry = {
      target: "ps.a",
      kind: "axiom",
      name: "CustomAx",
    };
    const head = build(["ps.a"], [...base.entries, custom]);

    const approved = VA.diffVerdictAxioms({
      base,
      head,
      approvals: [
        {
          target: "ps.a",
          kind: "axiom",
          name: "CustomAx",
          approvedBy: "owner",
          reason: "tracked migration exception",
        },
      ],
    });
    assert.isTrue(approved.ok);
    assert.deepStrictEqual(approved.approved, [custom]);
    assert.deepStrictEqual(approved.unapproved, []);
    assert.match(VA.formatVerdictAxiomsDiff(approved), /approved:/u);

    const wrongKind = VA.diffVerdictAxioms({
      base,
      head,
      approvals: [
        {
          target: "ps.a",
          kind: "extern",
          name: "CustomAx",
          approvedBy: "owner",
          reason: "wrong kind",
        },
      ],
    });
    assert.isFalse(wrongKind.ok);
    assert.strictEqual(wrongKind.findings[0]?.code, "new-assumption");

    const wrongTarget = VA.diffVerdictAxioms({
      base,
      head,
      approvals: [
        {
          target: "ps.other",
          kind: "axiom",
          name: "CustomAx",
          approvedBy: "owner",
          reason: "wrong target",
        },
      ],
    });
    assert.isFalse(wrongTarget.ok);
    assert.strictEqual(wrongTarget.findings[0]?.code, "new-assumption");

    const badApprovals: ReadonlyArray<VA.VerdictAxiomApproval> = [
      {
        target: "*",
        kind: "axiom",
        name: "CustomAx",
        approvedBy: "owner",
        reason: "wildcard target",
      },
      {
        target: "ps.*",
        kind: "axiom",
        name: "CustomAx",
        approvedBy: "owner",
        reason: "glob target",
      },
      {
        target: "ps.a",
        kind: "axiom",
        name: "*",
        approvedBy: "owner",
        reason: "wildcard name",
      },
      {
        target: "ps.a",
        kind: "axiom",
        name: "CustomAx",
        approvedBy: "",
        reason: "missing approver",
      },
      {
        target: "ps.a",
        kind: "axiom",
        name: "CustomAx",
        approvedBy: "owner",
        reason: "",
      },
      {
        target: "ps.a",
        kind: "axiom",
        name: "sorryAx",
        approvedBy: "owner",
        reason: "must reject",
      },
      {
        target: "ps.a",
        kind: "axiom",
        name: "Lean.trustCompiler",
        approvedBy: "owner",
        reason: "must reject",
      },
      {
        target: "ps.a",
        kind: "axiom",
        name: "Lean.ofReduceBool",
        approvedBy: "owner",
        reason: "must reject",
      },
      {
        target: "ps.a",
        kind: "axiom",
        name: "Lean.ofReduceNat",
        approvedBy: "owner",
        reason: "must reject",
      },
      {
        target: "ps.a",
        kind: "axiom",
        name: "Foo._native.bar",
        approvedBy: "owner",
        reason: "must reject",
      },
    ];
    for (const approval of badApprovals) {
      const res = VA.diffVerdictAxioms({
        base,
        head,
        approvals: [approval],
      });
      assert.isFalse(res.ok);
      assert.strictEqual(res.findings[0]?.code, "invalid-approval");
    }

    const dupApproval = VA.diffVerdictAxioms({
      base,
      head,
      approvals: [
        {
          target: "ps.a",
          kind: "axiom",
          name: "CustomAx",
          approvedBy: "alice",
          reason: "first",
        },
        {
          target: "ps.a",
          kind: "axiom",
          name: "CustomAx",
          approvedBy: "bob",
          reason: "second",
        },
      ],
    });
    assert.isFalse(dupApproval.ok);
    assert.strictEqual(dupApproval.findings[0]?.code, "invalid-approval");

    const poisoned = build(
      ["ps.a"],
      [{ target: "ps.a", kind: "axiom", name: "sorryAx" }]
    );
    const samePoisoned = VA.diffVerdictAxioms({
      base: poisoned,
      head: poisoned,
    });
    assert.isFalse(samePoisoned.ok);
    assert.strictEqual(samePoisoned.findings[0]?.code, "forbidden-axiom");
  });

  it("rejects empty, malformed, non-canonical, undeclared, and tampered .verdict.axioms files", () => {
    const valid = build(
      ["ps.a", "ps.b"],
      [{ target: "ps.a", kind: "axiom", name: "propext" }]
    );
    const validText = VA.formatVerdictAxioms(valid);
    const emptyTargetDigest = VA.computeVerdictAxiomsDigest({
      targets: [],
      entries: [],
    });
    const unsortedTargetsDigest = VA.computeVerdictAxiomsDigest({
      targets: ["ps.b", "ps.a"],
      entries: valid.entries,
    });
    const dupTargetDigest = VA.computeVerdictAxiomsDigest({
      targets: ["ps.a", "ps.a"],
      entries: valid.entries,
    });
    const unsortedEntries: ReadonlyArray<VA.VerdictAxiomEntry> = [
      { target: "ps.a", kind: "axiom", name: "propext" },
      { target: "ps.a", kind: "axiom", name: "Classical.choice" },
    ];
    const unsortedEntriesDigest = VA.computeVerdictAxiomsDigest({
      targets: ["ps.a"],
      entries: unsortedEntries,
    });
    const dupEntries: ReadonlyArray<VA.VerdictAxiomEntry> = [
      { target: "ps.a", kind: "axiom", name: "propext" },
      { target: "ps.a", kind: "axiom", name: "propext" },
    ];
    const dupEntriesDigest = VA.computeVerdictAxiomsDigest({
      targets: ["ps.a"],
      entries: dupEntries,
    });
    const orphanEntries: ReadonlyArray<VA.VerdictAxiomEntry> = [
      { target: "ps.ghost", kind: "axiom", name: "propext" },
    ];
    const orphanDigest = VA.computeVerdictAxiomsDigest({
      targets: ["ps.a"],
      entries: orphanEntries,
    });

    const cases: ReadonlyArray<readonly [string, VA.VerdictAxiomsErrorCode]> = [
      ["", "empty-ledger"],
      ["   \n", "empty-ledger"],
      [`verdict-axioms/1\ndigest\t${emptyTargetDigest}\n`, "empty-ledger"],
      [
        Str.replace("verdict-axioms/1", "verdict-axioms/2")(validText),
        "malformed-ledger",
      ],
      [Str.slice(0, -1)(validText), "malformed-ledger"],
      [Str.replaceAll("\n", "\r\n")(validText), "malformed-ledger"],
      [`${validText}\0`, "malformed-ledger"],
      [
        `verdict-axioms/1\n# hidden\ntarget\tps.a\ndigest\t${valid.ledgerDigest}\n`,
        "malformed-ledger",
      ],
      [
        `verdict-axioms/1\ntarget\tps.a\n\ndigest\t${valid.ledgerDigest}\n`,
        "malformed-ledger",
      ],
      [`${validText}extra\n`, "malformed-ledger"],
      [
        `verdict-axioms/1\ntarget ps.a\ndigest\t${valid.ledgerDigest}\n`,
        "malformed-ledger",
      ],
      [
        `verdict-axioms/1\ntarget\tps.a\textra\ndigest\t${valid.ledgerDigest}\n`,
        "malformed-ledger",
      ],
      [
        `verdict-axioms/1\ntarget\tps.a\ndigest\tsha256:bad\n`,
        "malformed-ledger",
      ],
      [
        `verdict-axioms/1\ntarget\tps.a \ndigest\t${valid.ledgerDigest}\n`,
        "invalid-entry",
      ],
      [
        `verdict-axioms/1\ntarget\t\u202eps.a\ndigest\t${valid.ledgerDigest}\n`,
        "invalid-entry",
      ],
      [
        `verdict-axioms/1\ntarget\tps.a\nentry\tps.a\tmagic\tpropext\ndigest\t${valid.ledgerDigest}\n`,
        "invalid-entry",
      ],
      [
        `verdict-axioms/1\ntarget\tps.a\nentry\tps.a\taxiom\ta\\b\ndigest\t${valid.ledgerDigest}\n`,
        "invalid-entry",
      ],
      [
        `verdict-axioms/1\ntarget\tps.b\ntarget\tps.a\nentry\tps.a\taxiom\tpropext\ndigest\t${unsortedTargetsDigest}\n`,
        "non-canonical-ledger",
      ],
      [
        `verdict-axioms/1\ntarget\tps.a\ntarget\tps.a\nentry\tps.a\taxiom\tpropext\ndigest\t${dupTargetDigest}\n`,
        "non-canonical-ledger",
      ],
      [
        `verdict-axioms/1\ntarget\tps.a\nentry\tps.a\taxiom\tpropext\nentry\tps.a\taxiom\tClassical.choice\ndigest\t${unsortedEntriesDigest}\n`,
        "non-canonical-ledger",
      ],
      [
        `verdict-axioms/1\ntarget\tps.a\nentry\tps.a\taxiom\tpropext\nentry\tps.a\taxiom\tpropext\ndigest\t${dupEntriesDigest}\n`,
        "non-canonical-ledger",
      ],
      [
        `verdict-axioms/1\ntarget\tps.a\nentry\tps.a\taxiom\tpropext\ntarget\tps.b\ndigest\t${valid.ledgerDigest}\n`,
        "non-canonical-ledger",
      ],
      [
        `verdict-axioms/1\ntarget\tps.a\nentry\tps.ghost\taxiom\tpropext\ndigest\t${orphanDigest}\n`,
        "undeclared-target",
      ],
      [
        Str.replace("propext", "Classical.choice")(validText),
        "digest-mismatch",
      ],
    ];
    for (const [raw, code] of cases) {
      failCode(VA.parseVerdictAxioms(raw), code);
      const diff = VA.diffVerdictAxioms({ base: valid, head: raw });
      assert.isFalse(diff.ok);
      assert.strictEqual(diff.findings[0]?.code, "malformed-head");
    }

    failCode(
      VA.buildVerdictAxiomsLedger({ targets: [], entries: [] }),
      "empty-ledger"
    );
    failCode(
      VA.buildVerdictAxiomsLedger({ targets: ["bad target"], entries: [] }),
      "invalid-entry"
    );
    failCode(
      VA.buildVerdictAxiomsLedger({
        targets: ["ps.a"],
        entries: [{ target: "ps.a", kind: "axiom", name: "\ud800" }],
      }),
      "invalid-entry"
    );
  });

  it("rejects malformed, excess, duplicate-key, and non-canonical JSON ledgers and format mismatches", () => {
    const valid = build(
      ["ps.a"],
      [{ target: "ps.a", kind: "axiom", name: "propext" }]
    );
    const json = VA.formatVerdictAxiomsJson(valid);
    const badJson: ReadonlyArray<readonly [string, VA.VerdictAxiomsErrorCode]> =
      [
        ["", "empty-ledger"],
        ["{", "malformed-ledger"],
        [JSON.stringify({ ...valid, extra: true }), "malformed-ledger"],
        [
          `{"entries":${JSON.stringify(valid.entries)},"ledgerDigest":"${valid.ledgerDigest}","schemaVersion":"verdict-axioms/1","targets":["ps.a"]}`,
          "non-canonical-ledger",
        ],
        [
          Str.replace(
            '"targets":["ps.a"]',
            '"targets":["ps.a"],"targets":["ps.a"]'
          )(json),
          "non-canonical-ledger",
        ],
        [JSON.stringify(valid, null, 2), "non-canonical-ledger"],
        [
          C.canonicalJson({
            ...valid,
            targets: [],
          }),
          "empty-ledger",
        ],
        [
          C.canonicalJson({
            ...valid,
            ledgerDigest: C.sha256Digest("wrong"),
          }),
          "digest-mismatch",
        ],
      ];
    for (const [raw, code] of badJson) {
      failCode(VA.parseVerdictAxiomsJson(raw), code);
    }

    const wrongFmtBase = VA.diffVerdictAxioms({
      base: json,
      head: json,
      format: "text",
    });
    assert.isFalse(wrongFmtBase.ok);
    assert.strictEqual(wrongFmtBase.findings[0]?.code, "malformed-base");
    assert.strictEqual(wrongFmtBase.findings[1]?.code, "malformed-head");

    const text = VA.formatVerdictAxioms(valid);
    const wrongFmtJson = VA.diffVerdictAxioms({
      base: text,
      head: text,
      format: "json",
    });
    assert.isFalse(wrongFmtJson.ok);
    assert.strictEqual(wrongFmtJson.findings[0]?.code, "malformed-base");

    assert.throws(() =>
      VA.formatVerdictAxioms({ ...valid, ledgerDigest: C.sha256Digest("bad") })
    );
    assert.throws(() =>
      VA.formatVerdictAxiomsJson({
        ...valid,
        entries: [
          { target: "ps.a", kind: "axiom", name: "propext" },
          { target: "ps.a", kind: "axiom", name: "Classical.choice" },
        ],
      })
    );
  });

  it("extracts audit evidence strictly and integrates nanoda quorum observations", () => {
    const metrics: C.AuditSurfaceMetrics = {
      customDefCount: 0,
      atomicAssumptionCount: 1,
      internalAxiomViolations: ["Core.privateLeak"],
      specAndAssumptionsLoc: 1,
      proofMachineryLoc: 1,
    };
    const report: VA.AuditReportAssumptionSource = {
      receipt: {
        moduleName: "ps.m",
        specHash: "unpinned",
        backend: "lean4",
        toolchain: V.KERNEL_PIN.toolchain,
        tcbLoc: 5,
        deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
        theoremCount: 2,
        claims: [
          { name: "ax1", status: "assumed", evidence: "expected axiom" },
          {
            name: "t1",
            status: "proven",
            evidence:
              "lean4 kernel proof; axioms: propext,Classical.choice; mem=watchdog; sandbox=none",
          },
          {
            name: "t2",
            status: "proven",
            evidence:
              "lean4 kernel: axiom-free proof; mem=systemd; sandbox=bwrap",
          },
        ],
      },
      metrics,
    };
    const modLedger = okResult(
      VA.buildVerdictAxiomsFromAuditReports({
        reports: [report],
        nanodaReports: [
          {
            target: "ps.m",
            report: {
              kernelId: "nanoda",
              verdict: "accept",
              digest: C.sha256Digest("x"),
              axioms: ["Quot.sound"],
            },
          },
        ],
      })
    );
    assert.deepStrictEqual(modLedger.entries, [
      { target: "ps.m", kind: "axiom", name: "Classical.choice" },
      { target: "ps.m", kind: "axiom", name: "Core.privateLeak" },
      { target: "ps.m", kind: "axiom", name: "Quot.sound" },
      { target: "ps.m", kind: "axiom", name: "ax1" },
      { target: "ps.m", kind: "axiom", name: "propext" },
      { target: "ps.m", kind: "trust-boundary", name: "sandbox:none" },
    ]);

    const claimLedger = okResult(
      VA.buildVerdictAxiomsFromAuditReports({
        reports: [report],
        granularity: "claim",
      })
    );
    assert.deepStrictEqual(claimLedger.targets, [
      "ps.m",
      "ps.m::ax1",
      "ps.m::t1",
      "ps.m::t2",
    ]);

    failCode(
      VA.extractAssumptionsFromAuditReport({
        report: {
          metrics,
          receipt: {
            ...report.receipt,
            claims: [
              {
                name: "t1",
                status: "unverified",
                evidence:
                  "lean4 kernel: axiom-free proof; mem=watchdog; sandbox=bwrap",
              },
            ],
            theoremCount: 1,
          },
        },
      }),
      "unverified-claim"
    );
    failCode(
      VA.extractAssumptionsFromAuditReport({
        report: {
          metrics,
          receipt: {
            ...report.receipt,
            claims: [
              {
                name: "t1",
                status: "proven",
                evidence: "unrecognized evidence",
              },
            ],
            theoremCount: 1,
          },
        },
      }),
      "malformed-evidence"
    );
    failCode(
      VA.extractAssumptionsFromAuditReport({
        report: {
          metrics,
          receipt: {
            ...report.receipt,
            claims: [
              {
                name: "t1",
                status: "proven",
                evidence:
                  "lean4 kernel proof; axioms: propext,; mem=watchdog; sandbox=bwrap",
              },
            ],
            theoremCount: 1,
          },
        },
      }),
      "malformed-evidence"
    );
    failCode(
      VA.extractAssumptionsFromAuditReport({
        report: {
          metrics,
          receipt: {
            ...report.receipt,
            backend: "independent-kernel",
          },
        },
      }),
      "malformed-evidence"
    );
    failCode(
      VA.extractAssumptionsFromAuditReport({
        report: {
          metrics,
          receipt: {
            ...report.receipt,
            claims: [],
            theoremCount: 1,
          },
        },
      }),
      "invalid-report"
    );
    failCode(
      VA.buildVerdictAxiomsFromAuditReports({
        reports: [],
        nanodaReports: [
          {
            target: "ps.m",
            report: {
              kernelId: "nanoda",
              verdict: "accept",
              digest: C.sha256Digest("x"),
              axioms: ["bad axiom"],
            },
          },
        ],
      }),
      "invalid-entry"
    );
  });
});

describe("verdict-axioms live Lean integration", () => {
  it.live("builds and round-trips canonical ledger for proofseam.arith", () =>
    Effect.gen(function* () {
      const report = okExit(
        yield* auditLive(
          join(ROOT, "lean"),
          ROOT,
          "proofseam.arith",
          "lean/proofseam/arith.lean"
        )
      );
      const ledger = okResult(
        VA.buildVerdictAxiomsFromAuditReports({ reports: [report] })
      );
      assert.deepStrictEqual(ledger.targets, ["proofseam.arith"]);
      const text = VA.formatVerdictAxioms(ledger);
      const json = VA.formatVerdictAxiomsJson(ledger);
      assert.deepStrictEqual(okResult(VA.parseVerdictAxioms(text)), ledger);
      assert.deepStrictEqual(okResult(VA.parseVerdictAxiomsJson(json)), ledger);
      assert.isTrue(VA.diffVerdictAxioms({ base: text, head: text }).ok);
    })
  );

  it.live(
    "catches newly introduced Lean axioms and accepts shrinking and approvals",
    () =>
      Effect.acquireUseRelease(
        Effect.sync(() => {
          const dir = mkdtempSync(join(tmpdir(), "ps272-"));
          const files: ReadonlyArray<readonly [string, string]> = [
            ["ps/base.lean", "theorem t : True := trivial\n"],
            [
              "ps/propext.lean",
              "theorem t (p q : Prop) (h : p ↔ q) : p = q := propext h\n",
            ],
            [
              "ps/choice.lean",
              "theorem t (p : Prop) : p ∨ ¬p := Classical.em p\n",
            ],
            ["ps/h.lean", "axiom hAx : True\ntheorem hProof : True := hAx\n"],
            ["ps/trans.lean", "import ps.h\ntheorem t : True := hProof\n"],
          ];
          for (const [rel, text] of files) {
            const dest = join(dir, rel);
            mkdirSync(dirname(dest), { recursive: true });
            writeFileSync(dest, text);
          }
          return dir;
        }),
        (dir) =>
          Effect.gen(function* () {
            const layer = V.makeLean4VerifierLayer({
              projectDir: dir,
              workspaceDir: dir,
              sandboxMode: LIVE_MODE,
              expectedAxioms: ["hAx"],
            }).pipe(Layer.provide(NodeServices.layer));
            const runMod = (mod: string) =>
              Effect.flatMap(V.VerifierBackend, (backend) =>
                backend.auditModule({
                  moduleName: `ps.${mod}`,
                  specHash: "unpinned",
                  sourcePath: `ps/${mod}.lean`,
                })
              );
            const [baseRep, propextRep, choiceRep, helperRep] =
              yield* Effect.all(
                [
                  runMod("base"),
                  runMod("propext"),
                  runMod("choice"),
                  runMod("trans"),
                ],
                { concurrency: 1 }
              ).pipe(Effect.provide(layer));

            const base = okResult(
              VA.buildVerdictAxiomsFromAuditReports({ reports: [baseRep] })
            );
            const withPropext = okResult(
              VA.buildVerdictAxiomsFromAuditReports({ reports: [propextRep] })
            );
            const withChoice = okResult(
              VA.buildVerdictAxiomsFromAuditReports({ reports: [choiceRep] })
            );
            const withTransitive = okResult(
              VA.buildVerdictAxiomsFromAuditReports({ reports: [helperRep] })
            );

            assert.deepStrictEqual(base.entries, []);
            assert.deepStrictEqual(withPropext.entries, [
              { target: "ps.propext", kind: "axiom", name: "propext" },
            ]);
            assert.deepStrictEqual(withTransitive.entries, [
              { target: "ps.trans", kind: "axiom", name: "hAx" },
            ]);

            const propextDiff = VA.diffVerdictAxioms({
              base: VA.formatVerdictAxioms(base),
              head: VA.formatVerdictAxioms(withPropext),
            });
            assert.isFalse(propextDiff.ok);
            assert.strictEqual(propextDiff.findings[0]?.code, "new-assumption");

            const choiceDiff = VA.diffVerdictAxioms({
              base,
              head: withChoice,
            });
            assert.isFalse(choiceDiff.ok);
            assert.isTrue(
              Arr.some(
                choiceDiff.unapproved,
                (e) => e.name === "Classical.choice"
              )
            );

            const shrunkDiff = VA.diffVerdictAxioms({
              head: base,
              base: withChoice,
            });
            assert.isTrue(shrunkDiff.ok);
            assert.strictEqual(
              shrunkDiff.removed.length,
              withChoice.entries.length
            );

            const approvedTransitive = VA.diffVerdictAxioms({
              base,
              head: withTransitive,
              approvals: [
                {
                  target: "ps.trans",
                  kind: "axiom",
                  name: "hAx",
                  approvedBy: "owner",
                  reason: "fixture transitive axiom approval",
                },
              ],
            });
            assert.isTrue(approvedTransitive.ok);
          }),
        (dir) =>
          Effect.sync(() => rmSync(dir, { recursive: true, force: true }))
      )
  );

  it.live("catches live sandbox downgrade to none", () =>
    Effect.acquireUseRelease(
      Effect.sync(() => {
        const dir = mkdtempSync(join(tmpdir(), "ps272-sb-"));
        mkdirSync(join(dir, "ps"), { recursive: true });
        writeFileSync(
          join(dir, "ps", "base.lean"),
          "theorem t : True := trivial\n"
        );
        return dir;
      }),
      (dir) =>
        Effect.gen(function* () {
          const unsandboxedRep = okExit(
            yield* auditLive(dir, dir, "ps.base", "ps/base.lean", {
              sandboxMode: "off",
            })
          );
          const withNoSandbox = okResult(
            VA.buildVerdictAxiomsFromAuditReports({
              reports: [unsandboxedRep],
            })
          );
          assert.deepStrictEqual(withNoSandbox.entries, [
            {
              target: "ps.base",
              kind: "trust-boundary",
              name: "sandbox:none",
            },
          ]);
          const sandboxDowngrade = VA.diffVerdictAxioms({
            base: build(["ps.base"], []),
            head: withNoSandbox,
          });
          assert.isFalse(sandboxDowngrade.ok);
          assert.deepStrictEqual(sandboxDowngrade.unapproved, [
            {
              target: "ps.base",
              kind: "trust-boundary",
              name: "sandbox:none",
            },
          ]);
        }),
      (dir) => Effect.sync(() => rmSync(dir, { recursive: true, force: true }))
    )
  );
});
