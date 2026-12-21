import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as VA from "@proofseam/core/verifier/verdict-axioms";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Str from "effect/String";

import {
  LEAN_DIR,
  LIVE_MODE,
  NS,
  okResult,
  okVal,
  ROOT,
  vh,
} from "./verifier-harness.ts";

const { strictEqual } = assert;
const eq = strictEqual;
const build = (
  targets: ReadonlyArray<string>,
  entries: ReadonlyArray<VA.VerdictAxiomEntry>
) => okResult(VA.buildVerdictAxiomsLedger({ targets, entries }));
const ent = (
  target: string,
  kind: VA.VerdictAxiomEntry["kind"],
  name: string
): VA.VerdictAxiomEntry => ({ target, kind, name });
const ax = (name: string, target = "ps.a") => ent(target, "axiom", name);
const app = (
  target: string,
  kind: VA.VerdictAxiomEntry["kind"],
  name: string,
  approvedBy = "owner",
  reason = "must reject"
): VA.VerdictAxiomApproval => ({ target, kind, name, approvedBy, reason });
const [ML, IE, NC] = [
  "malformed-ledger",
  "invalid-entry",
  "non-canonical-ledger",
] as const;

describe("verdict-axioms canonical ledger", () => {
  it("serializes identically across reordered and duplicated inputs", () => {
    const [e1, e2, e3, e4, e5, e6] = [
      ent("proofseam.b", "trust-boundary", "sandbox:none"),
      ax("propext", "proofseam.a"),
      ax("Classical.choice", "proofseam.a"),
      ent("proofseam.a", "extern", "c_hash"),
      ent("proofseam.a", "ffi", "libcrypto:sha256"),
      ent("proofseam.a", "opaque", "hiddenImpl"),
    ];
    const first = build(
      ["proofseam.z", "proofseam.a", "proofseam.b"],
      [e1, e2, e3, e4, e5, e6]
    );
    const reordered = build(
      ["proofseam.b", "proofseam.z", "proofseam.a", "proofseam.b"],
      [e6, e2, e5, e1, e3, e2, e4, e6]
    );
    assert.deepStrictEqual(reordered, first);
    assert.deepStrictEqual(
      build(["proofseam.z"], [e3, e6, e4, e1, e5, e2]),
      first
    );
    const [text, json] = [
      VA.formatVerdictAxioms(first),
      VA.formatVerdictAxiomsJson(first),
    ];
    eq(VA.formatVerdictAxioms(reordered), text);
    eq(VA.formatVerdictAxiomsJson(reordered), json);
    assert.deepStrictEqual(okResult(VA.parseVerdictAxioms(text)), first);
    assert.deepStrictEqual(okResult(VA.parseVerdictAxiomsJson(json)), first);
    eq(
      text,
      `verdict-axioms/1\ntarget\tproofseam.a\ntarget\tproofseam.b\ntarget\tproofseam.z\nentry\tproofseam.a\taxiom\tClassical.choice\nentry\tproofseam.a\taxiom\tpropext\nentry\tproofseam.a\textern\tc_hash\nentry\tproofseam.a\tffi\tlibcrypto:sha256\nentry\tproofseam.a\topaque\thiddenImpl\nentry\tproofseam.b\ttrust-boundary\tsandbox:none\ndigest\t${first.ledgerDigest}\n`
    );
  });

  it("supports an axiom-free ledger with declared checked targets", () => {
    const ledger = build(["proofseam.clean"], []);
    assert.deepStrictEqual(
      okResult(VA.parseVerdictAxioms(VA.formatVerdictAxioms(ledger))),
      ledger
    );
    assert.deepStrictEqual(
      okResult(VA.parseVerdictAxiomsJson(VA.formatVerdictAxiomsJson(ledger))),
      ledger
    );
  });

  it("passes identical and strictly shrinking ledgers", () => {
    const base = build(
      ["ps.a", "ps.b"],
      [
        ax("Classical.choice"),
        ax("propext"),
        ent("ps.a", "extern", "c_fast"),
        ax("Quot.sound", "ps.b"),
      ]
    );
    const same = VA.diffVerdictAxioms({
      base: VA.formatVerdictAxioms(base),
      head: VA.formatVerdictAxiomsJson(base),
    });
    assert.isTrue(same.ok);
    assert.deepStrictEqual(same.added, []);
    assert.deepStrictEqual(same.removed, []);
    assert.match(VA.formatVerdictAxiomsDiff(same), /^PASS verdict-axioms/u);
    const shrunk = VA.diffVerdictAxioms({
      base,
      head: build(["ps.a", "ps.c"], [ax("propext")]),
    });
    assert.isTrue(shrunk.ok);
    eq(shrunk.removed.length, 3);
    assert.deepStrictEqual(shrunk.addedTargets, ["ps.c"]);
    assert.deepStrictEqual(shrunk.removedTargets, ["ps.b"]);
    assert.match(VA.formatVerdictAxiomsDiff(shrunk), /removed:/u);
  });

  it("fails closed on newly introduced assumptions", () => {
    const base = build(["ps.a"], [ax("propext")]);
    for (const added of [
      ax("Classical.choice"),
      ax("CustomAx"),
      ax("propext", "ps.b"),
      ent("ps.a", "extern", "c_mul"),
      ent("ps.a", "ffi", "libfoo:bar"),
      ent("ps.a", "opaque", "secret_fn"),
      ent("ps.a", "trust-boundary", "sandbox:none"),
    ]) {
      const diff = VA.diffVerdictAxioms({
        base: VA.formatVerdictAxioms(base),
        head: VA.formatVerdictAxioms(build(["ps.a"], [...base.entries, added])),
      });
      assert.isFalse(diff.ok, `${added.target}:${added.kind}:${added.name}`);
      assert.deepStrictEqual(diff.unapproved, [added]);
      eq(diff.findings[0]?.code, "new-assumption");
      assert.match(VA.formatVerdictAxiomsDiff(diff), /^FAIL verdict-axioms/u);
    }
  });

  it("enforces exact typed approvals and blocks bad or duplicate approvals", () => {
    const base = build(["ps.a"], [ax("propext")]);
    const custom = ax("CustomAx");
    const head = build(["ps.a"], [...base.entries, custom]);
    const ok = VA.diffVerdictAxioms({
      base,
      head,
      approvals: [
        app(
          "ps.a",
          "axiom",
          "CustomAx",
          "owner",
          "tracked migration exception"
        ),
      ],
    });
    assert.isTrue(ok.ok);
    assert.deepStrictEqual(ok.approved, [custom]);
    assert.deepStrictEqual(ok.unapproved, []);
    assert.match(VA.formatVerdictAxiomsDiff(ok), /approved:/u);
    for (const [m, code] of [
      [
        app("ps.a", "extern", "CustomAx", "owner", "wrong kind"),
        "new-assumption",
      ],
      [
        app("ps.other", "axiom", "CustomAx", "owner", "wrong target"),
        "new-assumption",
      ],
      [app("*", "axiom", "CustomAx"), "invalid-approval"],
      [app("ps.*", "axiom", "CustomAx"), "invalid-approval"],
      [app("ps.a", "axiom", "*"), "invalid-approval"],
      [
        app("ps.a", "axiom", "CustomAx", "", "missing approver"),
        "invalid-approval",
      ],
      [app("ps.a", "axiom", "CustomAx", "owner", ""), "invalid-approval"],
      [app("ps.a", "axiom", "sorryAx"), "invalid-approval"],
      [app("ps.a", "axiom", "Lean.trustCompiler"), "invalid-approval"],
      [app("ps.a", "axiom", "Lean.ofReduceBool"), "invalid-approval"],
      [app("ps.a", "axiom", "Lean.ofReduceNat"), "invalid-approval"],
      [app("ps.a", "axiom", "Foo._native.bar"), "invalid-approval"],
    ] as const) {
      const res = VA.diffVerdictAxioms({ base, head, approvals: [m] });
      assert.isFalse(res.ok);
      eq(res.findings[0]?.code, code);
    }
    const dup = VA.diffVerdictAxioms({
      base,
      head,
      approvals: [
        app("ps.a", "axiom", "CustomAx", "alice", "first"),
        app("ps.a", "axiom", "CustomAx", "bob", "second"),
      ],
    });
    assert.isFalse(dup.ok);
    eq(dup.findings[0]?.code, "invalid-approval");
    const poisoned = build(["ps.a"], [ax("sorryAx")]);
    const samePoisoned = VA.diffVerdictAxioms({
      base: poisoned,
      head: poisoned,
    });
    assert.isFalse(samePoisoned.ok);
    eq(samePoisoned.findings[0]?.code, "forbidden-axiom");
  });

  it("rejects empty, malformed, non-canonical, undeclared, and tampered ledgers", () => {
    const valid = build(["ps.a", "ps.b"], [ax("propext")]);
    const [vt, d] = [VA.formatVerdictAxioms(valid), valid.ledgerDigest];
    const h = (
      t: ReadonlyArray<string>,
      e: ReadonlyArray<VA.VerdictAxiomEntry>
    ) => VA.computeVerdictAxiomsDigest({ targets: t, entries: e });
    const L = (body: string, dig = d) =>
      `verdict-axioms/1\n${body}digest\t${dig}\n`;
    const cases: ReadonlyArray<readonly [string, string]> = [
      ["", "empty-ledger"],
      ["   \n", "empty-ledger"],
      [L("", h([], [])), "empty-ledger"],
      [Str.replace("verdict-axioms/1", "verdict-axioms/2")(vt), ML],
      [Str.slice(0, -1)(vt), ML],
      [Str.replaceAll("\n", "\r\n")(vt), ML],
      [`${vt}\0`, ML],
      [L("# hidden\ntarget\tps.a\n"), ML],
      [L("target\tps.a\n\n"), ML],
      [`${vt}extra\n`, ML],
      [L("target ps.a\n"), ML],
      [L("target\tps.a\textra\n"), ML],
      [L("target\tps.a\n", "sha256:bad"), ML],
      [L("target\tps.a \n"), IE],
      [L("target\t\u202eps.a\n"), IE],
      [L("target\tps.a\nentry\tps.a\tmagic\tpropext\n"), IE],
      [L("target\tps.a\nentry\tps.a\taxiom\ta\\b\n"), IE],
      [
        L(
          "target\tps.b\ntarget\tps.a\nentry\tps.a\taxiom\tpropext\n",
          h(["ps.b", "ps.a"], valid.entries)
        ),
        NC,
      ],
      [
        L(
          "target\tps.a\ntarget\tps.a\nentry\tps.a\taxiom\tpropext\n",
          h(["ps.a", "ps.a"], valid.entries)
        ),
        NC,
      ],
      [
        L(
          "target\tps.a\nentry\tps.a\taxiom\tpropext\nentry\tps.a\taxiom\tClassical.choice\n",
          h(["ps.a"], [ax("propext"), ax("Classical.choice")])
        ),
        NC,
      ],
      [
        L(
          "target\tps.a\nentry\tps.a\taxiom\tpropext\nentry\tps.a\taxiom\tpropext\n",
          h(["ps.a"], [ax("propext"), ax("propext")])
        ),
        NC,
      ],
      [L("target\tps.a\nentry\tps.a\taxiom\tpropext\ntarget\tps.b\n"), NC],
      [
        L(
          "target\tps.a\nentry\tps.ghost\taxiom\tpropext\n",
          h(["ps.a"], [ax("propext", "ps.ghost")])
        ),
        "undeclared-target",
      ],
      [Str.replace("propext", "Classical.choice")(vt), "digest-mismatch"],
    ];
    for (const [raw, code] of cases) {
      vh.failRes(VA.parseVerdictAxioms(raw), code);
      const diff = VA.diffVerdictAxioms({ base: valid, head: raw });
      assert.isFalse(diff.ok);
      eq(diff.findings[0]?.code, "malformed-head");
    }
    vh.failRes(
      VA.buildVerdictAxiomsLedger({ targets: [], entries: [] }),
      "empty-ledger"
    );
    vh.failRes(
      VA.buildVerdictAxiomsLedger({ targets: ["bad target"], entries: [] }),
      IE
    );
    vh.failRes(
      VA.buildVerdictAxiomsLedger({
        targets: ["ps.a"],
        entries: [ax("\ud800")],
      }),
      IE
    );
  });

  it("rejects malformed and non-canonical JSON ledgers and format mismatches", () => {
    const valid = build(["ps.a"], [ax("propext")]);
    const json = VA.formatVerdictAxiomsJson(valid);
    for (const [raw, code] of [
      ["", "empty-ledger"],
      ["{", ML],
      [JSON.stringify({ ...valid, extra: true }), ML],
      [
        `{"entries":${JSON.stringify(valid.entries)},"ledgerDigest":"${valid.ledgerDigest}","schemaVersion":"verdict-axioms/1","targets":["ps.a"]}`,
        NC,
      ],
      [
        Str.replace(
          '"targets":["ps.a"]',
          '"targets":["ps.a"],"targets":["ps.a"]'
        )(json),
        NC,
      ],
      [JSON.stringify(valid, null, 2), NC],
      [C.canonicalJson({ ...valid, targets: [] }), "empty-ledger"],
      [
        C.canonicalJson({ ...valid, ledgerDigest: C.sha256Digest("wrong") }),
        "digest-mismatch",
      ],
    ] as const)
      vh.failRes(VA.parseVerdictAxiomsJson(raw), code);
    const wt = VA.diffVerdictAxioms({ base: json, head: json, format: "text" });
    assert.isFalse(wt.ok);
    eq(wt.findings[0]?.code, "malformed-base");
    eq(wt.findings[1]?.code, "malformed-head");
    const wj = VA.diffVerdictAxioms({
      base: VA.formatVerdictAxioms(valid),
      head: VA.formatVerdictAxioms(valid),
      format: "json",
    });
    assert.isFalse(wj.ok);
    eq(wj.findings[0]?.code, "malformed-base");
    assert.throws(() =>
      VA.formatVerdictAxioms({ ...valid, ledgerDigest: C.sha256Digest("bad") })
    );
    assert.throws(() =>
      VA.formatVerdictAxiomsJson({
        ...valid,
        entries: [ax("propext"), ax("Classical.choice")],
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
      ax("Classical.choice", "ps.m"),
      ax("Core.privateLeak", "ps.m"),
      ax("Quot.sound", "ps.m"),
      ax("ax1", "ps.m"),
      ax("propext", "ps.m"),
      ent("ps.m", "trust-boundary", "sandbox:none"),
    ]);
    assert.deepStrictEqual(
      okResult(
        VA.buildVerdictAxiomsFromAuditReports({
          reports: [report],
          granularity: "claim",
        })
      ).targets,
      ["ps.m", "ps.m::ax1", "ps.m::t1", "ps.m::t2"]
    );
    const axFree =
      "lean4 kernel: axiom-free proof; mem=watchdog; sandbox=bwrap";
    for (const [patch, code] of [
      [
        {
          claims: [{ name: "t1", status: "unverified", evidence: axFree }],
          theoremCount: 1,
        },
        "unverified-claim",
      ],
      [
        {
          claims: [
            { name: "t1", status: "proven", evidence: "unrecognized evidence" },
          ],
          theoremCount: 1,
        },
        "malformed-evidence",
      ],
      [
        {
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
        "malformed-evidence",
      ],
      [{ backend: "independent-kernel" }, "malformed-evidence"],
      [{ claims: [], theoremCount: 1 }, "invalid-report"],
    ] as const)
      vh.failRes(
        VA.extractAssumptionsFromAuditReport({
          report: { metrics, receipt: { ...report.receipt, ...patch } },
        }),
        code
      );
    vh.failRes(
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
      IE
    );
  });
});

describe("verdict-axioms live Lean integration", () => {
  it.live("builds and round-trips canonical ledger for proofseam.arith", () =>
    Effect.gen(function* () {
      const ledger = okResult(
        VA.buildVerdictAxiomsFromAuditReports({
          reports: [
            okVal(
              yield* vh.auditIn(
                LEAN_DIR,
                ROOT,
                "proofseam.arith",
                "lean/proofseam/arith.lean"
              )
            ),
          ],
        })
      );
      assert.deepStrictEqual(ledger.targets, ["proofseam.arith"]);
      const [text, json] = [
        VA.formatVerdictAxioms(ledger),
        VA.formatVerdictAxiomsJson(ledger),
      ];
      assert.deepStrictEqual(okResult(VA.parseVerdictAxioms(text)), ledger);
      assert.deepStrictEqual(okResult(VA.parseVerdictAxiomsJson(json)), ledger);
      assert.isTrue(VA.diffVerdictAxioms({ base: text, head: text }).ok);
    })
  );

  it.live(
    "catches newly introduced Lean axioms and accepts shrinking and approvals",
    () =>
      vh.withTempDir("ps272-", (dir) =>
        Effect.gen(function* () {
          vh.writeFiles(dir, [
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
          ]);
          const layer = V.makeLean4VerifierLayer({
            projectDir: dir,
            workspaceDir: dir,
            sandboxMode: LIVE_MODE,
            expectedAxioms: ["hAx"],
          }).pipe(Layer.provide(NS));
          const runMod = (m: string) =>
            Effect.flatMap(V.VerifierBackend, (b) =>
              b.auditModule({
                moduleName: `ps.${m}`,
                specHash: "unpinned",
                sourcePath: `ps/${m}.lean`,
              })
            );
          const [bR, pR, cR, hR] = yield* Effect.all(
            [
              runMod("base"),
              runMod("propext"),
              runMod("choice"),
              runMod("trans"),
            ],
            { concurrency: 1 }
          ).pipe(Effect.provide(layer));
          const of = (r: VA.AuditReportAssumptionSource) =>
            okResult(VA.buildVerdictAxiomsFromAuditReports({ reports: [r] }));
          const [base, withPropext, withChoice, withTrans] = [
            of(bR),
            of(pR),
            of(cR),
            of(hR),
          ];
          assert.deepStrictEqual(base.entries, []);
          assert.deepStrictEqual(withPropext.entries, [
            ax("propext", "ps.propext"),
          ]);
          assert.deepStrictEqual(withTrans.entries, [ax("hAx", "ps.trans")]);
          const pd = VA.diffVerdictAxioms({
            base: VA.formatVerdictAxioms(base),
            head: VA.formatVerdictAxioms(withPropext),
          });
          assert.isFalse(pd.ok);
          eq(pd.findings[0]?.code, "new-assumption");
          const cd = VA.diffVerdictAxioms({ base, head: withChoice });
          assert.isFalse(cd.ok);
          assert.isTrue(
            Arr.some(cd.unapproved, (e) => e.name === "Classical.choice")
          );
          const shrunk = VA.diffVerdictAxioms({ head: base, base: withChoice });
          assert.isTrue(shrunk.ok);
          eq(shrunk.removed.length, withChoice.entries.length);
          assert.isTrue(
            VA.diffVerdictAxioms({
              base,
              head: withTrans,
              approvals: [
                app(
                  "ps.trans",
                  "axiom",
                  "hAx",
                  "owner",
                  "fixture transitive axiom approval"
                ),
              ],
            }).ok
          );
        })
      )
  );

  it.live("catches live sandbox downgrade to none", () =>
    vh.withTempDir("ps272-sb-", (dir) =>
      Effect.gen(function* () {
        vh.writeFiles(dir, [["ps/base.lean", "theorem t : True := trivial\n"]]);
        const head = okResult(
          VA.buildVerdictAxiomsFromAuditReports({
            reports: [
              okVal(
                yield* vh.auditIn(dir, dir, "ps.base", "ps/base.lean", {
                  sandboxMode: "off",
                })
              ),
            ],
          })
        );
        const want = [ent("ps.base", "trust-boundary", "sandbox:none")];
        assert.deepStrictEqual(head.entries, want);
        const dg = VA.diffVerdictAxioms({ base: build(["ps.base"], []), head });
        assert.isFalse(dg.ok);
        assert.deepStrictEqual(dg.unapproved, want);
      })
    )
  );
});
