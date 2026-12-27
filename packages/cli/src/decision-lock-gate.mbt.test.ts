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

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";

type Entry = C.DecisionLockEntry;
type Code = C.DecisionLockViolationCode;

const FILES = {
  "src/routes.ts": 'export const checkoutRoute = "/api/checkout";\n',
  "test/refund.mbt.test.ts": 'it("refunds every order", () => undefined);\n',
  "proofseam.policy.json": '{"checkout":{"enabled":true}}\n',
};
const CHECKOUT: Entry = {
  id: "checkout",
  status: "active",
  summary: "Checkout stays reachable",
  ownerApprovalRef: "birbprophet/proofseam#341",
  predicateAnchor: {
    kind: "export",
    path: "src/routes.ts",
    symbol: "checkoutRoute",
  },
  policyField: { path: "proofseam.policy.json", field: "checkout.enabled" },
};
const REFUND: Entry = {
  id: "refund",
  status: "active",
  summary: "Every order can be refunded",
  ownerApprovalRef: "#298",
  predicateAnchor: {
    kind: "test",
    path: "test/refund.mbt.test.ts",
    symbol: "refunds every order",
  },
};
const LEGACY: Entry = {
  id: "legacy-export",
  status: "retired",
  summary: "CSV export was retired",
  ownerApprovalRef: "0123456789abcdef0123456789abcdef01234567",
  predicateAnchor: { kind: "route", path: "src/gone.ts", symbol: "/csv" },
};
const ADDED: Entry = {
  id: "receipts",
  status: "active",
  summary: "Receipts route stays live",
  ownerApprovalRef: "https://github.com/birbprophet/proofseam/issues/341",
  predicateAnchor: {
    kind: "route",
    path: "src/routes.ts",
    symbol: "/api/checkout",
  },
};
const BASE = [CHECKOUT, REFUND, LEGACY] as const;
const manifestOf = (entries: ReadonlyArray<unknown>) => ({
  schemaVersion: C.DECISION_LOCK_SCHEMA_VERSION,
  entries,
});
const { policyField: _policy, ...withoutPolicy } = CHECKOUT;
const { ownerApprovalRef: _approval, ...withoutApproval } = REFUND;
const retiredRefund = (ref: string): Entry => ({
  ...REFUND,
  status: "retired",
  ownerApprovalRef: ref,
});

interface Case {
  readonly exitCode: number;
  readonly codes: ReadonlyArray<Code>;
  readonly entries?: ReadonlyArray<unknown>;
  readonly replace?: ReadonlyArray<string>;
  readonly disk?: (dir: string) => void;
  readonly raw?: string;
}
const pass = (
  entries: ReadonlyArray<unknown>,
  replace: ReadonlyArray<string> = []
): Case => ({
  exitCode: 0,
  codes: [],
  entries,
  replace,
});
const refuse = (
  codes: ReadonlyArray<Code>,
  rest: Omit<Case, "exitCode" | "codes">
): Case => ({
  exitCode: 1,
  codes,
  ...rest,
});

const UNREADABLE: Case = { exitCode: 1, codes: [] };
const CASES = {
  unchanged: pass(BASE),
  added: pass([...BASE, ADDED]),
  reordered: pass([LEGACY, REFUND, CHECKOUT]),
  retiredWithApproval: pass(
    [CHECKOUT, retiredRefund("#342"), LEGACY],
    ["refund"]
  ),
  deleted: refuse(["entry-deleted"], { entries: [CHECKOUT, LEGACY] }),
  deletedReplaced: refuse(["entry-deleted", "stale-replacement"], {
    entries: [CHECKOUT, LEGACY],
    replace: ["refund"],
  }),
  retired: refuse(["entry-retired"], {
    entries: [CHECKOUT, retiredRefund("#298"), LEGACY],
  }),
  retiredSameApproval: refuse(["approval-not-renewed"], {
    entries: [CHECKOUT, retiredRefund("#298"), LEGACY],
    replace: ["refund"],
  }),
  tampered: refuse(["entry-altered"], {
    entries: [
      { ...CHECKOUT, summary: "Checkout may be removed" },
      REFUND,
      LEGACY,
    ],
  }),
  weakened: refuse(["entry-weakened"], {
    entries: [withoutPolicy, REFUND, LEGACY],
  }),
  reanchored: refuse(["entry-altered"], {
    entries: [
      {
        ...CHECKOUT,
        predicateAnchor: {
          ...CHECKOUT.predicateAnchor,
          path: "test/refund.mbt.test.ts",
          symbol: "refunds",
        },
      },
      REFUND,
      LEGACY,
    ],
  }),
  detached: refuse(["anchor-detached"], {
    entries: BASE,
    disk: (dir) =>
      putFile(dir)("src/routes.ts", 'export const checkoutRouteV2 = "/v2";\n'),
  }),
  symlinkAnchor: refuse(["anchor-detached"], {
    entries: BASE,
    disk: (dir) => {
      putFile(dir)("elsewhere.ts", FILES["src/routes.ts"]);
      fs.rmSync(path.join(dir, "src/routes.ts"));
      fs.symlinkSync(
        path.join(dir, "elsewhere.ts"),
        path.join(dir, "src/routes.ts")
      );
    },
  }),
  unbound: refuse(["policy-field-unbound"], {
    entries: BASE,
    disk: (dir) => putFile(dir)("proofseam.policy.json", '{"checkout":{}}\n'),
  }),
  staleReplace: refuse(["stale-replacement"], {
    entries: BASE,
    replace: ["checkout"],
  }),
  duplicateId: refuse(["invalid-input"], { entries: [...BASE, REFUND] }),
  excess: refuse(["invalid-input"], {
    entries: [{ ...CHECKOUT, rule: "anything goes" }, REFUND, LEGACY],
  }),
  missingApproval: refuse(["invalid-input"], {
    entries: [withoutApproval, CHECKOUT, LEGACY],
  }),
  escapedAnchor: refuse(["invalid-input"], {
    entries: [
      {
        ...REFUND,
        predicateAnchor: { ...REFUND.predicateAnchor, path: "../refund.ts" },
      },
    ],
  }),
  duplicateKey: refuse(["invalid-input"], {
    raw: `{"entries":[],${Str.slice(1)(JSON.stringify(manifestOf(BASE)))}`,
  }),
  linkedBase: refuse(["invalid-input"], {
    entries: BASE,
    disk: (dir) => {
      fs.renameSync(
        path.join(dir, "base.json"),
        path.join(dir, "real-base.json")
      );
      fs.symlinkSync(
        path.join(dir, "real-base.json"),
        path.join(dir, "base.json")
      );
    },
  }),
  unreadable: UNREADABLE,
} satisfies Readonly<Record<string, Case>>;
const MODES = ["positional", "input", "manifest"] as const;

it.effect(
  "gates decision locks against the base manifest and the anchors on disk with exit 0 or 1",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const head = path.join(dir, "decisions.json");
        const base = path.join(dir, "base.json");
        const verdict = yield* exhaustive({
          axes: { fault: Rec.keys(CASES), mode: MODES },
          prop: ({ fault, mode }) =>
            Effect.gen(function* () {
              for (const name of fs.readdirSync(dir))
                fs.rmSync(path.join(dir, name), {
                  recursive: true,
                  force: true,
                });
              for (const [file, text] of Rec.toEntries(FILES))
                putFile(dir)(file, text);
              const c: Case = CASES[fault];
              putFile(dir)("base.json", JSON.stringify(manifestOf(BASE)));
              putFile(dir)(
                "decisions.json",
                c.raw ?? JSON.stringify(manifestOf(c.entries ?? BASE))
              );
              c.disk?.(dir);
              const input =
                c.entries === undefined && c.raw === undefined
                  ? path.join(dir, "absent.json")
                  : head;
              const given = {
                positional: [input],
                input: ["--input", input],
                manifest: ["--manifest", input],
              }[mode];
              const result = yield* runCli([
                "gate",
                "decision-lock",
                ...given,
                "--base-manifest",
                base,
                ...Arr.flatMap(c.replace ?? [], (id) => ["--replace", id]),
                "--cwd",
                dir,
                "--json",
              ]);
              assert.strictEqual(
                result.exitCode,
                c.exitCode,
                `${fault} ${result.output}`
              );
              assert.strictEqual(result.gate?.gate, "decision-lock");
              assert.strictEqual(result.gate?.ok, c.exitCode === 0);
              if (c.entries === undefined && c.raw === undefined) {
                assert.strictEqual(result.gate?.error?.code, "io");
                return;
              }
              const judged = yield* S.decodeUnknownEffect(
                C.DecisionLockVerdict
              )(result.gate?.verdict);
              assert.sameMembers(
                Arr.dedupe(Arr.map(judged.violations, (v) => v.code)),
                [...c.codes],
                fault
              );
              for (const v of judged.violations)
                if (
                  v.code !== "invalid-input" &&
                  v.code !== "stale-replacement"
                )
                  assert.isTrue(
                    Arr.some(
                      [CHECKOUT, REFUND, LEGACY, ADDED],
                      (e) => e.id === v.entry
                    ),
                    fault
                  );
              assert.strictEqual(
                judged.anchor,
                c.codes.includes("invalid-input") ? "none" : "base-manifest"
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        for (const [file, text] of Rec.toEntries(FILES))
          putFile(dir)(file, text);
        putFile(dir)("decisions.json", JSON.stringify(manifestOf(BASE)));
        const bootstrap = yield* runCli([
          "gate",
          "decision-lock",
          head,
          "--cwd",
          dir,
        ]);
        assert.strictEqual(bootstrap.exitCode, 0, bootstrap.output);
        const unanchored = yield* runCli([
          "gate",
          "decision-lock",
          head,
          "--replace",
          "refund",
          "--cwd",
          dir,
        ]);
        assert.strictEqual(unanchored.exitCode, 1, unanchored.output);
        const elsewhere = yield* runCli([
          "gate",
          "decision-lock",
          head,
          "--cwd",
          path.join(dir, "src"),
        ]);
        assert.strictEqual(elsewhere.exitCode, 1, elsewhere.output);
        for (const argv of [
          ["gate", "decision-lock", head, "--manifest", head],
          ["gate", "decision-lock", head, "--observed", head],
          ["gate", "decision-lock", head, "--known-violations", head],
          ["gate", "seam-manifest", head, "--replace", "refund"],
          ["gate", "contract-lock", head, "--replace", "refund"],
        ]) {
          const refused = yield* Effect.result(runCli(argv));
          assert.isTrue(Result.isFailure(refused), Arr.join(argv, " "));
          if (Result.isFailure(refused))
            assert.strictEqual(refused.failure.code, "usage");
        }
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
