import { readFileSync } from "node:fs";
import * as path from "node:path";

import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import {
  analyzePolicyFieldReads,
  type PolicyFieldReadCode,
  type PolicyFieldReadDiagnostic,
  type PolicyFieldReadInput,
} from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

const TIMEOUT = 30_000;
const FIELDS = ["alpha", "beta", "gamma", "delta"] as const;
const CONTRACTS = path.join(import.meta.dirname, "..", "contract");

type Fate = "dead" | "live" | "unread";
type Snippet = (field: string, id: string) => string;

const LIVE = {
  condition: (f) => `if (policy.${f} > input.n) return "over";`,
  optional: (f) => `if (policy?.${f}) return "set";`,
  literalKey: (f) => `if (policy["${f}"]) return "literal";`,
  constantKey: (f, i) => `const k${i} = "${f}"; if (policy[k${i}]) return "k";`,
  alias: (f, i) => `const p${i} = policy; if (p${i}.${f}) return "alias";`,
  destructured: (f, i) =>
    `const { ${f}: d${i} = 2 } = policy; if (d${i} > 1) return "d";`,
  pair: (f, i) =>
    `const [, b${i}] = [input, policy.${f}]; if (b${i}) return "pair";`,
  helper: (f, i) =>
    `const h${i} = (a, b) => a > b; if (h${i}(policy.${f}, 1)) return "h";`,
  whole: (f, i) =>
    `const w${i} = (p) => p.${f}; if (w${i}(policy)) return "w";`,
  hoisted: (f, i) =>
    `if (t${i}()) return "t"; function t${i}() { return policy.${f}; }`,
  table: (f, i) =>
    `const m${i} = { a: (p) => p.${f} }; if (m${i}[input.k](policy)) return "m";`,
  callback: (f) => `if (input.xs.some((x) => x > policy.${f})) return "cb";`,
  pushed: (f, i) =>
    `const o${i} = []; if (policy.${f}) o${i}.push(1); if (o${i}.length) return "o";`,
  closurePush: (f, i) =>
    `const c${i} = []; const add${i} = (m) => { c${i}.push(m); }; if (policy.${f}) add${i}(1); if (c${i}.length) return "c";`,
  assigned: (f, i) =>
    `let a${i} = 0; if (policy.${f}) a${i} = 1; if (a${i}) return "a";`,
  property: (f, i) =>
    `const q${i} = {}; q${i}.x = policy.${f}; if (q${i}.x) return "q";`,
  iterated: (f, i) =>
    `for (const z${i} of policy.${f}) if (z${i} === input.n) return "z";`,
  skipped: (f, i) =>
    `let n${i} = 0; for (const x of input.xs) { if (policy.${f}) continue; n${i} += 1; } if (n${i} > 2) return "n";`,
  bounded: (f, i) =>
    `for (let j${i} = 0; j${i} < policy.${f}; j${i} += 1) return "j";`,
  thrown: (f) => `if (policy.${f} < 0) throw new Error("negative");`,
  ternary: (f, i) =>
    `const e${i} = policy.${f} ? 1 : 2; if (e${i} > input.n) return "e";`,
  indexed: (f, i) =>
    `const r${i} = { a: 1, b: 2 }; if (r${i}[policy.${f}] < 2) return "r";`,
  fallback: (f, i) =>
    `const y${i} = (p) => p.${f} || 10; if (input.n > y${i}(policy)) return "y";`,
  replacedProperty: (f, i) =>
    `const x${i} = { a: 1 }; x${i}.a = policy.${f}; if (x${i}.a) return "x";`,
} satisfies Readonly<Record<string, Snippet>>;
const DEAD = {
  message: (f) => "if (input.bad) return `limit ${policy." + f + "}`;",
  overwrittenProperty: (f, i) =>
    `const x${i} = { a: policy.${f} }; x${i}.a = input.n; if (x${i}.a) return "x";`,
  trueDisjunct: (f) => `if (policy.${f} || true) input.f();`,
  statement: (f) => `policy.${f};`,
  logged: (f) => `console.log(policy.${f});`,
  unusedAlias: (f, i) => `const u${i} = policy.${f};`,
  unusedPattern: (f, i) => `const { ${f}: u${i} } = policy;`,
  emptyBranch: (f) => `if (policy.${f}) { }`,
  ignoredArgument: (f, i) =>
    `const g${i} = (a, b) => b; if (g${i}(policy.${f}, input.n)) return "g";`,
  discardedCall: (f, i) => `const r${i} = (a) => a > 1; r${i}(policy.${f});`,
  voided: (f) => `if (void policy.${f}) return "void";`,
  falseConjunct: (f) => `if (policy.${f} && false) return "never";`,
  overwritten: (f, i) =>
    `let y${i} = policy.${f}; y${i} = input.n; if (y${i}) return "y";`,
  sibling: (f, i) =>
    `const s${i} = { a: policy.${f}, b: input.n }; if (s${i}.b) return "s";`,
  loopBreak: (f) => `for (const x of input.xs) { if (policy.${f}) break; }`,
  sameTernary: (f, i) =>
    `const v${i} = policy.${f} ? 1 : 1; if (v${i} > input.n) return "v";`,
  sameReturns: (f, i) =>
    `const w${i} = () => { if (policy.${f}) return 1; return 1; }; if (w${i}() > input.n) return "w";`,
} satisfies Readonly<Record<string, Snippet>>;
const UNREAD = {
  absent: () => ";",
  shadowedParameter: (f, i) =>
    `const l${i} = (policy) => policy.${f}; if (l${i}({ ${f}: input.n })) return "l";`,
  shadowedBlock: (f) =>
    `{ const policy = { ${f}: input.n }; if (policy.${f}) return "b"; }`,
  typeOnly: (f, i) =>
    `const t${i}: typeof policy.${f} = input.n; if (t${i}) return "t";`,
  falseBranch: (f) => `if (false) return policy.${f};`,
  falseGuard: (f) => `if (false && policy.${f}) return "f";`,
  constantFlag: (f, i) =>
    `const on${i} = "off"; if (on${i} === "on" && policy.${f}) return "flag";`,
  afterReturn: (f, i) =>
    `const a${i} = () => { return 1; return policy.${f}; }; if (a${i}() > input.n) return "a";`,
  uncalled: (f, i) => `const n${i} = () => policy.${f};`,
  stringly: (f) => `if (input.name === "policy.${f}") return "string";`,
  otherObject: (f) => `if (input.${f}) return "input";`,
} satisfies Readonly<Record<string, Snippet>>;
const FORMS: Readonly<Record<Fate, ReadonlyArray<readonly [string, Snippet]>>> =
  {
    dead: Rec.toEntries<string, Snippet>(DEAD),
    live: Rec.toEntries<string, Snippet>(LIVE),
    unread: Rec.toEntries<string, Snippet>(UNREAD),
  };
const FATES = ["dead", "live", "unread"] as const;

const program = (snippets: ReadonlyArray<string>): string =>
  Arr.join(
    [
      "export const evaluate = (policy, input) => {",
      ...snippets,
      "return input.fallback;",
      "};",
    ],
    "\n"
  );
const analyze = (
  source: string,
  override: Partial<PolicyFieldReadInput> = {}
) =>
  analyzePolicyFieldReads({
    declaredFields: ["alpha"],
    evaluator: "evaluate",
    filename: "evaluator.ts",
    parameter: 0,
    policyPath: [],
    source,
    ...override,
  });
const byPosition = Order.combine(
  Order.mapInput(Order.Number, (d: PolicyFieldReadDiagnostic) => d.line),
  Order.mapInput(Order.String, (d: PolicyFieldReadDiagnostic) => d.code)
);

const HOSTILE: ReadonlyArray<readonly [string, PolicyFieldReadCode, string]> = [
  ["dynamic key", "dynamic-policy-key", "if (policy[input.k]) return 1;"],
  ["iteration", "dynamic-policy-key", "for (const x of policy) return x;"],
  [
    "spread",
    "policy-escape",
    "const c = { ...policy }; if (c.alpha) return 1;",
  ],
  ["rest", "policy-escape", "const { ...r } = policy; if (r.alpha) return 1;"],
  ["foreign call", "policy-escape", "if (check(policy)) return 1;"],
  ["wrapped call", "policy-escape", "if (check([{ policy }])) return 1;"],
  ["returned", "policy-escape", "if (input.n) return policy;"],
  ["constructed", "policy-escape", "if (new Check(policy).ok) return 1;"],
  ["write", "policy-mutation", "policy.alpha = 1;"],
  ["delete", "policy-mutation", "delete policy.alpha;"],
  ["undeclared", "undeclared-policy-field", "if (policy.omega) return 1;"],
  ["try", "unhandled-syntax", "try { input.f(); } catch { return 1; }"],
  ["switch", "unhandled-syntax", "switch (input.n) { default: return 1; }"],
  ["sequence", "unhandled-syntax", "if ((policy.alpha, input.n)) return 1;"],
  ["update", "unhandled-syntax", "let x = 0; x++;"],
  ["var", "unhandled-syntax", "{ var x = input.n; }"],
  ["this", "unhandled-syntax", "if (this.alpha) return 1;"],
  ["argument spread", "unhandled-syntax", "((a) => a)(...input.xs);"],
  [
    "deep",
    "analysis-budget-exceeded",
    `if (${Str.repeat(1_100)("!")}1) return 1;`,
  ],
  ["parse error", "parse-error", "if (policy.alpha { return 1; }"],
];

interface RealEvaluator {
  readonly evaluator: string;
  readonly fields: ReadonlyArray<string>;
  readonly file: string;
  readonly mutations: ReadonlyArray<
    readonly [find: string, replace: string, dead: ReadonlyArray<string>]
  >;
  readonly policyPath: ReadonlyArray<string>;
}
const REAL: ReadonlyArray<RealEvaluator> = [
  {
    evaluator: "evaluateKernelQuorum",
    fields: ["allowedKernels", "minDistinctKernels"],
    file: "quorum.ts",
    mutations: [
      ["ks.length < p.minDistinctKernels", "false", ["minDistinctKernels"]],
      [
        "ks.length < p.minDistinctKernels",
        "p.minDistinctKernels && false",
        ["minDistinctKernels"],
      ],
      [
        "ks.length < p.minDistinctKernels",
        "ks.length < 2",
        ["minDistinctKernels"],
      ],
    ],
    policyPath: ["policy"],
  },
  {
    evaluator: "acceptAntiTheaterReceipt",
    fields: ["minPct", "mutantsKilled", "mutantsTotal"],
    file: "anti-theater.ts",
    mutations: [
      ["k.mutantsTotal, k.minPct)", "k.mutantsTotal, 0)", ["minPct"]],
      [
        "return meetsPercent(k.mutantsKilled, k.mutantsTotal, k.minPct)",
        "void k.minPct;\n      return meetsPercent(k.mutantsKilled, k.mutantsTotal, 0)",
        ["minPct"],
      ],
    ],
    policyPath: ["ratio"],
  },
  {
    evaluator: "policyWeakenings",
    fields: [
      "allowAxioms",
      "leanDeps",
      "policyDigest",
      "sandboxMode",
      "vacuityMode",
    ],
    file: "policy.ts",
    mutations: [
      [
        "for (const axiom of head.allowAxioms)",
        "for (const axiom of [])",
        ["allowAxioms"],
      ],
      [
        "if (base.policyDigest === head.policyDigest) return [];",
        "const same = base.policyDigest === head.policyDigest;",
        ["policyDigest"],
      ],
    ],
    policyPath: ["head"],
  },
  {
    evaluator: "evaluateDecoded",
    fields: [
      "additionalThresholds",
      "allowAuthorizedReset",
      "allowPeakRebaseOnReset",
      "breachComparison",
      "guardedActions",
      "maxDrawdownBps",
      "resetAuthorities",
      "resetCooldownMs",
      "resetCooldownSlots",
    ],
    file: "revert-persistence-seam.ts",
    mutations: [
      [
        "policy.allowPeakRebaseOnReset &&",
        "true &&",
        ["allowPeakRebaseOnReset"],
      ],
    ],
    policyPath: ["policy"],
  },
];

describe("policy field read detector MBT", () => {
  it.effect(
    "agrees with a composition oracle on live, dead, and unread fields and their lines",
    () =>
      Effect.gen(function* () {
        const seen = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0x298_0010,
          runs: 400,
          gen: (t) =>
            Arr.map(FIELDS.slice(0, t.int(1, FIELDS.length)), (field) => {
              const fate = t.pick(FATES) ?? "dead";
              const forms = FORMS[fate];
              const [name, snippet] = forms[t.int(0, forms.length - 1)] ?? [
                "absent",
                () => ";",
              ];
              return { fate, field, name, snippet };
            }),
          prop: (parts) =>
            Effect.sync(() => {
              const source = program(
                Arr.map(parts, ({ field, snippet }, index) =>
                  snippet(field, String(index))
                )
              );
              const report = analyze(source, {
                declaredFields: Arr.map(parts, (part) => part.field).reverse(),
              });
              const expected = Arr.flatMap(
                parts,
                ({ fate, field }, index): Array<PolicyFieldReadDiagnostic> => {
                  if (fate === "live") return [];
                  return fate === "dead"
                    ? [
                        {
                          code: "dead-policy-field",
                          line: index + 2,
                          subject: field,
                        },
                      ]
                    : [
                        {
                          code: "unread-policy-field",
                          line: 1,
                          subject: field,
                        },
                      ];
                }
              );
              const order = Order.combine(
                byPosition,
                Order.mapInput(
                  Order.String,
                  (d: PolicyFieldReadDiagnostic) => d.subject
                )
              );
              assert.deepStrictEqual(
                report.diagnostics,
                Arr.sort(expected, order),
                source
              );
              assert.deepStrictEqual(
                report.deadFields,
                Arr.sort(
                  Arr.map(expected, (d) => d.subject),
                  Order.String
                )
              );
              assert.strictEqual(report.accepted, expected.length === 0);
              for (const { fate, name } of parts) seen.add(`${fate}:${name}`);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(
          seen.size,
          FORMS.dead.length + FORMS.live.length + FORMS.unread.length
        );
      }),
    TIMEOUT
  );

  it.effect(
    "fails closed on escapes, dynamic keys, mutation, unmodeled syntax, and malformed requests",
    () =>
      Effect.gen(function* () {
        const seen = new Set<string>();
        const live = `if (policy.alpha) return "live";`;
        const verdict = yield* checkTape({
          seed: 0x298_0011,
          runs: 200,
          gen: (t) => ({
            hostile: HOSTILE[t.int(0, HOSTILE.length - 1)],
            padding: t.int(1, 4),
          }),
          prop: ({ hostile, padding }) =>
            Effect.sync(() => {
              assert.isDefined(hostile);
              const [name, code, snippet] = hostile;
              const pad = Arr.makeBy(padding, () => ";");
              const clean = analyze(program([...pad, live]));
              assert.isTrue(clean.accepted, JSON.stringify(clean));
              const report = analyze(program([...pad, live, snippet]));
              assert.isFalse(report.accepted, name);
              const found = Arr.filter(
                report.diagnostics,
                (d) => d.code === code
              );
              assert.isAbove(
                found.length,
                0,
                `${name}: ${JSON.stringify(report)}`
              );
              if (code !== "parse-error" && code !== "analysis-budget-exceeded")
                assert.strictEqual(
                  found[0]?.line,
                  name === "returned" ? 1 : padding + 3,
                  name
                );
              seen.add(name);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(seen.size, HOSTILE.length);

        const source = program([live]);
        const codesOf = (
          text: string,
          override: Partial<PolicyFieldReadInput>
        ): ReadonlyArray<string> => {
          const report = analyze(text, override);
          assert.isFalse(report.accepted);
          return Arr.map(report.diagnostics, (d) => d.code);
        };
        assert.include(
          codesOf(source, { declaredFields: [] }),
          "invalid-declared-fields"
        );
        assert.include(
          codesOf(source, { declaredFields: ["alpha", "alpha"] }),
          "invalid-declared-fields"
        );
        assert.include(
          codesOf(
            `${source}\nconst lax = (policy, input) => 1; const either = input ? evaluate : lax;`,
            { evaluator: "either" }
          ),
          "evaluator-not-found"
        );
        for (const override of [{ evaluator: "missing" }, { parameter: 2 }])
          assert.include(codesOf(source, override), "evaluator-not-found");
        assert.include(
          codesOf(`${source}\nconst lazy = import("x"); label: ;`, {}),
          "unhandled-syntax"
        );
        assert.deepStrictEqual(
          analyze(
            `${Str.replace("export ", "")(source)}\nconst idle = () => { with (idle) idle(); };`,
            { filename: "evaluator.cjs" }
          ).diagnostics,
          [{ code: "unhandled-syntax", line: 5, subject: "WithStatement" }]
        );
      }),
    TIMEOUT
  );

  it.effect(
    "passes real contract evaluators and rejects dead policy fields planted in their source",
    () =>
      Effect.gen(function* () {
        const sources = new Map(
          Arr.map(REAL, ({ file }) => [
            file,
            readFileSync(path.join(CONTRACTS, file), "utf8"),
          ])
        );
        const seen = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0x298_0012,
          runs: 40,
          gen: (t) => {
            const real = REAL[t.int(0, REAL.length - 1)];
            const count = real?.mutations.length ?? 1;
            return { mutation: t.int(0, count - 1), real, tag: t.int(1, 999) };
          },
          prop: ({ mutation, real, tag }) =>
            Effect.sync(() => {
              assert.isDefined(real);
              const { evaluator, fields, file, policyPath } = real;
              const source = sources.get(file) ?? "";
              const request = {
                declaredFields: fields,
                evaluator,
                filename: file,
                policyPath,
              };
              const clean = analyze(source, request);
              assert.deepStrictEqual(clean, {
                accepted: true,
                deadFields: [],
                diagnostics: [],
              });
              const ghost = `zzPlanted${String(tag)}`;
              const planted = analyze(source, {
                ...request,
                declaredFields: [...fields, ghost],
              });
              assert.isFalse(planted.accepted);
              assert.deepStrictEqual(planted.deadFields, [ghost]);
              const entry = real.mutations[mutation];
              assert.isDefined(entry);
              const [find, replace, dead] = entry;
              assert.strictEqual(Str.split(find)(source).length, 2, find);
              const mutated = analyze(
                Str.replace(find, replace)(source),
                request
              );
              assert.isFalse(mutated.accepted);
              assert.deepStrictEqual(mutated.deadFields, dead);
              seen.add(`${file}:${String(mutation)}`);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(
          seen.size,
          Arr.flatMap(REAL, (real) => real.mutations).length
        );
      }),
    TIMEOUT
  );
});
