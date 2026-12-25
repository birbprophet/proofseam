import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

export const STATEMENT_BASELINE_PATH = "lean/statement-baseline.json";
const STATEMENT_UPDATE = "vp run statements:update";

const StatementEntry = Schema.Struct({
  specHash: C.Sha256Digest,
  theorems: Schema.Record(C.WellFormedString, C.Sha256Digest).check(
    Schema.makeFilter((t) => Rec.size(t) > 0 || "module entry has no theorems")
  ),
});

export const StatementBaseline = Schema.Struct({
  schemaVersion: Schema.Literal("statement-baseline/1"),
  toolchain: C.WellFormedString,
  modules: Schema.Record(C.WellFormedString, StatementEntry).check(
    Schema.makeFilter((m) => Rec.size(m) > 0 || "baseline has no modules")
  ),
});
export type StatementBaseline = typeof StatementBaseline.Type;

type Receipts = ReadonlyArray<C.VerificationReceipt>;
type Reports = ReadonlyArray<V.StatementInspectReport>;

export const decodeStatementBaseline = (
  raw: string
): Result.Result<StatementBaseline, string> => {
  const parsed = C.parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return Result.mapError(
    Schema.decodeUnknownResult(StatementBaseline)(parsed.success, {
      onExcessProperty: "error",
    }),
    (e) => e.message
  );
};

const byName = Order.mapInput(
  Order.String,
  ([name]: readonly [string, unknown]) => name
);
const sameNames = (a: ReadonlyArray<string>, b: ReadonlyArray<string>) =>
  C.canonicalJson([...a]) === C.canonicalJson([...b]);
const lookup = <A>(
  record: Readonly<Record<string, A>>,
  key: string
): A | undefined => (Rec.has(record, key) ? record[key] : undefined);

const listed = (xs: ReadonlyArray<string>) =>
  xs.length > 20
    ? `${Arr.join(Arr.take(xs, 20), "; ")}; and ${String(xs.length - 20)} more`
    : Arr.join(xs, "; ");

const statementDigests = (
  report: V.StatementInspectReport
): Result.Result<ReadonlyMap<string, C.Sha256Digest>, string> => {
  const known = new Map(Arr.map(report.closure, (d) => [d.name, d] as const));
  const digests = new Map<string, C.Sha256Digest>();
  for (const theorem of report.theorems) {
    const { name, levelParams, rawType, axioms } = theorem;
    const definitions = Arr.flatMap(theorem.closureNames, (n) => {
      const definition = known.get(n);
      return definition === undefined ? [] : [definition];
    });
    const reported = V.computeTransitiveClosureHash({
      toolchain: report.toolchain,
      name,
      levelParams,
      rawType,
      axioms,
      definitions,
    });
    if (reported !== theorem.transitiveClosureHash)
      return Result.fail(
        `${report.moduleName}: statement report contradicts itself on ${name}`
      );
    digests.set(
      name,
      V.computeTransitiveClosureHash({
        toolchain: "any",
        name,
        levelParams,
        rawType,
        axioms: [],
        definitions: Arr.map(definitions, (d) => ({
          ...d,
          module: "any",
          axioms: [],
        })),
      })
    );
  }
  return Result.succeed(digests);
};

export const buildStatementBaseline = (
  reports: Reports
): Result.Result<StatementBaseline, string> => {
  const modules: Array<readonly [string, unknown]> = [];
  for (const report of Arr.sortWith(
    reports,
    (r) => r.moduleName,
    Order.String
  )) {
    const digests = statementDigests(report);
    if (Result.isFailure(digests)) return Result.fail(digests.failure);
    modules.push([
      report.moduleName,
      {
        specHash: report.specHash,
        theorems: Rec.fromEntries(Arr.sort(digests.success, byName)),
      },
    ]);
  }
  const toolchains = Arr.dedupe(Arr.map(reports, (r) => r.toolchain));
  return Result.mapError(
    Schema.decodeUnknownResult(StatementBaseline)({
      schemaVersion: "statement-baseline/1",
      toolchain: toolchains.length === 1 ? toolchains[0] : "",
      modules: Rec.fromEntries(modules),
    }),
    (e) => e.message
  );
};

export interface StatementSources {
  readonly baseline: StatementBaseline;
  readonly trusted: StatementBaseline | undefined;
  readonly head: Receipts;
  readonly toolchain: string;
  readonly elsewhere?: ReadonlyArray<string>;
}

const statementsOf = (baseline: StatementBaseline) =>
  new Map(
    Arr.flatMap(Rec.toEntries(baseline.modules), ([, { theorems }]) =>
      Rec.toEntries(theorems)
    )
  );

export const statementRegressions = (input: {
  readonly baseline: StatementBaseline;
  readonly trusted: StatementBaseline;
}): ReadonlyArray<string> => {
  const now = statementsOf(input.baseline);
  return Arr.flatMap([...statementsOf(input.trusted)], ([name, statement]) => {
    const next = now.get(name);
    if (next === statement) return [];
    return [`${next === undefined ? "dropped" : "altered"} ${name}`];
  });
};

const refuseRegressions = ({
  baseline,
  trusted,
}: Pick<StatementSources, "baseline" | "trusted">): Result.Result<
  void,
  string
> => {
  const regressions =
    trusted === undefined ? [] : statementRegressions({ baseline, trusted });
  return regressions.length === 0
    ? Result.void
    : Result.fail(
        `${STATEMENT_BASELINE_PATH} weakens the merge base: ${listed(regressions)}. Restore these statements.`
      );
};

const reconcile = (input: StatementSources): Result.Result<void, string> => {
  const { baseline, elsewhere = [], head, toolchain } = input;
  if (baseline.toolchain !== toolchain)
    return Result.fail(
      `${STATEMENT_BASELINE_PATH} records toolchain ${baseline.toolchain}, not ${toolchain}. Run \`${STATEMENT_UPDATE}\`.`
    );
  const names = Arr.flatMap(Rec.values(baseline.modules), ({ theorems }) =>
    Rec.keys(theorems)
  );
  if (elsewhere.length > 0 && new Set(names).size !== names.length)
    return Result.fail(
      `${STATEMENT_BASELINE_PATH} records a theorem that has two owning modules`
    );
  const stale = Arr.filter(head, (r) => {
    const entry = lookup(baseline.modules, r.moduleName);
    return entry !== undefined && entry.specHash !== r.specHash;
  });
  if (stale.length > 0)
    return Result.fail(
      `${STATEMENT_BASELINE_PATH} records other sources for ${listed(
        Arr.map(stale, (r) => r.moduleName)
      )}. Run \`${STATEMENT_UPDATE}\`.`
    );
  return refuseRegressions(input);
};

export const nextBaseline = (input: {
  readonly reports: Reports;
  readonly trusted: StatementBaseline | undefined;
}): Result.Result<StatementBaseline, string> =>
  Result.flatMap(buildStatementBaseline(input.reports), (baseline) =>
    Result.map(
      refuseRegressions({ baseline, trusted: input.trusted }),
      () => baseline
    )
  );

export const modulesToMeasure = ({
  baseline,
  trusted,
  head,
}: StatementSources): ReadonlyArray<string> =>
  Arr.map(
    Arr.filter(head, (receipt) => {
      const entry = lookup(baseline.modules, receipt.moduleName);
      const known = lookup(trusted?.modules ?? {}, receipt.moduleName);
      return !(
        entry !== undefined &&
        known !== undefined &&
        trusted?.toolchain === baseline.toolchain &&
        C.canonicalJson(entry) === C.canonicalJson(known)
      );
    }),
    (receipt) => receipt.moduleName
  );

type Statements = ReadonlyMap<string, C.Sha256Digest | undefined>;

const measuredStatements = (
  receipt: C.VerificationReceipt,
  reports: Reports
): Result.Result<Statements, string> => {
  const refuse = (reason: string) =>
    Result.fail(`${receipt.moduleName}: ${reason}`);
  const matching = Arr.filter(
    reports,
    (r) => r.moduleName === receipt.moduleName
  );
  const [report] = matching;
  if (report === undefined || matching.length !== 1)
    return refuse(
      `expected 1 statement report, got ${String(matching.length)}`
    );
  if (
    report.specHash !== receipt.specHash ||
    report.toolchain !== receipt.toolchain
  )
    return refuse("statement report measured different sources");
  return statementDigests(report);
};

const ownReceipt = (input: {
  readonly receipt: C.VerificationReceipt;
  readonly statements: Statements;
  readonly secret: string;
}): Result.Result<C.VerificationReceipt, string> => {
  const { receipt, statements, secret } = input;
  const claims = Arr.map(
    Arr.filter(receipt.claims, (c) => statements.has(c.name)),
    (claim) => {
      const statement = statements.get(claim.name);
      return statement === undefined
        ? claim
        : { ...claim, evidence: `${claim.evidence}; stmt=${statement}` };
    }
  );
  return Result.mapError(
    C.deriveReceipt({
      parent: receipt,
      patch: { claims, theoremCount: claims.length },
      secret,
    }),
    (e) => `${receipt.moduleName}: ${e}`
  );
};

export const statementPair = (
  input: StatementSources & {
    readonly reports: Reports;
    readonly secret: string;
  }
): Result.Result<
  {
    readonly baseReceipt: Receipts;
    readonly headReceipt: Receipts;
    readonly pinned: V.StatementImmutabilityPin;
  },
  string
> => {
  const reconciled = reconcile(input);
  if (Result.isFailure(reconciled)) return Result.fail(reconciled.failure);
  const measured = new Set(modulesToMeasure(input));
  const head: Array<C.VerificationReceipt> = [];
  const owned = new Set<string>();
  for (const receipt of input.head) {
    const { moduleName } = receipt;
    const statements: Result.Result<Statements, string> = measured.has(
      moduleName
    )
      ? measuredStatements(receipt, input.reports)
      : Result.succeed(
          new Map(
            Arr.map(
              Rec.keys(
                lookup(input.baseline.modules, moduleName)?.theorems ?? {}
              ),
              (name) => [name, undefined] as const
            )
          )
        );
    if (Result.isFailure(statements)) return Result.fail(statements.failure);
    const own = ownReceipt({
      receipt,
      statements: statements.success,
      secret: input.secret,
    });
    if (Result.isFailure(own)) return Result.fail(own.failure);
    if (own.success.theoremCount !== statements.success.size)
      return Result.fail(
        `${moduleName}: receipt does not claim every theorem it states`
      );
    for (const name of statements.success.keys()) {
      if (owned.has(name))
        return Result.fail(`${moduleName}: ${name} has two owning modules`);
      owned.add(name);
    }
    head.push(own.success);
  }
  const recorded = new Set(
    Arr.flatMap(input.elsewhere ?? [], (moduleName) =>
      Rec.keys(lookup(input.baseline.modules, moduleName)?.theorems ?? {})
    )
  );
  const unowned = Arr.dedupe(
    Arr.filter(
      Arr.flatMap(input.head, (r) => Arr.map(r.claims, (c) => c.name)),
      (name) => !owned.has(name) && !recorded.has(name)
    )
  );
  if (unowned.length > 0)
    return Result.fail(`theorems without a statement: ${listed(unowned)}`);
  const baseReceipt = Arr.map(
    Arr.filter(
      Rec.toEntries(input.baseline.modules),
      ([moduleName]) => !Arr.contains(input.elsewhere ?? [], moduleName)
    ),
    ([moduleName, entry]): C.VerificationReceipt => {
      const claims = Arr.map(
        Rec.toEntries(entry.theorems),
        ([name, statement]) => ({
          name,
          status: "proven" as const,
          evidence: Arr.join(
            [
              "lean4 kernel: axiom-free proof",
              ...(measured.has(moduleName) ? [`stmt=${statement}`] : []),
            ],
            "; "
          ),
        })
      );
      return {
        moduleName,
        specHash: entry.specHash,
        backend: "lean4",
        toolchain: input.baseline.toolchain,
        tcbLoc: 0,
        deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
        theoremCount: claims.length,
        claims,
      };
    }
  );
  return Result.succeed({
    baseReceipt,
    headReceipt: head,
    pinned: { toolchain: input.toolchain },
  });
};

export const judgeStatements = (input: {
  readonly verdict: V.StatementImmutabilityVerdict;
  readonly head: Receipts;
}): Result.Result<number, string> => {
  const { verdict, head } = input;
  if (!verdict.accepted)
    return Result.fail(
      `Lean statements differ from ${STATEMENT_BASELINE_PATH}: ${listed(
        Arr.map(verdict.violations, (v) => `[${v.code}] ${v.message}`)
      )}. Restore them.`
    );
  if (verdict.addedTheorems.length > 0)
    return Result.fail(
      `Theorems missing from ${STATEMENT_BASELINE_PATH}: ${listed(verdict.addedTheorems)}. Run \`${STATEMENT_UPDATE}\`.`
    );
  const modules = Arr.sort(
    Arr.map(head, (r) => r.moduleName),
    Order.String
  );
  if (!sameNames(verdict.modulesCompared, modules))
    return Result.fail("statement verdict does not cover every Lean module");
  const total = Arr.reduce(head, 0, (n, r) => n + r.theoremCount);
  const theorems = total - verdict.strengthenedTheorems.length;
  return verdict.preservedTheorems.length === theorems
    ? Result.succeed(total)
    : Result.fail("statement verdict does not cover every Lean theorem");
};
