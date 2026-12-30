import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const assertValidVerdict = (v: C.ResourceOutcomeVerdict): void => {
  assert.isTrue(S.is(C.ResourceOutcomeVerdict)(v), JSON.stringify(v));
  assert.strictEqual(v.accepted, v.violations.length === 0);
};

const codesOf = (v: C.ResourceOutcomeVerdict): ReadonlyArray<string> =>
  Arr.map(v.violations, (f) => f.code);

const requireItem = <T>(
  xs: ReadonlyArray<T>,
  idx: number,
  label: string
): T => {
  const item = xs[idx];
  if (item === undefined) {
    throw new Error(
      `Missing test fixture item ${label} at index ${String(idx)}`
    );
  }
  return item;
};

const uniqueSortedCodes = (
  v: C.ResourceOutcomeVerdict
): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe(Arr.map(v.violations, (f) => f.code)), Order.String);

const buildResourceSchema = (
  kind: C.ResourceSourceKind,
  names: ReadonlyArray<string>
): string => {
  if (kind === "table-factory") {
    return Arr.join(
      Arr.map(names, (n) => `export const ${n} = pgTable("${n}", {});`),
      "\n"
    );
  }
  if (kind === "const-array") {
    return `export const RESOURCES = [${Arr.join(
      Arr.map(names, (n) => `"${n}"`),
      ", "
    )}] as const;`;
  }
  if (kind === "const-object") {
    return `export const RESOURCES = { ${Arr.join(
      Arr.map(names, (n) => `${n}: "${n}"`),
      ", "
    )} } as const;`;
  }
  return `export enum Resource { ${Arr.join(
    Arr.map(names, (n) => `${Str.capitalize(n)} = "${n}"`),
    ", "
  )} }`;
};

const buildGuardStatement = (
  mode: C.ResourceGuardMode,
  guardFn: string,
  scopeVar: string
): string => {
  if (mode === "throws") return `${guardFn}(${scopeVar});`;
  if (mode === "returns-boolean") {
    return `const ok = ${guardFn}(${scopeVar});\n  if (!ok) { throw new Error("denied"); }`;
  }
  if (mode === "returns-result") {
    return `const check = ${guardFn}(${scopeVar});\n  if (Result.isFailure(check)) { throw new Error("denied"); }`;
  }
  return `yield* ${guardFn}(${scopeVar});`;
};

const buildResourceStoreCode = (opts: {
  readonly resourceName: string;
  readonly scopeParam: string;
  readonly guardFn: string;
  readonly guardMode: C.ResourceGuardMode;
  readonly erasureFn: string;
  readonly extraResourceName?: string;
}): string => {
  const g = buildGuardStatement(opts.guardMode, opts.guardFn, opts.scopeParam);
  const fnPrefix =
    opts.guardMode === "effect" ? "export function* " : "export function ";
  const extraErase =
    opts.extraResourceName === undefined
      ? ""
      : `\n  db.delete(${opts.extraResourceName}, ${opts.scopeParam});`;
  return Arr.join(
    [
      `${fnPrefix}readRecord(${opts.scopeParam}: string) {`,
      `  ${g}`,
      `  return db.select(${opts.resourceName}, ${opts.scopeParam});`,
      `}`,
      `${fnPrefix}writeRecord(${opts.scopeParam}: string, payload: unknown) {`,
      `  ${g}`,
      `  return db.insert(${opts.resourceName}, ${opts.scopeParam}, payload);`,
      `}`,
      `export function ${opts.erasureFn}(${opts.scopeParam}: string) {`,
      `  db.delete(${opts.resourceName}, ${opts.scopeParam});${extraErase}`,
      `}`,
    ],
    "\n"
  );
};

const buildFullResourceFixture = (opts?: {
  readonly sourceKind?: C.ResourceSourceKind;
  readonly guardMode?: C.ResourceGuardMode;
  readonly retainAudit?: boolean;
}) => {
  const sourceKind = opts?.sourceKind ?? "table-factory";
  const guardMode = opts?.guardMode ?? "throws";
  const retainAudit = opts?.retainAudit ?? false;
  const names = retainAudit ? ["orders", "auditLogs"] : ["orders", "invoices"];
  const schemaCode = buildResourceSchema(sourceKind, names);
  const g = buildGuardStatement(
    guardMode,
    "assertWorkspaceScope",
    "workspaceId"
  );
  const fnPrefix =
    guardMode === "effect" ? "export function* " : "export function ";
  const storeCode = Arr.join(
    [
      `${fnPrefix}readOrders(workspaceId: string) {`,
      `  ${g}`,
      `  return db.select(orders, workspaceId);`,
      `}`,
      `${fnPrefix}writeOrders(workspaceId: string, row: unknown) {`,
      `  ${g}`,
      `  return db.insert(orders, workspaceId, row);`,
      `}`,
      retainAudit
        ? `${fnPrefix}readAuditLogs(workspaceId: string) {\n  ${g}\n  return db.select(auditLogs, workspaceId);\n}`
        : `${fnPrefix}readInvoices(workspaceId: string) {\n  ${g}\n  return db.select(invoices, workspaceId);\n}`,
      retainAudit
        ? `${fnPrefix}writeAuditLogs(workspaceId: string, row: unknown) {\n  ${g}\n  return db.insert(auditLogs, workspaceId, row);\n}`
        : `${fnPrefix}writeInvoices(workspaceId: string, row: unknown) {\n  ${g}\n  return db.insert(invoices, workspaceId, row);\n}`,
      `export function eraseWorkspace(workspaceId: string) {`,
      `  db.delete(orders, workspaceId);`,
      retainAudit ? `` : `  db.delete(invoices, workspaceId);`,
      `}`,
    ],
    "\n"
  );

  const resources: ReadonlyArray<C.ResourceEntry> = [
    {
      id: "orders",
      scope: "workspaceId",
      readFunctions: [
        { file: "store.ts", fn: "readOrders", scopeParam: "workspaceId" },
      ],
      writeFunctions: [
        { file: "store.ts", fn: "writeOrders", scopeParam: "workspaceId" },
      ],
      guard: { fn: "assertWorkspaceScope", mode: guardMode },
      erasure: {
        kind: "routine",
        file: "store.ts",
        fn: "eraseWorkspace",
        scopeParam: "workspaceId",
      },
    },
    retainAudit
      ? {
          id: "auditLogs",
          scope: "workspaceId",
          readFunctions: [
            {
              file: "store.ts",
              fn: "readAuditLogs",
              scopeParam: "workspaceId",
            },
          ],
          writeFunctions: [
            {
              file: "store.ts",
              fn: "writeAuditLogs",
              scopeParam: "workspaceId",
            },
          ],
          guard: { fn: "assertWorkspaceScope", mode: guardMode },
          erasure: {
            kind: "retained",
            reason: "immutable compliance ledger retained for statutory period",
          },
        }
      : {
          id: "invoices",
          scope: "workspaceId",
          readFunctions: [
            { file: "store.ts", fn: "readInvoices", scopeParam: "workspaceId" },
          ],
          writeFunctions: [
            {
              file: "store.ts",
              fn: "writeInvoices",
              scopeParam: "workspaceId",
            },
          ],
          guard: { fn: "assertWorkspaceScope", mode: guardMode },
          erasure: {
            kind: "routine",
            file: "store.ts",
            fn: "eraseWorkspace",
            scopeParam: "workspaceId",
          },
        },
  ];

  const controls: ReadonlyArray<C.ResourceOutcomeControl> = [
    {
      id: "ctrl-unregistered",
      expectedCode: "resource-unregistered",
      file: "schema.ts",
      find: (() => {
        if (sourceKind === "table-factory")
          return `export const orders = pgTable("orders", {});`;
        if (sourceKind === "const-array") return `"orders"`;
        if (sourceKind === "const-object") return `orders: "orders"`;
        return `Orders = "orders"`;
      })(),
      replace: (() => {
        if (sourceKind === "table-factory")
          return `export const orders = pgTable("orders", {});\nexport const tempCache = pgTable("tempCache", {});`;
        if (sourceKind === "const-array") return `"orders", "tempCache"`;
        if (sourceKind === "const-object")
          return `orders: "orders", tempCache: "tempCache"`;
        return `Orders = "orders", TempCache = "tempCache"`;
      })(),
    },
    {
      id: "ctrl-missing-in-source",
      expectedCode: "resource-missing-in-source",
      file: "schema.ts",
      find: (() => {
        if (sourceKind === "table-factory")
          return `export const orders = pgTable("orders", {});`;
        if (sourceKind === "const-array") return `"orders", `;
        if (sourceKind === "const-object") return `orders: "orders", `;
        return `Orders = "orders", `;
      })(),
      replace: "",
    },
    {
      id: "ctrl-unguarded",
      expectedCode: "resource-unguarded-access",
      file: "store.ts",
      find: `  ${g}\n  return db.select(orders, workspaceId);`,
      replace: `  return db.select(orders, workspaceId);`,
    },
    {
      id: "ctrl-guard-after",
      expectedCode: "resource-guard-after-access",
      file: "store.ts",
      find: `  ${g}\n  return db.select(orders, workspaceId);`,
      replace: `  const row = db.select(orders, workspaceId);\n  ${g}\n  return row;`,
    },
    {
      id: "ctrl-guard-ignored",
      expectedCode: "resource-guard-result-ignored",
      file: "store.ts",
      find: `  ${g}\n  return db.select(orders, workspaceId);`,
      replace: (() => {
        if (guardMode === "throws")
          return `  try { assertWorkspaceScope(workspaceId); } catch {}\n  return db.select(orders, workspaceId);`;
        if (guardMode === "returns-boolean")
          return `  const ok = assertWorkspaceScope(workspaceId);\n  return db.select(orders, workspaceId);`;
        if (guardMode === "returns-result")
          return `  const check = assertWorkspaceScope(workspaceId);\n  return db.select(orders, workspaceId);`;
        return `  assertWorkspaceScope(workspaceId);\n  return db.select(orders, workspaceId);`;
      })(),
    },
    {
      id: "ctrl-scope-mismatch",
      expectedCode: "resource-guard-scope-mismatch",
      file: "store.ts",
      find: `  ${g}\n  return db.select(orders, workspaceId);`,
      replace: `  ${buildGuardStatement(guardMode, "assertWorkspaceScope", "otherId")}\n  return db.select(orders, workspaceId);`,
    },
    {
      id: "ctrl-constant-scope",
      expectedCode: "resource-constant-scope",
      file: "store.ts",
      find: `  ${g}\n  return db.select(orders, workspaceId);`,
      replace: `  ${buildGuardStatement(guardMode, "assertWorkspaceScope", `"global"`)}\n  return db.select(orders, "global");`,
    },
    {
      id: "ctrl-bypass",
      expectedCode: "resource-bypass-access",
      file: "store.ts",
      find: `export function eraseWorkspace(workspaceId: string) {`,
      replace: `export function sneakRead(workspaceId: string) {\n  return db.select(orders, workspaceId);\n}\nexport function eraseWorkspace(workspaceId: string) {`,
    },
    {
      id: "ctrl-erasure-missing",
      expectedCode: "resource-erasure-missing",
      file: "store.ts",
      find: retainAudit
        ? `  db.delete(orders, workspaceId);`
        : `  db.delete(orders, workspaceId);\n  db.delete(invoices, workspaceId);`,
      replace: `  return;`,
    },
    {
      id: "ctrl-erasure-wrong",
      expectedCode: "resource-erasure-wrong-resource",
      file: "store.ts",
      find: `  db.delete(orders, workspaceId);`,
      replace: retainAudit
        ? `  db.delete(otherTable, workspaceId);`
        : `  db.delete(otherTable, workspaceId);`,
    },
    {
      id: "ctrl-erasure-scope",
      expectedCode: "resource-erasure-scope-mismatch",
      file: "store.ts",
      find: `  db.delete(orders, workspaceId);`,
      replace: `  db.delete(orders, wrongId);`,
    },
  ];

  const input: C.ResourceOutcomeInput = {
    schemaVersion: C.RESOURCE_OUTCOME_SCHEMA_VERSION,
    seamId: "workspace-resources",
    resourceRegistry: {
      resourceSource: { path: "schema.ts", kind: sourceKind },
      scanFiles: ["store.ts"],
      resources,
    },
    controls,
  };

  const sources: ReadonlyArray<C.ResourceOutcomeSource> = [
    { path: "schema.ts", content: schemaCode },
    { path: "store.ts", content: storeCode },
  ];

  return { input, sources };
};

const buildUnionCode = (
  kind: C.OutcomeUnionKind,
  unionName: string,
  variants: ReadonlyArray<string>,
  tagField: string
): string => {
  if (kind === "literal-union") {
    return `export type ${unionName} = ${Arr.join(
      Arr.map(variants, (v) => `"${v}"`),
      " | "
    )};`;
  }
  if (kind === "tagged-union") {
    return `export type ${unionName} = ${Arr.join(
      Arr.map(
        variants,
        (v) => `{ readonly ${tagField}: "${v}"; readonly value: number }`
      ),
      " | "
    )};`;
  }
  if (kind === "effect-schema-union") {
    const members = Arr.map(
      variants,
      (v) => `S.TaggedStruct("${v}", { value: S.Number })`
    );
    return `import * as S from "effect/Schema";\nexport const ${unionName} = S.Union([${Arr.join(members, ", ")}]);`;
  }
  const classes = Arr.map(
    variants,
    (v) => `export class ${v} extends Data.TaggedError("${v}")<{}> {}`
  );
  return `import * as Data from "effect/Data";\n${Arr.join(classes, "\n")}\nexport type ${unionName} = ${Arr.join(variants, " | ")};`;
};

const buildAdapterCode = (
  style: C.OutcomeAdapterStyle,
  unionKind: C.OutcomeUnionKind,
  fnName: string,
  variants: ReadonlyArray<string>,
  tagField: string,
  opts?: {
    readonly missing?: string;
    readonly catchAll?: boolean;
    readonly noopVariant?: string;
    readonly genericErrorVariant?: string;
    readonly staleVariant?: string;
    readonly collapsePair?: readonly [string, string];
  }
): string => {
  const active = Arr.filter(variants, (v) => v !== opts?.missing);
  const all =
    opts?.staleVariant === undefined ? active : [...active, opts.staleVariant];
  const resultOf = (v: string, idx: number): string => {
    if (opts?.collapsePair !== undefined && v === opts.collapsePair[1]) {
      const targetIdx = variants.indexOf(opts.collapsePair[0]);
      return `"r_${String(targetIdx >= 0 ? targetIdx : 0)}"`;
    }
    return `"r_${String(idx)}"`;
  };
  const discExpr =
    unionKind === "literal-union" ? "input" : `input.${tagField}`;

  if (style === "switch") {
    const cases = Arr.map(all, (v, idx) => {
      if (v === opts?.noopVariant) return `    case "${v}": break;`;
      if (v === opts?.genericErrorVariant)
        return `    case "${v}": throw new Error("boom");`;
      return `    case "${v}": return ${resultOf(v, idx)};`;
    });
    if (opts?.catchAll) cases.push(`    default: return "fallback";`);
    return `export function ${fnName}(input: unknown) {\n  switch (${discExpr}) {\n${Arr.join(cases, "\n")}\n  }\n}`;
  }

  if (style === "if-chain") {
    const parts = Arr.map(all, (v, idx) => {
      let body = `{ return ${resultOf(v, idx)}; }`;
      if (v === opts?.noopVariant) body = `{ return undefined; }`;
      else if (v === opts?.genericErrorVariant)
        body = `{ throw new Error("boom"); }`;
      return `${idx === 0 ? "  if" : "  else if"} (${discExpr} === "${v}") ${body}`;
    });
    if (opts?.catchAll) parts.push(`  else { return "fallback"; }`);
    return `export function ${fnName}(input: unknown) {\n${Arr.join(parts, "\n")}\n}`;
  }

  if (style === "object-map") {
    const entries = Arr.map(all, (v, idx) => {
      let val = `() => ${resultOf(v, idx)}`;
      if (v === opts?.noopVariant) val = `() => {}`;
      else if (v === opts?.genericErrorVariant)
        val = `() => { throw new Error("boom"); }`;
      return `  ${v}: ${val},`;
    });
    return `export const ${fnName} = {\n${Arr.join(entries, "\n")}\n};`;
  }

  if (style === "effect-match") {
    const arms = Arr.map(all, (v, idx) => {
      let val = `() => ${resultOf(v, idx)}`;
      if (v === opts?.noopVariant) val = `() => undefined`;
      else if (v === opts?.genericErrorVariant)
        val = `() => { throw new Error("boom"); }`;
      return `    Match.tag("${v}", ${val}),`;
    });
    arms.push(
      opts?.catchAll
        ? `    Match.orElse(() => "fallback")`
        : `    Match.exhaustive`
    );
    return `import * as Match from "effect/Match";\nexport const ${fnName} = (input: unknown) =>\n  Match.value(input).pipe(\n${Arr.join(arms, "\n")}\n  );`;
  }

  const arms = Arr.map(all, (v, idx) => {
    let val = `() => ${resultOf(v, idx)}`;
    if (v === opts?.noopVariant) val = `() => Effect.void`;
    else if (v === opts?.genericErrorVariant)
      val = `() => Effect.fail(new Error("boom"))`;
    return `    Effect.catchTag("${v}", ${val}),`;
  });
  if (opts?.catchAll) arms.push(`    Effect.catchAll(() => "fallback")`);
  return `import * as Effect from "effect/Effect";\nexport const ${fnName} = (eff: unknown) =>\n  eff.pipe(\n${Arr.join(arms, "\n")}\n  );`;
};

const buildOutcomeFixture = (opts?: {
  readonly unionKind?: C.OutcomeUnionKind;
  readonly style?: C.OutcomeAdapterStyle;
  readonly tagField?: string;
}) => {
  const unionKind = opts?.unionKind ?? "tagged-union";
  const style = opts?.style ?? "switch";
  const tagField = opts?.tagField ?? "_tag";
  const variants = ["Alpha", "Beta", "Gamma"] as const;
  const unionCode = buildUnionCode(
    unionKind,
    "SampleOutcome",
    variants,
    tagField
  );
  const adapterCode = buildAdapterCode(
    style,
    unionKind,
    "handleOutcome",
    variants,
    tagField
  );
  const controls: ReadonlyArray<C.ResourceOutcomeControl> =
    style === "switch"
      ? [
          {
            id: "ctrl-missing",
            expectedCode: "outcome-missing-variant",
            file: "adapter.ts",
            find: `    case "Gamma": return "r_2";\n`,
            replace: "",
          },
          {
            id: "ctrl-catch-all",
            expectedCode: "outcome-catch-all",
            file: "adapter.ts",
            find: `    case "Gamma": return "r_2";`,
            replace: `    case "Gamma": return "r_2";\n    default: return "fallback";`,
          },
          {
            id: "ctrl-noop",
            expectedCode: "outcome-noop-or-generic-error",
            file: "adapter.ts",
            find: `    case "Beta": return "r_1";`,
            replace: `    case "Beta": throw new Error("boom");`,
          },
          {
            id: "ctrl-stale",
            expectedCode: "outcome-stale-variant",
            file: "adapter.ts",
            find: `    case "Gamma": return "r_2";`,
            replace: `    case "Gamma": return "r_2";\n    case "Legacy": return "r_9";`,
          },
          {
            id: "ctrl-collapsed",
            expectedCode: "outcome-collapsed-result",
            file: "adapter.ts",
            find: `    case "Beta": return "r_1";`,
            replace: `    case "Beta": return "r_0";`,
          },
        ]
      : [];

  const input: C.ResourceOutcomeInput = {
    schemaVersion: C.RESOURCE_OUTCOME_SCHEMA_VERSION,
    seamId: "sample-outcomes",
    outcomeRegistry: {
      unions: [
        {
          id: "sample",
          file: "types.ts",
          name: "SampleOutcome",
          kind: unionKind,
          ...(unionKind === "literal-union" ? {} : { tagField }),
        },
      ],
      adapters: [
        {
          id: "handle",
          unionId: "sample",
          file: "adapter.ts",
          fn: "handleOutcome",
          style,
          ...(unionKind === "literal-union" ? {} : { tagField }),
          distinctResults: true,
        },
      ],
    },
    ...(style === "switch"
      ? { controls }
      : { requiredRules: [], controls: [] }),
  };

  const sources: ReadonlyArray<C.ResourceOutcomeSource> = [
    { path: "types.ts", content: unionCode },
    { path: "adapter.ts", content: adapterCode },
  ];
  return { input, sources };
};

it.effect(
  "accepts generated resource registries across all source kinds and guard modes with retained exclusion and permutation-invariant digests",
  () =>
    Effect.gen(function* () {
      const kinds = [
        "table-factory",
        "const-array",
        "const-object",
        "enum",
      ] as const;
      const modes = [
        "throws",
        "returns-boolean",
        "returns-result",
        "effect",
      ] as const;

      const verdict = yield* exhaustive({
        axes: { kind: kinds, mode: modes },
        prop: ({ kind, mode }) =>
          Effect.sync(() => {
            const { input, sources } = buildFullResourceFixture({
              sourceKind: kind,
              guardMode: mode,
              retainAudit: true,
            });
            const v = C.evaluateResourceOutcomeSeamWithSources({
              input,
              sources,
            });
            assertValidVerdict(v);
            assert.isTrue(v.accepted, `${kind}/${mode}: ${JSON.stringify(v)}`);
            assert.deepStrictEqual(v.coveredByErasure, ["orders"]);
            assert.strictEqual(v.totals.coveredByErasure, 1);
            assert.strictEqual(v.totals.retainedResources, 1);
            assert.strictEqual(v.retainedResources[0]?.resourceId, "auditLogs");
            assert.include(
              v.retainedResources[0]?.reason ?? "",
              "compliance ledger"
            );
            assert.strictEqual(v.totals.resources, 2);
            assert.strictEqual(v.totals.controls, 11);

            const reversed = C.evaluateResourceOutcomeSeamWithSources({
              input: {
                ...input,
                resourceRegistry:
                  input.resourceRegistry === undefined
                    ? undefined
                    : {
                        ...input.resourceRegistry,
                        resources: Arr.reverse(
                          input.resourceRegistry.resources
                        ),
                      },
                controls: Arr.reverse(input.controls),
              },
              sources: Arr.reverse(sources),
            });
            assertValidVerdict(reversed);
            assert.strictEqual(reversed.inputDigest, v.inputDigest);
            assert.strictEqual(reversed.sourcesDigest, v.sourcesDigest);
            assert.strictEqual(reversed.verdictDigest, v.verdictDigest);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "matches an independent abstract model for generated resource programs across every single-fault mutation",
  () =>
    Effect.gen(function* () {
      const modes = [
        "throws",
        "returns-boolean",
        "returns-result",
        "effect",
      ] as const;
      const faults = [
        "clean",
        "unregistered",
        "missing-in-source",
        "unguarded",
        "guard-in-branch",
        "guard-after",
        "guard-ignored",
        "scope-mismatch",
        "constant-scope",
        "constant-alias",
        "bypass",
        "erasure-missing",
        "erasure-wrong-resource",
        "erasure-scope-mismatch",
      ] as const;

      const expectedCodeFor = (
        fault: (typeof faults)[number]
      ): string | null => {
        switch (fault) {
          case "clean":
            return null;
          case "unregistered":
            return "resource-unregistered";
          case "missing-in-source":
            return "resource-missing-in-source";
          case "unguarded":
          case "guard-in-branch":
            return "resource-unguarded-access";
          case "guard-after":
            return "resource-guard-after-access";
          case "guard-ignored":
            return "resource-guard-result-ignored";
          case "scope-mismatch":
            return "resource-guard-scope-mismatch";
          case "constant-scope":
          case "constant-alias":
            return "resource-constant-scope";
          case "bypass":
            return "resource-bypass-access";
          case "erasure-missing":
            return "resource-erasure-missing";
          case "erasure-wrong-resource":
            return "resource-erasure-wrong-resource";
          case "erasure-scope-mismatch":
            return "resource-erasure-scope-mismatch";
        }
      };

      const verdict = yield* checkTape({
        seed: 0x665_a001,
        runs: 80,
        gen: (t) => ({
          modeIdx: t.int(0, modes.length - 1),
          faultIdx: t.int(0, faults.length - 1),
          resourceIdx: t.int(0, 1),
          scopeIdx: t.int(0, 1),
        }),
        prop: ({ modeIdx, faultIdx, resourceIdx, scopeIdx }) =>
          Effect.sync(() => {
            const mode = modes[modeIdx] ?? "throws";
            const fault = faults[faultIdx] ?? "clean";
            const resourceName = resourceIdx === 0 ? "orders" : "profiles";
            const scopeParam = scopeIdx === 0 ? "customerId" : "tenantId";
            const guardFn = "requireScope";
            const g = buildGuardStatement(mode, guardFn, scopeParam);
            const fnPrefix =
              mode === "effect" ? "export function* " : "export function ";

            let schemaCode = `export const ${resourceName} = pgTable("${resourceName}", {});`;
            let storeCode = buildResourceStoreCode({
              resourceName,
              scopeParam,
              guardFn,
              guardMode: mode,
              erasureFn: "eraseScope",
            });

            if (fault === "unregistered") {
              schemaCode += `\nexport const orphan = pgTable("orphan", {});`;
            } else if (fault === "missing-in-source") {
              schemaCode = `export const EMPTY = 1;`;
            } else if (fault === "unguarded") {
              storeCode = Str.replace(
                `  ${g}\n  return db.select(${resourceName}, ${scopeParam});`,
                `  return db.select(${resourceName}, ${scopeParam});`
              )(storeCode);
            } else if (fault === "guard-in-branch") {
              storeCode = Str.replace(
                `  ${g}\n  return db.select(${resourceName}, ${scopeParam});`,
                `  if (flag) {\n    ${g}\n  }\n  return db.select(${resourceName}, ${scopeParam});`
              )(storeCode);
            } else if (fault === "guard-after") {
              storeCode = Str.replace(
                `  ${g}\n  return db.select(${resourceName}, ${scopeParam});`,
                `  const row = db.select(${resourceName}, ${scopeParam});\n  ${g}\n  return row;`
              )(storeCode);
            } else if (fault === "guard-ignored") {
              let bad = `  ${guardFn}(${scopeParam});`;
              if (mode === "throws")
                bad = `  try { ${guardFn}(${scopeParam}); } catch {}`;
              else if (mode === "returns-boolean")
                bad = `  const ok = ${guardFn}(${scopeParam});`;
              else if (mode === "returns-result")
                bad = `  const check = ${guardFn}(${scopeParam});`;
              storeCode = Str.replace(`  ${g}`, bad)(storeCode);
            } else if (fault === "scope-mismatch") {
              storeCode = Str.replace(
                `  ${g}`,
                `  ${buildGuardStatement(mode, guardFn, "otherScope")}`
              )(storeCode);
            } else if (fault === "constant-scope") {
              storeCode = Str.replace(
                `  ${g}\n  return db.select(${resourceName}, ${scopeParam});`,
                `  ${buildGuardStatement(mode, guardFn, `"fixed"`)}\n  return db.select(${resourceName}, "fixed");`
              )(storeCode);
            } else if (fault === "constant-alias") {
              storeCode = Str.replace(
                `  ${g}\n  return db.select(${resourceName}, ${scopeParam});`,
                `  const fixed = "all";\n  ${buildGuardStatement(mode, guardFn, "fixed")}\n  return db.select(${resourceName}, fixed);`
              )(storeCode);
            } else if (fault === "bypass") {
              storeCode += `\n${fnPrefix}bypass(${scopeParam}: string) {\n  return db.select(${resourceName}, ${scopeParam});\n}`;
            } else if (fault === "erasure-missing") {
              storeCode = Str.replace(
                `  db.delete(${resourceName}, ${scopeParam});`,
                `  return;`
              )(storeCode);
            } else if (fault === "erasure-wrong-resource") {
              storeCode = Str.replace(
                `  db.delete(${resourceName}, ${scopeParam});`,
                `  db.delete(otherTable, ${scopeParam});`
              )(storeCode);
            } else if (fault === "erasure-scope-mismatch") {
              storeCode = Str.replace(
                `  db.delete(${resourceName}, ${scopeParam});`,
                `  db.delete(${resourceName}, wrongScope);`
              )(storeCode);
            }

            const v = C.evaluateResourceOutcomeSeamWithSources({
              input: {
                schemaVersion: C.RESOURCE_OUTCOME_SCHEMA_VERSION,
                seamId: "model-resource",
                resourceRegistry: {
                  resourceSource: {
                    path: "schema.ts",
                    kind: "table-factory",
                  },
                  scanFiles: ["store.ts"],
                  resources: [
                    {
                      id: resourceName,
                      scope: scopeParam,
                      readFunctions: [
                        { file: "store.ts", fn: "readRecord", scopeParam },
                      ],
                      writeFunctions: [
                        { file: "store.ts", fn: "writeRecord", scopeParam },
                      ],
                      guard: { fn: guardFn, mode },
                      erasure: {
                        kind: "routine",
                        file: "store.ts",
                        fn: "eraseScope",
                        scopeParam,
                      },
                    },
                  ],
                },
                requiredRules: [],
                controls: [],
              },
              sources: [
                { path: "schema.ts", content: schemaCode },
                { path: "store.ts", content: storeCode },
              ],
            });
            assertValidVerdict(v);
            const expected = expectedCodeFor(fault);
            if (expected === null) {
              assert.isTrue(
                v.accepted,
                `${mode}/${fault}: ${JSON.stringify(v)}`
              );
            } else {
              assert.deepStrictEqual(
                uniqueSortedCodes(v),
                [expected],
                `${mode}/${fault}: ${JSON.stringify(v)}`
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "matches an independent abstract model for generated outcome unions and adapters across every style and mutation",
  () =>
    Effect.gen(function* () {
      const unionKinds = [
        "literal-union",
        "tagged-union",
        "effect-schema-union",
        "tagged-error-union",
      ] as const;
      const styles = [
        "switch",
        "if-chain",
        "object-map",
        "effect-match",
        "effect-catch-tag",
      ] as const;
      const mutations = [
        "clean",
        "missing",
        "catch-all",
        "noop",
        "generic-error",
        "stale",
        "collapsed",
      ] as const;

      const expectedCodeFor = (
        m: (typeof mutations)[number]
      ): string | null => {
        switch (m) {
          case "clean":
            return null;
          case "missing":
            return "outcome-missing-variant";
          case "catch-all":
            return "outcome-catch-all";
          case "noop":
          case "generic-error":
            return "outcome-noop-or-generic-error";
          case "stale":
            return "outcome-stale-variant";
          case "collapsed":
            return "outcome-collapsed-result";
        }
      };

      const verdict = yield* checkTape({
        seed: 0x665_b002,
        runs: 100,
        gen: (t) => ({
          kindIdx: t.int(0, unionKinds.length - 1),
          styleIdx: t.int(0, styles.length - 1),
          mutIdx: t.int(0, mutations.length - 1),
          customTag: t.int(0, 1) === 1,
        }),
        prop: ({ kindIdx, styleIdx, mutIdx, customTag }) =>
          Effect.sync(() => {
            const kind = unionKinds[kindIdx] ?? "tagged-union";
            const style = styles[styleIdx] ?? "switch";
            const mut = mutations[mutIdx] ?? "clean";
            if (mut === "catch-all" && style === "object-map") return;
            const tagField =
              kind === "tagged-union" && customTag ? "kind" : "_tag";
            const variants = ["Accepted", "Pending", "Rejected"] as const;
            const unionCode = buildUnionCode(
              kind,
              "FlowOutcome",
              variants,
              tagField
            );
            const adapterCode = buildAdapterCode(
              style,
              kind,
              "mapOutcome",
              variants,
              tagField,
              {
                ...(mut === "missing" ? { missing: "Rejected" } : {}),
                ...(mut === "catch-all" ? { catchAll: true } : {}),
                ...(mut === "noop" ? { noopVariant: "Pending" } : {}),
                ...(mut === "generic-error"
                  ? { genericErrorVariant: "Rejected" }
                  : {}),
                ...(mut === "stale" ? { staleVariant: "Archived" } : {}),
                ...(mut === "collapsed"
                  ? { collapsePair: ["Accepted", "Pending"] as const }
                  : {}),
              }
            );
            const v = C.evaluateResourceOutcomeSeamWithSources({
              input: {
                schemaVersion: C.RESOURCE_OUTCOME_SCHEMA_VERSION,
                seamId: "model-outcome",
                outcomeRegistry: {
                  unions: [
                    {
                      id: "flow",
                      file: "types.ts",
                      name: "FlowOutcome",
                      kind,
                      ...(kind === "literal-union" ? {} : { tagField }),
                    },
                  ],
                  adapters: [
                    {
                      id: "map",
                      unionId: "flow",
                      file: "adapter.ts",
                      fn: "mapOutcome",
                      style,
                      ...(kind === "literal-union" ? {} : { tagField }),
                      distinctResults: true,
                    },
                  ],
                },
                requiredRules: [],
                controls: [],
              },
              sources: [
                { path: "types.ts", content: unionCode },
                { path: "adapter.ts", content: adapterCode },
              ],
            });
            assertValidVerdict(v);
            const expected = expectedCodeFor(mut);
            if (expected === null) {
              assert.isTrue(
                v.accepted,
                `${kind}/${style}/${mut}: ${JSON.stringify(v)}`
              );
            } else {
              assert.deepStrictEqual(
                uniqueSortedCodes(v),
                [expected],
                `${kind}/${style}/${mut}: ${JSON.stringify(v)}`
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const crossFile = C.evaluateResourceOutcomeSeamWithSources({
        input: {
          schemaVersion: C.RESOURCE_OUTCOME_SCHEMA_VERSION,
          seamId: "cross-file-outcome",
          outcomeRegistry: {
            unions: [
              {
                id: "flow",
                file: "reexport.ts",
                name: "FlowOutcome",
                kind: "tagged-union",
                tagField: "_tag",
              },
            ],
            adapters: [
              {
                id: "seq",
                unionId: "flow",
                file: "adapter.ts",
                fn: "mapSeq",
                style: "if-chain",
                tagField: "_tag",
                distinctResults: true,
              },
            ],
          },
          requiredRules: [],
          controls: [],
        },
        sources: [
          {
            path: "defs.ts",
            content: `export type FlowOutcome = { _tag: "Ok" } | { _tag: "Fail" };`,
          },
          {
            path: "reexport.ts",
            content: `import type { FlowOutcome } from "./defs";\nexport type { FlowOutcome };`,
          },
          {
            path: "adapter.ts",
            content: `export function mapSeq(x: { _tag: string }) {\n  if (x._tag === "Ok") return 1;\n  if (x._tag === "Fail") return 2;\n}`,
          },
        ],
      });
      assertValidVerdict(crossFile);
      assert.isTrue(crossFile.accepted, JSON.stringify(crossFile));
    })
);

it.effect(
  "refuses unfollowable constructs across computed names, unresolved imports, external callbacks, syntax errors, and dynamic eval",
  () =>
    Effect.gen(function* () {
      interface UnfollowableCase {
        readonly label: string;
        readonly input: C.ResourceOutcomeInput;
        readonly sources: ReadonlyArray<C.ResourceOutcomeSource>;
      }
      const cases: ReadonlyArray<UnfollowableCase> = [
        {
          label: "syntax-error",
          input: buildOutcomeFixture().input,
          sources: [
            { path: "types.ts", content: `export type SampleOutcome = ` },
            requireItem(buildOutcomeFixture().sources, 1, "adapter.ts"),
          ],
        },
        {
          label: "computed-switch-case",
          input: {
            ...buildOutcomeFixture().input,
            requiredRules: [],
            controls: [],
          },
          sources: [
            requireItem(buildOutcomeFixture().sources, 0, "types.ts"),
            {
              path: "adapter.ts",
              content: `export function handleOutcome(x: { _tag: string }, dyn: string) {\n  switch (x._tag) {\n    case dyn: return 1;\n    case "Beta": return 2;\n    case "Gamma": return 3;\n  }\n}`,
            },
          ],
        },
        {
          label: "computed-object-map-key",
          input: {
            ...buildOutcomeFixture({ style: "object-map" }).input,
            requiredRules: [],
            controls: [],
          },
          sources: [
            requireItem(
              buildOutcomeFixture({ style: "object-map" }).sources,
              0,
              "types.ts"
            ),
            {
              path: "adapter.ts",
              content: `export const handleOutcome = {\n  [dynKey]: () => "r_0",\n  Beta: () => "r_1",\n  Gamma: () => "r_2",\n};`,
            },
          ],
        },
        {
          label: "computed-table-factory",
          input: {
            ...buildFullResourceFixture().input,
            requiredRules: [],
            controls: [],
          },
          sources: [
            {
              path: "schema.ts",
              content: `export const orders = pgTable(getTableName(), {});`,
            },
            requireItem(buildFullResourceFixture().sources, 1, "store.ts"),
          ],
        },
        {
          label: "unresolved-import",
          input: {
            schemaVersion: C.RESOURCE_OUTCOME_SCHEMA_VERSION,
            seamId: "unresolved-imp",
            outcomeRegistry: {
              unions: [
                {
                  id: "ext",
                  file: "entry.ts",
                  name: "MissingType",
                  kind: "tagged-union",
                },
              ],
              adapters: [],
            },
            requiredRules: [],
            controls: [],
          },
          sources: [
            {
              path: "entry.ts",
              content: `import { MissingType } from "./absent";\nexport const x = 1;`,
            },
          ],
        },
        {
          label: "external-callback",
          input: {
            ...buildOutcomeFixture({ style: "object-map" }).input,
            requiredRules: [],
            controls: [],
          },
          sources: [
            requireItem(
              buildOutcomeFixture({ style: "object-map" }).sources,
              0,
              "types.ts"
            ),
            {
              path: "adapter.ts",
              content: `import { remoteHandler } from "./remote";\nexport const handleOutcome = {\n  Alpha: remoteHandler,\n  Beta: () => "r_1",\n  Gamma: () => "r_2",\n};`,
            },
          ],
        },
        {
          label: "dynamic-eval",
          input: {
            ...buildOutcomeFixture().input,
            requiredRules: [],
            controls: [],
          },
          sources: [
            requireItem(buildOutcomeFixture().sources, 0, "types.ts"),
            {
              path: "adapter.ts",
              content: `export function handleOutcome(x: { _tag: string }) {\n  eval("1+1");\n  switch (x._tag) {\n    case "Alpha": return "r_0";\n    case "Beta": return "r_1";\n    case "Gamma": return "r_2";\n  }\n}`,
            },
          ],
        },
        {
          label: "with-statement",
          input: {
            ...buildFullResourceFixture().input,
            requiredRules: [],
            controls: [],
          },
          sources: [
            requireItem(buildFullResourceFixture().sources, 0, "schema.ts"),
            {
              path: "store.ts",
              content: `export function readOrders(workspaceId: string) {\n  with (obj) {\n    assertWorkspaceScope(workspaceId);\n    return db.select(orders, workspaceId);\n  }\n}\nexport function writeOrders(workspaceId: string, row: unknown) {\n  assertWorkspaceScope(workspaceId);\n  return db.insert(orders, workspaceId, row);\n}\nexport function readInvoices(workspaceId: string) {\n  assertWorkspaceScope(workspaceId);\n  return db.select(invoices, workspaceId);\n}\nexport function writeInvoices(workspaceId: string, row: unknown) {\n  assertWorkspaceScope(workspaceId);\n  return db.insert(invoices, workspaceId, row);\n}\nexport function eraseWorkspace(workspaceId: string) {\n  db.delete(orders, workspaceId);\n  db.delete(invoices, workspaceId);\n}`,
            },
          ],
        },
      ];

      const verdict = yield* exhaustive({
        axes: { idx: [0, 1, 2, 3, 4, 5, 6, 7] as const },
        prop: ({ idx }) =>
          Effect.sync(() => {
            const c = requireItem(cases, idx, "unfollowable");
            const v = C.evaluateResourceOutcomeSeamWithSources({
              input: c.input,
              sources: c.sources,
            });
            assertValidVerdict(v);
            assert.isFalse(v.accepted, `${c.label}: ${JSON.stringify(v)}`);
            assert.include(
              codesOf(v),
              "unfollowable-construct",
              `${c.label}: ${JSON.stringify(v)}`
            );
            assert.isAbove(
              v.unchecked.length,
              0,
              `${c.label} should name unchecked target`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "refuses missing, duplicate, no-op, unnoticed, and wrong-rule planted controls while accepting isolated controls",
  () =>
    Effect.sync(() => {
      const ok = buildOutcomeFixture();
      const base = C.evaluateResourceOutcomeSeamWithSources(ok);
      assertValidVerdict(base);
      assert.isTrue(base.accepted, JSON.stringify(base));
      assert.strictEqual(base.totals.controls, 5);

      const missing = C.evaluateResourceOutcomeSeamWithSources({
        input: {
          ...ok.input,
          controls: ok.input.controls.slice(1),
        },
        sources: ok.sources,
      });
      assertValidVerdict(missing);
      assert.isFalse(missing.accepted);
      assert.include(codesOf(missing), "control-missing");

      const dupId = C.evaluateResourceOutcomeSeamWithSources({
        input: {
          ...ok.input,
          controls: [
            requireItem(ok.input.controls, 0, "c0"),
            {
              ...requireItem(ok.input.controls, 1, "c1"),
              id: requireItem(ok.input.controls, 0, "c0").id,
            },
            ...ok.input.controls.slice(2),
          ],
        },
        sources: ok.sources,
      });
      assertValidVerdict(dupId);
      assert.isFalse(dupId.accepted);
      assert.include(codesOf(dupId), "control-duplicate");

      const noopZero = C.evaluateResourceOutcomeSeamWithSources({
        input: {
          ...ok.input,
          controls: [
            {
              ...requireItem(ok.input.controls, 0, "c0"),
              find: "DOES_NOT_EXIST_ANYWHERE",
            },
            ...ok.input.controls.slice(1),
          ],
        },
        sources: ok.sources,
      });
      assertValidVerdict(noopZero);
      assert.isFalse(noopZero.accepted);
      assert.include(codesOf(noopZero), "control-noop");

      const noopAmbiguous = C.evaluateResourceOutcomeSeamWithSources({
        input: {
          ...ok.input,
          controls: [
            {
              ...requireItem(ok.input.controls, 0, "c0"),
              find: 'case "',
              replace: 'case "x',
            },
            ...ok.input.controls.slice(1),
          ],
        },
        sources: ok.sources,
      });
      assertValidVerdict(noopAmbiguous);
      assert.isFalse(noopAmbiguous.accepted);
      assert.include(codesOf(noopAmbiguous), "control-noop");
      assert.isTrue(
        Arr.some(
          noopAmbiguous.violations,
          (f) =>
            f.code === "control-noop" &&
            Str.includes("matched 3 times")(f.message)
        ),
        JSON.stringify(noopAmbiguous.violations)
      );

      const noopSame = C.evaluateResourceOutcomeSeamWithSources({
        input: {
          ...ok.input,
          controls: [
            {
              ...requireItem(ok.input.controls, 0, "c0"),
              replace: requireItem(ok.input.controls, 0, "c0").find,
            },
            ...ok.input.controls.slice(1),
          ],
        },
        sources: ok.sources,
      });
      assertValidVerdict(noopSame);
      assert.isFalse(noopSame.accepted);
      assert.include(codesOf(noopSame), "control-noop");
      assert.isTrue(
        Arr.some(
          noopSame.violations,
          (f) =>
            f.code === "control-noop" &&
            Str.includes("find equals replace")(f.message)
        ),
        JSON.stringify(noopSame.violations)
      );

      const unnoticed = C.evaluateResourceOutcomeSeamWithSources({
        input: {
          ...ok.input,
          controls: [
            {
              ...requireItem(ok.input.controls, 0, "c0"),
              replace: `    case "Gamma": return "r_2";\n    case "Gamma": return "r_2";\n`,
            },
            ...ok.input.controls.slice(1),
          ],
        },
        sources: ok.sources,
      });
      assertValidVerdict(unnoticed);
      assert.isFalse(unnoticed.accepted);
      assert.include(codesOf(unnoticed), "control-unnoticed");

      const wrongRule = C.evaluateResourceOutcomeSeamWithSources({
        input: {
          ...ok.input,
          controls: [
            {
              ...requireItem(ok.input.controls, 0, "c0"),
              expectedCode: "outcome-stale-variant",
            },
            ...ok.input.controls.slice(1),
          ],
        },
        sources: ok.sources,
      });
      assertValidVerdict(wrongRule);
      assert.isFalse(wrongRule.accepted);
      assert.include(codesOf(wrongRule), "control-wrong-rule");
    })
);

it.effect(
  "fails closed on empty declarations, zero checked items, unreadable sources, malformed JSON, excess fields, and prototype pollution",
  () =>
    Effect.sync(() => {
      const empty = C.evaluateResourceOutcomeSeamWithSources({
        input: {
          schemaVersion: C.RESOURCE_OUTCOME_SCHEMA_VERSION,
          seamId: "empty-seam",
          controls: [],
        },
        sources: [],
      });
      assertValidVerdict(empty);
      assert.isFalse(empty.accepted);
      assert.include(codesOf(empty), "empty-declaration");
      assert.isTrue(
        Arr.some(
          empty.violations,
          (f) =>
            f.code === "empty-declaration" &&
            Str.includes("Declaration must include")(f.message)
        ),
        JSON.stringify(empty.violations)
      );

      const missingSource = C.evaluateResourceOutcomeSeamWithSources({
        input: buildOutcomeFixture().input,
        sources: [{ path: "types.ts", content: null }],
      });
      assertValidVerdict(missingSource);
      assert.isFalse(missingSource.accepted);
      assert.include(codesOf(missingSource), "unresolved-source");
      assert.strictEqual(missingSource.totals.unchecked, 2);

      const badJson = C.evaluateResourceOutcomeSeamJsonWithSources({
        json: `{"schemaVersion":"resource-outcome-seam/1","seamId":"a","seamId":"b","controls":[]}`,
        sources: [],
      });
      assertValidVerdict(badJson);
      assert.isFalse(badJson.accepted);
      assert.include(codesOf(badJson), "invalid-input");

      const proto = {
        schemaVersion: C.RESOURCE_OUTCOME_SCHEMA_VERSION,
        seamId: "p",
        controls: [],
      };
      Object.defineProperty(proto, "__proto__", {
        value: { polluted: true },
        enumerable: true,
      });
      const protoRes = C.decodeResourceOutcomeInput(proto);
      assert.isTrue(Result.isFailure(protoRes));
      if (Result.isFailure(protoRes)) {
        assert.include(protoRes.failure.message, "prototype-pollution");
      }

      const excess = C.evaluateResourceOutcomeSeamWithSources({
        input: {
          ...buildOutcomeFixture().input,
          unexpectedField: true,
        },
        sources: buildOutcomeFixture().sources,
      });
      assertValidVerdict(excess);
      assert.isFalse(excess.accepted);
      assert.include(codesOf(excess), "invalid-input");

      const retainFix = buildFullResourceFixture({ retainAudit: true });
      const retainReg = retainFix.input.resourceRegistry;
      if (retainReg === undefined) throw new Error("missing resourceRegistry");
      const blankRetain = C.evaluateResourceOutcomeSeamWithSources({
        input: {
          ...retainFix.input,
          resourceRegistry: {
            ...retainReg,
            resources: [
              requireItem(retainReg.resources, 0, "r0"),
              {
                ...requireItem(retainReg.resources, 1, "r1"),
                erasure: { kind: "retained", reason: "   " },
              },
            ],
          },
        },
        sources: retainFix.sources,
      });
      assertValidVerdict(blankRetain);
      assert.isFalse(blankRetain.accepted);
      assert.include(codesOf(blankRetain), "invalid-input");

      const paths = C.resourceOutcomeSourcePaths(
        buildFullResourceFixture().input
      );
      assert.deepStrictEqual(paths, ["schema.ts", "store.ts"]);
      assert.isFalse(
        S.is(C.ResourceOutcomeVerdict)({
          ...C.refuseResourceOutcomeSeam("bad"),
          accepted: true,
        })
      );
    })
);
