const BASE_TOML = `[[resource-registry]]
name = "tenant_seams"
scope_key = "tenantId"

[[resource-registry.resources]]
id = "orders_table"
kind = "table"
resource_name = "orders"
read_files = ["src/orders-read.ts"]
write_files = ["src/orders-write.ts"]
erasure_files = ["src/orders-erase.ts"]
guard_symbols = ["assertTenant"]

[[resource-registry.outcome_unions]]
name = "OrderOutcome"
definition_file = "src/order-outcome.ts"
discriminant = "_tag"
variants = ["Accepted", "Rejected", "Conflict"]
adapter_files = ["src/order-adapter.ts"]
`;

const CLEAN_READ = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  assertTenant(tenantId);
  return db.query("orders", tenantId);
}
`;

const CLEAN_WRITE = `export function saveOrder(tenantId: string, db: { insert: (t: string, k: string) => unknown }) {
  assertTenant(tenantId);
  return db.insert("orders", tenantId);
}
`;

const CLEAN_ERASE = `export function eraseTenant(tenantId: string, db: { deleteWhere: (t: string, k: string) => unknown }) {
  assertTenant(tenantId);
  return db.deleteWhere("orders", tenantId);
}
`;

const CLEAN_UNION = `export type OrderOutcome =
  | { readonly _tag: "Accepted"; readonly id: string }
  | { readonly _tag: "Rejected"; readonly reason: string }
  | { readonly _tag: "Conflict" };
`;

const CLEAN_ADAPTER = `export function toHttpStatus(o: { readonly _tag: string }): number {
  switch (o._tag) {
    case "Accepted":
      return 200;
    case "Rejected":
      return 400;
    case "Conflict":
      return 409;
    default:
      return 500;
  }
}
`;

export const RESOURCE_REGISTRY_CASES = [
  { id: "clean", expectedCode: undefined },
  { id: "unguarded-read", expectedCode: "unguarded-resource-read" },
  {
    id: "unguarded-read-no-guards",
    expectedCode: "unguarded-resource-read",
  },
  { id: "unused-guard-ref", expectedCode: "unguarded-resource-read" },
  {
    id: "unused-guard-ref-scoped",
    expectedCode: "unguarded-resource-read",
  },
  { id: "guard-wrong-arg", expectedCode: "unguarded-resource-read" },
  { id: "guard-after-read", expectedCode: "unguarded-resource-read" },
  { id: "conditional-guard", expectedCode: "unguarded-resource-read" },
  {
    id: "optional-guard-call",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "optional-receiver-guard-call",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "optional-call-arg-guard",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "optional-computed-key-guard",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "do-while-post-guard",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "do-while-continue-bypass",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "var-destructure-default-read",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "var-destructure-default-guard",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "for-of-destructure-default-read",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "for-of-destructure-default-guard",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "assign-destructure-default-read",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "assign-destructure-default-guard",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "catch-destructure-default-read",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "catch-destructure-default-guard",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "param-default-read",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "param-default-guard",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "arrow-param-default-read",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "method-param-default-read",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "closure-param-default-read",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "closure-param-default-guard",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "top-level-unguarded-with-helper",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "switch-case-test-fallthrough-guard",
    expectedCode: "unguarded-resource-read",
  },
  {
    id: "missing-guard-write",
    expectedCode: "unguarded-resource-write",
  },
  { id: "empty-erasure", expectedCode: "missing-resource-erasure" },
  {
    id: "erasure-no-delete",
    expectedCode: "uncovered-resource-erasure",
  },
  { id: "union-drift", expectedCode: "outcome-union-drift" },
  {
    id: "unhandled-variant",
    expectedCode: "unhandled-outcome-variant",
  },
  { id: "stale-variant", expectedCode: "stale-outcome-variant" },
] as const;

type ResourceRegistryCaseId = (typeof RESOURCE_REGISTRY_CASES)[number]["id"];

export const buildResourceRegistryScenario = (id: ResourceRegistryCaseId) => {
  let toml = BASE_TOML;
  let read = CLEAN_READ;
  let write = CLEAN_WRITE;
  let erase = CLEAN_ERASE;
  let union = CLEAN_UNION;
  let adapter = CLEAN_ADAPTER;

  if (id === "unguarded-read") {
    read = `export function listOrders(db: { query: (t: string) => unknown }) {
  assertTenant("global");
  return db.query("orders");
}
`;
  }
  if (id === "unguarded-read-no-guards") {
    toml = BASE_TOML.replace('guard_symbols = ["assertTenant"]\n', "");
    read = `export function listOrders(db: { query: (t: string) => unknown }) {
  return db.query("orders");
}
`;
  }
  if (id === "unused-guard-ref") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string) => unknown }) {
  void assertTenant;
  return db.query("orders");
}
`;
  }
  if (id === "unused-guard-ref-scoped") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  const ref = assertTenant;
  void ref;
  return db.query("orders", tenantId);
}
`;
  }
  if (id === "guard-wrong-arg") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  assertTenant("global");
  return db.query("orders", tenantId);
}
`;
  }
  if (id === "guard-after-read") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  const rows = db.query("orders", tenantId);
  assertTenant(tenantId);
  return rows;
}
`;
  }
  if (id === "optional-guard-call") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  assertTenant?.(tenantId);
  return db.query("orders", tenantId);
}
`;
  }
  if (id === "optional-receiver-guard-call") {
    read = `export function listOrders(tenantId: string, ctx: { auth?: { assertTenant: (k: string) => void } } | undefined, db: { query: (t: string, k: string) => unknown }) {
  ctx?.auth?.assertTenant(tenantId);
  return db.query("orders", tenantId);
}
`;
  }
  if (id === "optional-call-arg-guard") {
    read = `export function listOrders(tenantId: string, ctx: { run: (v: unknown) => unknown } | undefined, db: { query: (t: string, k: string) => unknown }) {
  ctx?.run(assertTenant(tenantId));
  return db.query("orders", tenantId);
}
`;
  }
  if (id === "optional-computed-key-guard") {
    read = `export function listOrders(tenantId: string, ctx: Record<string, unknown> | undefined, db: { query: (t: string, k: string) => unknown }) {
  void ctx?.[assertTenant(tenantId)];
  return db.query("orders", tenantId);
}
`;
  }
  if (id === "do-while-post-guard") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  do {
    db.query("orders", tenantId);
  } while (assertTenant(tenantId));
}
`;
  }
  if (id === "do-while-continue-bypass") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, skip: boolean) {
  do {
    if (skip) continue;
    assertTenant(tenantId);
  } while (db.query("orders", tenantId));
}
`;
  }
  if (id === "var-destructure-default-read") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, input: { x?: unknown }) {
  const { x = db.query("orders", tenantId) } = input;
  assertTenant(tenantId);
  return [x, db.query("orders", tenantId)];
}
`;
  }
  if (id === "var-destructure-default-guard") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, input: { x?: unknown }) {
  const { x = assertTenant(tenantId) } = input;
  void x;
  return db.query("orders", tenantId);
}
`;
  }
  if (id === "for-of-destructure-default-read") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, items: ReadonlyArray<{ x?: unknown }>) {
  for (const { x = db.query("orders", tenantId) } of items) {
    assertTenant(tenantId);
    void [x, db.query("orders", tenantId)];
  }
}
`;
  }
  if (id === "for-of-destructure-default-guard") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, items: ReadonlyArray<{ x?: unknown }>) {
  for (const { x = assertTenant(tenantId) } of items) {
    void x;
    db.query("orders", tenantId);
  }
}
`;
  }
  if (id === "assign-destructure-default-read") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, input: { x?: unknown }) {
  let x: unknown;
  ({ x = db.query("orders", tenantId) } = input);
  assertTenant(tenantId);
  return [x, db.query("orders", tenantId)];
}
`;
  }
  if (id === "assign-destructure-default-guard") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, input: { x?: unknown }) {
  let x: unknown;
  ({ x = assertTenant(tenantId) } = input);
  void x;
  return db.query("orders", tenantId);
}
`;
  }
  if (id === "catch-destructure-default-read") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, run: () => void) {
  try {
    run();
  } catch ({ msg = db.query("orders", tenantId) }: any) {
    assertTenant(tenantId);
    return [msg, db.query("orders", tenantId)];
  }
  return undefined;
}
`;
  }
  if (id === "catch-destructure-default-guard") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, run: () => void) {
  try {
    run();
  } catch ({ msg = assertTenant(tenantId) }: any) {
    void msg;
    return db.query("orders", tenantId);
  }
  return undefined;
}
`;
  }
  if (id === "param-default-read") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, x = db.query("orders", tenantId)) {
  assertTenant(tenantId);
  return [x, db.query("orders", tenantId)];
}
`;
  }
  if (id === "param-default-guard") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, x = assertTenant(tenantId)) {
  void x;
  return db.query("orders", tenantId);
}
`;
  }
  if (id === "arrow-param-default-read") {
    read = `export const listOrders = (tenantId: string, db: { query: (t: string, k: string) => unknown }, x = db.query("orders", tenantId)) => {
  assertTenant(tenantId);
  return [x, db.query("orders", tenantId)];
};
`;
  }
  if (id === "method-param-default-read") {
    read = `export class OrdersRepo {
  listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, x = db.query("orders", tenantId)) {
    assertTenant(tenantId);
    return [x, db.query("orders", tenantId)];
  }
}
`;
  }
  if (id === "closure-param-default-read") {
    read = `export function outer(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  const read = (x = db.query("orders", tenantId)) => {
    assertTenant(tenantId);
    return [x, db.query("orders", tenantId)];
  };
  assertTenant(tenantId);
  return read();
}
`;
  }
  if (id === "closure-param-default-guard") {
    read = `export function outer(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  const read = (x = assertTenant(tenantId)) => {
    void x;
    return db.query("orders", tenantId);
  };
  return read(1);
}
`;
  }
  if (id === "top-level-unguarded-with-helper") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }) {
  assertTenant(tenantId);
  return db.query("orders", tenantId);
}
db.query("orders", tenantId);
`;
  }
  if (id === "switch-case-test-fallthrough-guard") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, tag: unknown) {
  switch (tag) {
    case 0:
    case assertTenant(tenantId):
      return db.query("orders", tenantId);
    default:
      return undefined;
  }
}
`;
  }
  if (id === "conditional-guard") {
    read = `export function listOrders(tenantId: string, db: { query: (t: string, k: string) => unknown }, ok: boolean) {
  if (ok) {
    assertTenant(tenantId);
  }
  return db.query("orders", tenantId);
}
`;
  }
  if (id === "missing-guard-write") {
    write = `export function saveOrder(tenantId: string, db: { insert: (t: string, k: string) => unknown }) {
  return db.insert("orders", tenantId);
}
`;
  }
  if (id === "empty-erasure") {
    toml = BASE_TOML.replace(
      'erasure_files = ["src/orders-erase.ts"]',
      "erasure_files = []"
    );
  }
  if (id === "erasure-no-delete") {
    erase = `export function eraseTenant(tenantId: string, db: { select: (t: string, k: string) => unknown }) {
  assertTenant(tenantId);
  return db.select("orders", tenantId);
}
`;
  }
  if (id === "union-drift") {
    union = `export type OrderOutcome =
  | { readonly _tag: "Accepted"; readonly id: string }
  | { readonly _tag: "Rejected"; readonly reason: string }
  | { readonly _tag: "Conflict" }
  | { readonly _tag: "TimedOut" };
`;
  }
  if (id === "unhandled-variant") {
    adapter = CLEAN_ADAPTER.replace(
      '    case "Conflict":\n      return 409;\n',
      ""
    );
  }
  if (id === "stale-variant") {
    adapter = CLEAN_ADAPTER.replace(
      "    default:",
      '    case "Ghost":\n      return 418;\n    default:'
    );
  }

  return {
    toml,
    sources: [
      { path: "src/orders-read.ts", content: read },
      { path: "src/orders-write.ts", content: write },
      { path: "src/orders-erase.ts", content: erase },
      { path: "src/order-outcome.ts", content: union },
      { path: "src/order-adapter.ts", content: adapter },
    ],
  };
};
