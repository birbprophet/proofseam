import * as fs from "node:fs";
const { existsSync: ex, mkdirSync: mk, mkdtempSync: mt, readdirSync: rd } = fs;
const { readFileSync, rmSync, writeFileSync } = fs;
import { tmpdir } from "node:os";
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

import { afterEach, describe, expect, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";
import { parseSync } from "oxc-parser";

const ROOT = fileURLToPath(new URL("../", import.meta.url));

const DepRecord = Schema.optionalKey(
  Schema.Record(Schema.String, Schema.String)
);
const ManifestSchema = Schema.fromJsonString(
  Schema.Struct({
    name: Schema.String,
    dependencies: DepRecord,
    devDependencies: DepRecord,
    peerDependencies: DepRecord,
    optionalDependencies: DepRecord,
  })
);
interface WorkspaceEntry {
  readonly path: string;
  readonly name: string;
  readonly allowedInternalEdges: ReadonlyArray<string>;
}
const DERIVED_MAP: ReadonlyArray<WorkspaceEntry> = [
  {
    path: "packages/contract",
    name: "@proofseam/contract",
    allowedInternalEdges: [],
  },
  {
    path: "packages/verifier",
    name: "@proofseam/verifier",
    allowedInternalEdges: ["@proofseam/contract"],
  },
  {
    path: "packages/realize",
    name: "@proofseam/realize",
    allowedInternalEdges: ["@proofseam/contract"],
  },
  {
    path: "packages/witness",
    name: "@proofseam/witness",
    allowedInternalEdges: ["@proofseam/contract"],
  },
  {
    path: "packages/cli",
    name: "@proofseam/cli",
    allowedInternalEdges: [
      "@proofseam/contract",
      "@proofseam/witness",
      "@proofseam/realize",
      "@proofseam/verifier",
    ],
  },
];

const isRecord = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null;
const stringProp = (node: unknown, key: string): string | null => {
  if (!isRecord(node)) return null;
  const value = node[key];
  return typeof value === "string" ? value : null;
};
const identifierName = (node: unknown): string | null =>
  stringProp(node, "type") === "Identifier" ? stringProp(node, "name") : null;
const stringLiteral = (node: unknown): string | null =>
  stringProp(node, "type") === "Literal" ? stringProp(node, "value") : null;
const walkAst = (
  node: unknown,
  visit: (node: Record<string, unknown>) => void,
  parentType = ""
): void => {
  if (Arr.isArray(node)) {
    for (const child of node) walkAst(child, visit, parentType);
    return;
  }
  if (!isRecord(node)) return;
  visit(node);
  const type = stringProp(node, "type") ?? "";
  const literalKey =
    type === "Property" &&
    parentType === "ObjectExpression" &&
    node["computed"] !== true;
  for (const [key, value] of Rec.toEntries(node)) {
    if (!(literalKey && key === "key")) walkAst(value, visit, type);
  }
};
const walkTs = (dir: string): Array<string> => {
  if (!ex(dir)) return [];
  const out: Array<string> = [];
  for (const entry of rd(dir, { withFileTypes: true })) {
    if (entry.name === "node_modules" || entry.name === "dist") continue;
    const full = join(dir, entry.name);
    if (entry.isDirectory()) out.push(...walkTs(full));
    else if (entry.isFile() && /\.[cm]?[jt]sx?$/u.test(entry.name))
      out.push(full);
  }
  return out;
};
const isImportMeta = (node: unknown): boolean =>
  isRecord(node) &&
  stringProp(node, "type") === "MetaProperty" &&
  identifierName(node["meta"]) === "import" &&
  identifierName(node["property"]) === "meta";
const LOADER_NAMES = new Set(["createRequire", "getBuiltinModule", "require"]);
const SAFE_META = new Set(["dirname", "env", "filename", "main", "url"]);
const GLOBAL_OBJECTS = new Set(["globalThis", "module", "process", "self"]);
const scanAst = (program: unknown, isTest: boolean) => {
  let loaderEscape = false;
  let importEquals = false;
  let metaUses = 0;
  let safeMetaUses = 0;
  const typeSpecifiers: Array<string> = [];
  walkAst(program, (node) => {
    const name =
      identifierName(node) ?? stringLiteral(node) ?? stringProp(node, "cooked");
    if (name !== null && LOADER_NAMES.has(name)) loaderEscape = true;
    if (isImportMeta(node)) metaUses += 1;
    if (node["type"] === "MemberExpression" && node["computed"] !== true) {
      const prop = identifierName(node["property"]) ?? "";
      if (
        isImportMeta(node["object"]) &&
        (SAFE_META.has(prop) || (isTest && prop === "glob"))
      )
        safeMetaUses += 1;
    }
    if (
      node["type"] === "MemberExpression" &&
      node["computed"] === true &&
      GLOBAL_OBJECTS.has(identifierName(node["object"]) ?? "")
    )
      loaderEscape = true;
    if (node["type"] === "TSImportEqualsDeclaration") importEquals = true;
    if (
      node["type"] === "TSImportType" ||
      node["type"] === "TSExternalModuleReference"
    ) {
      const specifier = stringLiteral(node["source"] ?? node["expression"]);
      if (specifier !== null) typeSpecifiers.push(specifier);
    }
  });
  if (metaUses > safeMetaUses) loaderEscape = true;
  return { importEquals, loaderEscape, typeSpecifiers };
};
const isOutside = (base: string, target: string): boolean => {
  const rel = relative(base, target);
  return rel === ".." || Str.startsWith(`..${sep}`)(rel) || isAbsolute(rel);
};
const staticSpecifiers = (
  parsed: ReturnType<typeof parseSync>
): ReadonlyArray<string> => [
  ...Arr.map(parsed.module.staticImports, (imp) => imp.moduleRequest.value),
  ...Arr.flatMap(parsed.module.staticExports, (exp) =>
    Arr.flatMap(exp.entries, (entry) =>
      entry.moduleRequest === null ? [] : [entry.moduleRequest.value]
    )
  ),
];

const packageOfSpecifier = (specifier: string): string | null => {
  if (!Str.startsWith("@proofseam/")(specifier)) return null;
  const parts = Str.split("/")(specifier);
  return parts.length >= 2 ? `${parts[0]}/${parts[1]}` : null;
};

const proofDeps = (record: Record<string, string> | undefined) =>
  Arr.filter(Rec.keys(record ?? {}), (dep) =>
    Str.startsWith("@proofseam/")(dep)
  );
const collectViolations = (
  root: string,
  entries: ReadonlyArray<WorkspaceEntry>
) => {
  const violations: Array<string> = [];
  for (const entry of entries) {
    let manifest: typeof ManifestSchema.Type;
    try {
      manifest = Schema.decodeSync(ManifestSchema)(
        readFileSync(join(root, entry.path, "package.json"), "utf8")
      );
    } catch {
      violations.push(`unreadable manifest ${entry.path}`);
      continue;
    }
    if (manifest.name !== entry.name) {
      violations.push(
        `swapped name ${entry.path}: ${entry.name} != ${manifest.name}`
      );
      continue;
    }
    const allowed = entry.allowedInternalEdges;
    const runtime = proofDeps(manifest.dependencies);
    const declaredAll = new Set([
      ...runtime,
      ...proofDeps(manifest.devDependencies),
    ]);
    for (const dep of runtime)
      if (!Arr.contains(allowed, dep))
        violations.push(`${manifest.name} forbids dep ${dep}`);
    for (const field of ["peerDependencies", "optionalDependencies"] as const)
      for (const dep of proofDeps(manifest[field]))
        violations.push(`${manifest.name} forbids ${field} ${dep}`);
    const workspaceRoot = join(root, entry.path);
    for (const file of walkTs(workspaceRoot)) {
      const source = readFileSync(file, "utf8");
      const parsed = parseSync(file, source);
      const relFile = relative(root, file);
      const isTest = Arr.contains(Str.split(sep)(relFile), "test");
      const bad = (message: string) => {
        violations.push(`${relFile}: ${message}`);
      };
      if (parsed.errors.length > 0) bad("parse errors are forbidden");
      if (parsed.module.dynamicImports.length > 0)
        bad("dynamic import() is forbidden");
      const ast = scanAst(parsed.program, isTest);
      if (ast.importEquals) bad("import-require is forbidden");
      if (ast.loaderEscape) bad("module loader escape is forbidden");
      const specifiers = new Set([
        ...staticSpecifiers(parsed),
        ...ast.typeSpecifiers,
      ]);
      for (const specifier of specifiers) {
        if (
          specifier === "module" ||
          specifier === "node:module" ||
          Str.startsWith("#")(specifier) ||
          Str.startsWith("file:")(specifier) ||
          isAbsolute(specifier) ||
          /^[a-zA-Z]:[\\/]/u.test(specifier) ||
          Str.startsWith("\\\\")(specifier)
        ) {
          bad(`unsafe specifier ${specifier}`);
          continue;
        }
        if (Str.startsWith(".")(specifier)) {
          const resolved = resolve(dirname(file), specifier);
          if (isOutside(workspaceRoot, resolved))
            bad(`escapes workspace ${specifier}`);
        }
        const pkg = packageOfSpecifier(specifier);
        if (pkg === null || pkg === manifest.name) continue;
        if (!declaredAll.has(pkg)) bad(`undeclared import ${pkg}`);
        if (!isTest && !Arr.contains(allowed, pkg))
          bad(`Axiom 1 violation ${manifest.name} -> ${pkg}`);
        if (!isTest && !runtime.includes(pkg))
          bad(`runtime ${pkg} not in dependencies`);
      }
    }
  }
  return violations;
};

const fixtureRoots: Array<string> = [];
afterEach(() => {
  for (const root of fixtureRoots)
    rmSync(root, { recursive: true, force: true });
  fixtureRoots.length = 0;
});
type FixtureManifest = typeof ManifestSchema.Type;
const CW = "workspace:*";
const C = "@proofseam/contract";
const V = "@proofseam/verifier";
const W = "@proofseam/witness";
const wf = (root: string, rel: string, text: string) =>
  writeFileSync(join(root, rel), text);
const imp = (name: string) => `import "${name}";\n`;
const makeFixture = (): string => {
  const root = mt(join(tmpdir(), "ps86-axiom-"));
  fixtureRoots.push(root);
  const rootPkg =
    '{"name":"proofseam","workspaces":{"packages":["packages/*"]}}';
  wf(root, "package.json", rootPkg);
  for (const entry of DERIVED_MAP) {
    mk(join(root, entry.path, "src"), { recursive: true });
    mk(join(root, entry.path, "test"), { recursive: true });
    const dependencies: Record<string, string> = {};
    for (const d of entry.allowedInternalEdges) dependencies[d] = CW;
    const manifest = { name: entry.name, dependencies, devDependencies: {} };
    wf(root, `${entry.path}/package.json`, JSON.stringify(manifest));
    wf(root, `${entry.path}/src/index.ts`, "export {};\n");
  }
  return root;
};
const setWitness = (root: string, overrides: Partial<FixtureManifest>) => {
  const manifest = {
    name: W,
    dependencies: { [C]: CW },
    devDependencies: {},
    ...overrides,
  };
  wf(root, "packages/witness/package.json", JSON.stringify(manifest));
};
const checkErrors = (root: string, sub: string) =>
  expect(Arr.join(collectViolations(root, DERIVED_MAP), "\n")).toContain(sub);
describe("MIT Axiomatic Design Axiom 1 boundary checks", () => {
  it("lists every workspace directory under packages/", () => {
    const actualDirs = Arr.sort(
      Arr.map(
        Arr.filter(
          rd(join(ROOT, "packages"), { withFileTypes: true }),
          (entry) => entry.isDirectory()
        ),
        (entry) => `packages/${entry.name}`
      ),
      Order.String
    );
    const mappedDirs = Arr.sort(
      Arr.map(DERIVED_MAP, (entry) => entry.path),
      Order.String
    );
    expect(actualDirs).toStrictEqual(mappedDirs);
  });
  it("enforces the exact lower-triangular matrix", () => {
    expect(DERIVED_MAP.length).toBeGreaterThan(0);
    expect(collectViolations(ROOT, DERIVED_MAP)).toStrictEqual([]);
    const okRoot = makeFixture();
    setWitness(okRoot, { devDependencies: { [V]: CW } });
    wf(okRoot, "packages/witness/src/index.ts", imp(C));
    wf(okRoot, "packages/witness/test/witness.test.ts", imp(V));
    expect(collectViolations(okRoot, DERIVED_MAP)).toStrictEqual([]);
  });
  it("fails on dev-only, forbidden, peer and optional deps", () => {
    const fields = ["peerDependencies", "optionalDependencies"] as const;
    const extra = Arr.map(
      fields,
      (f): [Partial<FixtureManifest>, string, string] => [
        { [f]: { [V]: CW } },
        "export {};\n",
        `forbids ${f} ${V}`,
      ]
    );
    const cases: Array<[Partial<FixtureManifest>, string, string]> = [
      [
        { dependencies: {}, devDependencies: { [C]: CW } },
        imp(C),
        "not in dependencies",
      ],
      [
        { dependencies: { [C]: CW, [V]: CW } },
        imp(V),
        `Axiom 1 violation ${W}`,
      ],
      ...extra,
    ];
    for (const [manifest, source, expected] of cases) {
      const root = makeFixture();
      setWitness(root, manifest);
      wf(root, "packages/witness/src/index.ts", source);
      checkErrors(root, expected);
    }
  });
});
