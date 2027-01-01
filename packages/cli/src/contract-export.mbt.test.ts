import * as fs from "node:fs";
import * as path from "node:path";

import { parse } from "@babel/parser";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Core from "@proofseam/core/contract";
import * as Realize from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import * as Public from "./contract.ts";

const CLI_DIR = path.dirname(import.meta.dirname);
const CORE_BARREL = path.join(CLI_DIR, "../core/src/contract/index.ts");
const PUBLIC_BARREL = path.join(import.meta.dirname, "contract.ts");
const WASM_HELPERS = {
  checkWasmAbi: Realize.checkWasmAbi,
  formatWasmAbiFindings: Realize.formatWasmAbiFindings,
  inspectWasmInterface: Realize.inspectWasmInterface,
};

const LOCAL_SUB_BARREL = /^\.\/[a-z0-9][a-z0-9-]*\.ts$/u;
const CORE_CONTRACT_SPECIFIER = "@proofseam/core/contract";

const resolveStarSource = (file: string, specifier: string): string => {
  if (specifier === CORE_CONTRACT_SPECIFIER) return CORE_BARREL;
  assert.isTrue(LOCAL_SUB_BARREL.test(specifier), `${file}: ${specifier}`);
  return path.join(path.dirname(file), specifier);
};

const exportsOf = (
  file: string,
  visited: ReadonlySet<string> = new Set([file])
): ReadonlyMap<string, "type" | "value"> => {
  const names = new Map<string, "type" | "value">();
  const { program } = parse(fs.readFileSync(file, "utf8"), {
    sourceType: "module",
    plugins: ["typescript"],
  });
  for (const node of program.body) {
    if (node.type === "ExportAllDeclaration") {
      const childFile = resolveStarSource(file, node.source.value);
      assert.isFalse(visited.has(childFile), childFile);
      const nextVisited = new Set(visited);
      nextVisited.add(childFile);
      for (const [name, kind] of exportsOf(childFile, nextVisited)) {
        assert.isFalse(names.has(name), name);
        names.set(name, kind);
      }
      continue;
    }
    assert.strictEqual(node.type, "ExportNamedDeclaration", file);
    if (node.type !== "ExportNamedDeclaration") continue;
    assert.isNotNull(node.source, file);
    for (const specifier of node.specifiers) {
      assert.strictEqual(specifier.type, "ExportSpecifier");
      if (specifier.type !== "ExportSpecifier") continue;
      const { exported } = specifier;
      const name =
        exported.type === "Identifier" ? exported.name : exported.value;
      assert.isFalse(names.has(name), name);
      names.set(
        name,
        node.exportKind === "type" || specifier.exportKind === "type"
          ? "type"
          : "value"
      );
    }
  }
  return names;
};

it.effect(
  "the public contract entry exports every core contract name and the WASM ABI helpers",
  () =>
    Effect.gen(function* () {
      const core = exportsOf(CORE_BARREL);
      const listed = exportsOf(PUBLIC_BARREL);
      const runtime = new Map<string, unknown>(Rec.toEntries(Public));
      const wanted = new Map<string, unknown>([
        ...Rec.toEntries(Core),
        ...Rec.toEntries(WASM_HELPERS),
      ]);
      assert.isAbove(core.size, 0);
      const names = Arr.dedupe([
        ...core.keys(),
        ...listed.keys(),
        ...runtime.keys(),
        ...wanted.keys(),
      ]);
      const verdict = yield* exhaustive({
        axes: { name: names },
        prop: ({ name }) =>
          Effect.sync(() => {
            const helper = name === "WasmInterface" ? "type" : "value";
            assert.strictEqual(
              listed.get(name),
              core.get(name) ?? helper,
              `${name} must be exported by packages/cli/src/contract.ts`
            );
            assert.strictEqual(runtime.has(name), wanted.has(name), name);
            assert.strictEqual(
              runtime.has(name),
              listed.get(name) === "value",
              name
            );
            assert.strictEqual(runtime.get(name), wanted.get(name), name);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

const Manifest = S.Struct({
  exports: S.Record(S.String, S.Struct({ types: S.String, default: S.String })),
  dependencies: S.Record(S.String, S.String),
});

it.effect("every public subpath is packed from a source entry of its own", () =>
  Effect.gen(function* () {
    const manifest = yield* S.decodeEffect(S.fromJsonString(Manifest))(
      fs.readFileSync(path.join(CLI_DIR, "package.json"), "utf8")
    );
    const config = fs.readFileSync(
      path.join(CLI_DIR, "vite.config.ts"),
      "utf8"
    );
    assert.property(manifest.exports, "./contract");
    assert.notProperty(manifest.dependencies, "@proofseam/core");
    const verdict = yield* exhaustive({
      axes: { subpath: Rec.keys(manifest.exports) },
      prop: ({ subpath }) =>
        Effect.sync(() => {
          const stem = subpath === "." ? "index" : path.posix.basename(subpath);
          assert.deepStrictEqual(manifest.exports[subpath], {
            types: `./dist/${stem}.d.mts`,
            default: `./dist/${stem}.mjs`,
          });
          assert.include(config, `"src/${stem}.ts"`);
          assert.isTrue(fs.existsSync(path.join(CLI_DIR, `src/${stem}.ts`)));
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);
