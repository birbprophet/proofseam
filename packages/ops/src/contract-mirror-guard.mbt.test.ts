import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import {
  ALLOWED_EXTRA_EXPORTS,
  auditContractMirror,
  checkContractMirror,
  CLI_BARREL,
  CORE_BARREL,
  type ExportKind,
} from "./contract-mirror-guard/check.ts";

const ROOT = path.resolve(import.meta.dirname, "../../..");
const SCRIPT = "packages/ops/src/contract-mirror-guard.ts";

interface CliSpec {
  readonly name: string;
  readonly kind: ExportKind;
  readonly source: string;
  readonly local?: string;
}

const next = (s: { value: number }): number => {
  s.value = (Math.imul(s.value, 1664525) + 1013904223) >>> 0;
  return s.value;
};

const flip = (kind: ExportKind): ExportKind =>
  kind === "type" ? "value" : "type";

const renderCli = (specs: ReadonlyArray<CliSpec>): string => {
  const bySource = new Map<string, Array<string>>();
  for (const s of specs) {
    const body =
      s.local !== undefined && s.local !== s.name
        ? `${s.local} as ${s.name}`
        : s.name;
    const item = s.kind === "type" ? `type ${body}` : body;
    const list = bySource.get(s.source) ?? [];
    list.push(item);
    bySource.set(s.source, list);
  }
  return Arr.join(
    Arr.map(
      [...bySource.entries()],
      ([src, items]) => `export { ${Arr.join(items, ", ")} } from "${src}";\n`
    ),
    ""
  );
};

const helpers: ReadonlyArray<CliSpec> = Arr.map(
  [...ALLOWED_EXTRA_EXPORTS.entries()],
  ([name, meta]) => ({ name, kind: meta.kind, source: meta.source })
);

const replaceAt = <A>(
  items: ReadonlyArray<A>,
  index: number,
  fn: (item: A) => A
): ReadonlyArray<A> =>
  Arr.map(items, (item, i) => (i === index ? fn(item) : item));

const mirrorFaults = (seed: number) => {
  const s = { value: seed };
  const mods = ["./alpha.ts", "./beta.ts", "./gamma.ts"];
  const entries = Arr.makeBy(4 + (next(s) % 4), (i) => {
    const kind: ExportKind = i % 2 === 0 ? "value" : "type";
    const mod = mods[next(s) % mods.length] ?? "./alpha.ts";
    return {
      name: `sym_${String(seed)}_${String(i)}`,
      kind,
      mod,
      stmtType: kind === "type" && next(s) % 2 === 0,
    };
  });
  const coreSource = Arr.join(
    Arr.map(entries, (e) =>
      e.stmtType
        ? `export type { ${e.name} } from "${e.mod}";\n`
        : `export { ${e.kind === "type" ? `type ${e.name}` : e.name} } from "${e.mod}";\n`
    ),
    ""
  );
  const base: ReadonlyArray<CliSpec> = Arr.map(entries, (e) => ({
    name: e.name,
    kind: e.kind,
    source: "@proofseam/core/contract",
  }));
  const [first, second] = entries;
  const kindIdx = seed % base.length;
  const helperIdx = seed % helpers.length;
  const kindTarget = base[kindIdx];
  const helperTarget = helpers[helperIdx];
  assert.isDefined(first);
  assert.isDefined(second);
  assert.isDefined(kindTarget);
  assert.isDefined(helperTarget);
  const extra = `extra_${String(seed)}`;
  const renamed = `${first.name}_renamed`;
  const alias = `${first.name}_alias`;

  const table: ReadonlyArray<
    readonly [
      string,
      ReadonlyArray<CliSpec>,
      boolean,
      ReadonlyArray<ReadonlyArray<string>>,
    ]
  > = [
    ["clean", base, true, []],
    ["withHelpers", [...base, ...helpers], true, []],
    [
      "missing",
      Arr.drop(base, 1),
      false,
      [["missing", first.name, CLI_BARREL]],
    ],
    [
      "extra",
      [
        ...base,
        {
          name: extra,
          kind: seed % 2 === 0 ? "type" : "value",
          source: "@proofseam/core/contract",
        },
      ],
      false,
      [["extra", extra, CLI_BARREL]],
    ],
    [
      "wrongKind",
      replaceAt(base, kindIdx, (e) => ({ ...e, kind: flip(e.kind) })),
      false,
      [["wrong export kind", kindTarget.name, CLI_BARREL]],
    ],
    [
      "renamed",
      replaceAt(base, 0, (e) => ({ ...e, name: renamed })),
      false,
      [
        ["missing", first.name, CLI_BARREL],
        ["extra", renamed, CLI_BARREL],
      ],
    ],
    [
      "aliasedSameName",
      replaceAt(base, 0, (e) => ({ ...e, local: second.name })),
      false,
      [["aliased re-export", second.name, first.name, CLI_BARREL]],
    ],
    [
      "aliasedNewName",
      replaceAt(base, 0, (e) => ({ ...e, name: alias, local: first.name })),
      false,
      [["aliased re-export", alias, CLI_BARREL]],
    ],
    [
      "helperWrongKind",
      [
        ...base,
        ...replaceAt(helpers, helperIdx, (h) => ({ ...h, kind: flip(h.kind) })),
      ],
      false,
      [["wrong export kind", helperTarget.name, CLI_BARREL]],
    ],
    [
      "coreWrongSource",
      replaceAt(base, 0, (e) => ({ ...e, source: "@proofseam/core/realize" })),
      false,
      [["unexpected re-export source", first.name, CLI_BARREL]],
    ],
    [
      "helperWrongSource",
      [
        ...base,
        ...replaceAt(helpers, helperIdx, (h) => ({
          ...h,
          source: "@proofseam/core/contract",
        })),
      ],
      false,
      [["unexpected re-export source", helperTarget.name, CLI_BARREL]],
    ],
  ];
  return { coreSource, coreCount: entries.length, table };
};

it.effect(
  "accepts mirrored barrels and allowed WASM helpers and rejects drift, wrong kind, aliases, and wrong sources",
  () =>
    Effect.gen(function* () {
      assert.strictEqual(ALLOWED_EXTRA_EXPORTS.size, 4);
      const verdict = yield* exhaustive({
        axes: { seed: [1, 2, 3, 4, 5, 6] },
        prop: ({ seed }) =>
          Effect.sync(() => {
            const { coreSource, coreCount, table } = mirrorFaults(seed);
            for (const [id, cli, ok, expected] of table) {
              const res = auditContractMirror({
                coreSource,
                cliSource: renderCli(cli),
              });
              if (ok) {
                assert.isTrue(Result.isSuccess(res), id);
                if (Result.isSuccess(res))
                  assert.strictEqual(res.success, coreCount, id);
              } else {
                assert.isTrue(Result.isFailure(res), id);
                if (Result.isFailure(res)) {
                  for (const frags of expected) {
                    assert.isTrue(
                      Arr.some(res.failure, (line) =>
                        Arr.every(frags, (f) => Str.includes(f)(line))
                      ),
                      `${id}: ${Arr.join(res.failure, "\n")}`
                    );
                  }
                }
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);

const MALFORMED: ReadonlyArray<
  readonly [string, (from: string) => string, string]
> = [
  [
    "dupSame",
    (f) => `export { alpha, alpha } from "${f}";\n`,
    "duplicate export 'alpha'",
  ],
  [
    "dupTypeThenValue",
    (f) =>
      `export type { alpha } from "${f}";\nexport { alpha } from "${f}";\n`,
    "duplicate export 'alpha'",
  ],
  [
    "dupValueThenType",
    (f) =>
      `export { alpha } from "${f}";\nexport type { alpha } from "${f}";\n`,
    "duplicate export 'alpha'",
  ],
  ["unparsable", (f) => `export { alpha from "${f}";\n`, "cannot parse barrel"],
  ["empty", () => "   \n", "barrel exports nothing"],
  [
    "directive",
    (f) => `"use strict";\nexport { alpha } from "${f}";\n`,
    "unexpected directive",
  ],
  [
    "star",
    (f) => `export * from "${f}";\n`,
    "unexpected statement 'ExportAllDeclaration'",
  ],
  [
    "default",
    () => "export default 1;\n",
    "unexpected statement 'ExportDefaultDeclaration'",
  ],
  [
    "localDecl",
    () => "export const alpha = 1;\n",
    "unexpected statement 'ExportNamedDeclaration'",
  ],
  [
    "noSource",
    () => "const alpha = 1;\nexport { alpha };\n",
    "unexpected statement 'ExportNamedDeclaration'",
  ],
  [
    "emptySpecs",
    (f) => `export {} from "${f}";\n`,
    "unexpected statement 'ExportNamedDeclaration'",
  ],
  [
    "strExport",
    (f) => `export { alpha as "alpha" } from "${f}";\n`,
    "unexpected export specifier",
  ],
  [
    "strLocal",
    (f) => `export { "alpha" as beta } from "${f}";\n`,
    "unexpected export specifier",
  ],
  [
    "attr",
    (f) => `export { alpha } from "${f}" with { type: "json" };\n`,
    "unexpected statement 'ExportNamedDeclaration'",
  ],
];

it.effect(
  "rejects duplicate, unparsable, empty, and non-re-export constructs in either barrel",
  () =>
    Effect.gen(function* () {
      const okCore = 'export { alpha } from "./alpha.ts";\n';
      const okCli = 'export { alpha } from "@proofseam/core/contract";\n';
      const verdict = yield* exhaustive({
        axes: {
          side: ["core", "cli"] as const,
          entry: MALFORMED,
        },
        prop: ({ side, entry }) =>
          Effect.sync(() => {
            const [id, make, frag] = entry;
            const file = side === "core" ? CORE_BARREL : CLI_BARREL;
            const bad = make(
              side === "core" ? "./alpha.ts" : "@proofseam/core/contract"
            );
            const res = auditContractMirror({
              coreSource: side === "core" ? bad : okCore,
              cliSource: side === "cli" ? bad : okCli,
            });
            assert.isTrue(Result.isFailure(res), `${side}:${id}`);
            if (Result.isFailure(res)) {
              assert.isTrue(
                Arr.some(
                  res.failure,
                  (line) => Str.includes(file)(line) && Str.includes(frag)(line)
                ),
                `${side}:${id} -> ${Arr.join(res.failure, "\n")}`
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);

const Manifest = Schema.fromJsonString(
  Schema.Struct({
    guard: Schema.Struct({ steps: Schema.Array(Schema.Json) }),
  })
);
const runGuard = (args: ReadonlyArray<string>) =>
  spawnSync("bun", ["run", SCRIPT, ...args], { cwd: ROOT, encoding: "utf8" });

it.effect(
  "runs in the guard lane on the live repository and fails closed on unreadable barrels",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() =>
        fs.mkdtempSync(
          path.join(fs.realpathSync(os.tmpdir()), "contract-mirror-")
        )
      ),
      (dir) =>
        Effect.gen(function* () {
          const manifest = yield* Schema.decodeEffect(Manifest)(
            new TextDecoder("utf-8", { fatal: true }).decode(
              fs.readFileSync(path.join(ROOT, "toolchain.manifest.json"))
            )
          );
          assert.deepInclude(manifest.guard.steps, {
            name: "contract-mirror",
            cmd: "bun",
            args: ["run", SCRIPT],
          });
          const live = checkContractMirror(ROOT);
          assert.strictEqual(live.exitCode, 0, live.text);
          const cliOk = runGuard([]);
          assert.strictEqual(cliOk.status, 0, cliOk.stdout + cliOk.stderr);
          assert.strictEqual(cliOk.stdout, live.text);

          const coreP = path.join(dir, CORE_BARREL);
          const cliP = path.join(dir, CLI_BARREL);
          const decoy = path.join(dir, "decoy.ts");
          const okCore = 'export { alpha, type Beta } from "./alpha.ts";\n';
          const okCli =
            'export { alpha, type Beta } from "@proofseam/core/contract";\n';
          const fsCases: ReadonlyArray<
            readonly [string, () => void, 0 | 1, ReadonlyArray<string>]
          > = [
            [
              "clean",
              () => {
                fs.writeFileSync(coreP, okCore);
                fs.writeFileSync(cliP, okCli);
              },
              0,
              [CLI_BARREL, CORE_BARREL],
            ],
            [
              "missing",
              () => fs.writeFileSync(cliP, okCli),
              1,
              [CORE_BARREL, "cannot read barrel"],
            ],
            [
              "symlink",
              () => {
                fs.writeFileSync(coreP, okCore);
                fs.symlinkSync(decoy, cliP);
              },
              1,
              [CLI_BARREL, "cannot read barrel"],
            ],
            [
              "dir",
              () => {
                fs.writeFileSync(coreP, okCore);
                fs.mkdirSync(cliP, { recursive: true });
              },
              1,
              [CLI_BARREL, "cannot read barrel"],
            ],
            [
              "badUtf8",
              () => {
                fs.writeFileSync(coreP, Buffer.from([0xff, 0xfe]));
                fs.writeFileSync(cliP, okCli);
              },
              1,
              [CORE_BARREL, "cannot read barrel"],
            ],
            [
              "subBarrelClean",
              () => {
                fs.writeFileSync(
                  path.join(path.dirname(coreP), "index-a.ts"),
                  'export { alpha } from "./alpha.ts";\n'
                );
                fs.writeFileSync(
                  path.join(path.dirname(coreP), "index-b.ts"),
                  'export { type Beta } from "./beta.ts";\n'
                );
                fs.writeFileSync(
                  coreP,
                  'export * from "./index-a.ts";\nexport * from "./index-b.ts";\n'
                );
                fs.writeFileSync(
                  path.join(path.dirname(cliP), "contract-a.ts"),
                  'export { alpha } from "@proofseam/core/contract";\n'
                );
                fs.writeFileSync(
                  cliP,
                  'export * from "./contract-a.ts";\nexport { type Beta } from "@proofseam/core/contract";\n'
                );
              },
              0,
              [CLI_BARREL, CORE_BARREL],
            ],
            [
              "subBarrelDup",
              () => {
                fs.writeFileSync(
                  path.join(path.dirname(coreP), "index-a.ts"),
                  okCore
                );
                fs.writeFileSync(
                  coreP,
                  'export * from "./index-a.ts";\nexport { alpha } from "./alpha.ts";\n'
                );
                fs.writeFileSync(cliP, okCli);
              },
              1,
              ["duplicate export 'alpha'", CORE_BARREL],
            ],
            [
              "subBarrelCycle",
              () => {
                fs.writeFileSync(
                  path.join(path.dirname(coreP), "index-a.ts"),
                  'export * from "./index.ts";\n'
                );
                fs.writeFileSync(coreP, 'export * from "./index-a.ts";\n');
                fs.writeFileSync(cliP, okCli);
              },
              1,
              ["cyclic sub-barrel re-export", CORE_BARREL],
            ],
            [
              "subBarrelSymlink",
              () => {
                fs.symlinkSync(
                  decoy,
                  path.join(path.dirname(coreP), "index-a.ts")
                );
                fs.writeFileSync(coreP, 'export * from "./index-a.ts";\n');
                fs.writeFileSync(cliP, okCli);
              },
              1,
              ["cannot read barrel", "index-a.ts"],
            ],
            [
              "subBarrelDisallowed",
              () => {
                fs.writeFileSync(coreP, okCore);
                fs.writeFileSync(
                  cliP,
                  'export * from "@proofseam/core/contract";\n'
                );
              },
              1,
              ["disallowed wildcard re-export", CLI_BARREL],
            ],
            [
              "subBarrelParentEscape",
              () => {
                fs.writeFileSync(coreP, 'export * from "../decoy.ts";\n');
                fs.writeFileSync(cliP, okCli);
              },
              1,
              ["disallowed wildcard re-export", CORE_BARREL],
            ],
            [
              "drift",
              () => {
                fs.writeFileSync(coreP, okCore);
                fs.writeFileSync(
                  cliP,
                  'export { alpha } from "@proofseam/core/contract";\n'
                );
              },
              1,
              ["missing type export 'Beta'", CLI_BARREL],
            ],
          ];
          const verdict = yield* exhaustive({
            axes: { entry: fsCases },
            prop: ({ entry }) =>
              Effect.sync(() => {
                const [id, setup, code, frags] = entry;
                fs.rmSync(path.join(dir, "packages"), {
                  recursive: true,
                  force: true,
                });
                fs.mkdirSync(path.dirname(coreP), { recursive: true });
                fs.mkdirSync(path.dirname(cliP), { recursive: true });
                fs.writeFileSync(decoy, okCore);
                setup();
                const res = checkContractMirror(dir);
                assert.strictEqual(res.exitCode, code, id);
                for (const f of frags)
                  assert.isTrue(
                    Str.includes(f)(res.text),
                    `${id}: ${res.text}`
                  );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const cliFail = runGuard([dir]);
          assert.strictEqual(cliFail.status, 1);
          assert.isTrue(Str.includes("Beta")(cliFail.stdout), cliFail.stdout);
          assert.strictEqual(runGuard([path.join(dir, "missing")]).status, 1);
        }),
      (dir) =>
        Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
    ),
  60_000
);
