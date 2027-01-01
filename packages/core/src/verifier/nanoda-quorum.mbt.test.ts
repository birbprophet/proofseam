import * as fs from "node:fs";

import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";

const numbers = ["Nat", "Nat.zero", "Nat.succ"];
const lists = ["List", "List.nil", "List.cons"];
const strings = ["Char", "Char.ofNat", "String", "String.ofList"];
const bytes = [
  "UInt8",
  "UInt8.ofNat",
  "Array",
  "Array.mk",
  "ByteArray",
  "ByteArray.mk",
];
const names = [...numbers, ...lists, ...strings, ...bytes];

const literals = [
  { row: '"natVal":"42"', requires: numbers, version: "3.1.0" },
  {
    row: '"strVal":"λ"',
    requires: [...numbers, ...lists, ...strings],
    version: "3.1.0",
  },
  {
    row: '"byteArrayVal":"00ff"',
    requires: [...numbers, ...lists, ...bytes],
    version: "3.2.0",
  },
];

const wrap = (payload: string) => ({
  payload,
  expectedDigest: C.sha256Digest(payload),
});
const positions = [
  "app",
  "definition",
  "poly",
  "projection",
  "metadata",
  "lam-type",
  "lam-body",
  "forallE-type",
  "forallE-body",
  "let-type",
  "let-value",
  "let-body",
];
const wrapper = (slot: string) => {
  const type = Str.endsWith(slot, "-type") ? 2 : 0;
  const body = Str.endsWith(slot, "-body") ? 2 : 0;
  const binder = { name: 0, binderInfo: "default", type, body };
  if (Str.startsWith(slot, "lam-")) return { lam: binder };
  if (Str.startsWith(slot, "forallE-")) return { forallE: binder };
  if (Str.startsWith(slot, "let-"))
    return {
      letE: {
        name: 0,
        type,
        body,
        value: slot === "let-value" ? 2 : 0,
        nondep: false,
      },
    };
  if (slot === "projection")
    return { proj: { typeName: 1, idx: 0, struct: 2 } };
  if (slot === "metadata") return { mdata: { data: { k: "v" }, expr: 2 } };
  return { app: { fn: slot === "poly" ? 3 : 0, arg: 2 } };
};
const artifact = (
  row: string,
  version: string,
  changed = "",
  missing = "",
  slot = "app"
) => {
  const lines = [
    `{"meta":{"exporter":{"name":"lean4export","version":"${version}"},"format":{"version":"${version}"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}`,
    '{"il":1,"succ":0}',
    '{"ie":0,"sort":0}',
    '{"ie":1,"sort":1}',
  ];
  const ids = new Map<string, number>();
  for (const name of [...names, "claim"]) {
    const [parent, child] = Str.split(name, ".");
    const id = ids.size + 1;
    ids.set(name, id);
    const pre = child === undefined ? 0 : ids.get(parent);
    lines.push(JSON.stringify({ in: id, str: { pre, str: child ?? parent } }));
    if (name === "claim") {
      lines.push(`{"ie":2,${row}}`);
      const poly = slot === "poly";
      if (poly) lines.push('{"il":2,"param":1}', '{"ie":3,"sort":2}');
      if (slot === "definition") {
        lines.push(
          JSON.stringify({ in: id + 1, str: { pre: 0, str: "backing" } }),
          JSON.stringify({
            def: {
              name: id + 1,
              all: [id + 1],
              levelParams: [],
              type: 1,
              value: 2,
              hints: "abbrev",
              safety: "safe",
            },
          }),
          JSON.stringify({ ie: 3, const: { name: id + 1, us: [] } })
        );
      } else lines.push(JSON.stringify({ ie: poly ? 4 : 3, ...wrapper(slot) }));
      lines.push(
        JSON.stringify({
          thm: {
            all: [id],
            levelParams: poly ? [1] : [],
            name: id,
            type: poly ? 4 : 3,
            value: 0,
          },
        })
      );
    } else if (name !== missing) {
      lines.push(
        JSON.stringify({
          def: {
            all: [id],
            hints: "abbrev",
            levelParams: [],
            name: id,
            safety: "safe",
            type: 1,
            value: name === changed ? 1 : 0,
          },
        })
      );
    }
  }
  const payload = `${Arr.join(lines, "\n")}\n`;
  return wrap(payload);
};

describe("nanoda literal closure MBT", () => {
  it.effect("binds every backing declaration in a nested statement", () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { literal: literals, name: names },
        prop: ({ literal: { row, requires, version }, name }) =>
          Effect.sync(() => {
            const expected = artifact(row, version);
            const relevant = requires.includes(name);
            const changed = artifact(row, version, name);
            const missing = artifact(row, version, "", name);
            for (const actual of [changed, missing]) {
              assert.isDefined(
                Q.parseLeanExportArtifact({
                  artifact: actual,
                  collectIndex: true,
                })
              );
              assert.strictEqual(
                Q.compareLeanExportStatements({ actual, expected }).ok,
                !relevant,
                name
              );
            }
            assert.isTrue(
              Q.compareLeanExportStatements({
                actual: { ...expected },
                expected,
              }).ok
            );
            if (relevant)
              assert.isFalse(
                Q.compareLeanExportStatements({
                  actual: missing,
                  expected: { ...missing },
                }).ok
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
  );

  it.effect("admits only lowercase byte pairs in the byte array format", () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          version: ["3.1.0", "3.2.0"],
          hex: ["", "00ff", "ff", "f", "FF", "zz", "0x01"],
        },
        prop: ({ version, hex }) =>
          Effect.sync(() => {
            const actual = artifact(`"byteArrayVal":"${hex}"`, version);
            const valid =
              version === "3.2.0" && ["", "00ff", "ff"].includes(hex);
            assert.strictEqual(Q.validateLeanExportArtifact(actual), valid);
            const expected = artifact('"byteArrayVal":"ff"', "3.2.0");
            assert.strictEqual(
              Q.compareLeanExportStatements({ actual, expected }).ok,
              valid && hex === "ff"
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
  );
});

const vector = (file: string) => {
  const single = new URL(
    `../../../../rust/proofseam-kcheck/vectors/${file}.ndjson`,
    import.meta.url
  );
  if (fs.existsSync(single)) return fs.readFileSync(single, "utf8");
  const dir = new URL(
    `../../../../rust/proofseam-kcheck/vectors/${file}/`,
    import.meta.url
  );
  const parts = Arr.sort(
    Arr.filter(fs.readdirSync(dir), (f) => /^part-\d+\.ndjson$/u.test(f)),
    Order.String
  );
  return Arr.join(
    Arr.map(parts, (name) => fs.readFileSync(new URL(name, dir), "utf8")),
    ""
  );
};
const blocks = [
  { family: "Eq", file: "bytes320", count: 60 },
  { family: "Iff", file: "bitwise320", count: 6885 },
  { family: "Nonempty", file: "bitwise320", count: 10614 },
];
const flags = [
  "hasEta",
  "hasLargeElim",
  "hasProjections",
  "isImpredicative",
  "isK",
];
describe("nanoda format conformance", () => {
  it.effect("tracks literals through every child position", () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { slot: positions, literal: literals },
        prop: ({ slot, literal: { row, version } }) =>
          Effect.sync(() => {
            const expected = artifact(row, version, "", "", slot);
            assert.isTrue(
              Q.compareLeanExportStatements({
                expected,
                actual: { ...expected },
              }).ok,
              slot
            );
            const dep = "Nat.succ";
            const actual = artifact(row, version, dep, "", slot);
            assert.deepStrictEqual(
              Q.compareLeanExportStatements({ expected, actual }),
              { ok: false, reason: "statement mismatch for claim" },
              slot
            );
            const missing = artifact(row, version, "", dep, slot);
            assert.isFalse(
              Q.compareLeanExportStatements({
                expected: missing,
                actual: { ...missing },
              }).ok
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
  );
  it.effect("requires matching versions and exact Lean releases", () =>
    Effect.gen(function* () {
      const versions = ["3.1.0", "3.2.0"];
      const accepted = ["4.38.0", "4.38.0-rc1", "4.38.0-rc12", "4.38.0-rc999"];
      const verdict = yield* exhaustive({
        axes: {
          format: versions,
          exporter: versions,
          lean: [
            ...accepted,
            "4.38.0-rc0",
            "4.38.0-rc00",
            "4.38.0-rc01",
            "4.38.0-rc1000",
            "4.38.0-rc999999999999999999999999999999",
            "4.38.0-rc",
            "4.38.0-rc1x",
            "4.38.0-rc1-foo",
            "4.38.0-RC1",
            "4.38.0-beta1",
            "4.38.0+build",
            "4.38.0-rc.1",
            " 4.38.0-rc1",
            "4.38.0-rc1 ",
            "4.38.0-rc1\n",
          ],
        },
        prop: ({ format, exporter, lean }) =>
          Effect.sync(() => {
            const payload = Str.replace(
              Str.replace(
                artifact('"natVal":"42"', format).payload,
                format,
                exporter
              ),
              '"4.36.0"',
              JSON.stringify(lean)
            );
            assert.strictEqual(
              Q.validateLeanExportArtifact(wrap(payload)),
              format === exporter && accepted.includes(lean)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
  );
  it.effect("pins each exported family and its flags", () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { block: blocks },
        prop: ({ block: { family, file, count } }) =>
          Effect.sync(() => {
            const lines = Str.split(vector(file), "\n");
            const prefix = Arr.join(Arr.take(lines, count - 1), "\n");
            const row = lines[count - 1] ?? "";
            const valid = (last: string) =>
              Q.validateLeanExportArtifact(wrap(`${prefix}\n${last}\n`));
            assert.isTrue(valid(row), family);
            for (const flag of flags) {
              const key = `"${flag}":`;
              const on = Str.includes(row, `${key}true`);
              const field = `${key}${String(on)}`;
              for (const replacement of [
                `${key}${String(!on)}`,
                `${key}0`,
                '"isReflexive":false',
              ])
                assert.isFalse(
                  valid(Str.replace(row, field, replacement)),
                  family + flag
                );
              assert.isFalse(
                valid(Str.replace(row, `${field},`, "")),
                family + flag
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
  );
  it.effect("separates legacy and current flag sets", () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { version: ["3.1.0", "3.2.0"], legacy: [true, false] },
        prop: ({ version, legacy }) =>
          Effect.sync(() => {
            const raw = Arr.join(
              Arr.take(Str.split(vector("bytes320"), "\n"), 60),
              "\n"
            );
            const payload = Str.replaceAll(`${raw}\n`, "3.2.0", version);
            const current =
              '"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":true';
            assert.strictEqual(
              Q.validateLeanExportArtifact(
                wrap(
                  legacy
                    ? Str.replace(payload, current, '"isReflexive":false')
                    : payload
                )
              ),
              legacy === (version === "3.1.0")
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
  );
});
