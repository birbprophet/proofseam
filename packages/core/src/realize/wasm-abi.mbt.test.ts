import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import {
  checkWasmAbi,
  formatWasmAbiFindings,
  inspectWasmInterface,
  runCrateRustRealization,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";

type Bytes = ReadonlyArray<number>;

type Func = Extract<C.WasmExternType, { readonly _tag: "func" }>;

type Section = readonly [id: number, body: Bytes];

const VALUE_CODES = {
  i32: 0x7f,
  i64: 0x7e,
  f32: 0x7d,
  f64: 0x7c,
  v128: 0x7b,
  funcref: 0x70,
  externref: 0x6f,
} satisfies Record<C.WasmValueType, number>;

const VALUES = Rec.keys(VALUE_CODES);

const CONSTANTS = {
  i32: [0x41, 0x80, 0x80, 0x80, 0x80, 0x78, 0x0b],
  i64: [0x42, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7f, 0x0b],
  f32: [0x43, 0, 0, 0x80, 0x3f, 0x0b],
  f64: [0x44, 0, 0, 0, 0, 0, 0, 0xf0, 0x3f, 0x0b],
  v128: [0xfd, 12, ...Arr.replicate(0, 16), 0x0b],
  funcref: [0xd0, 0x70, 0x0b],
  externref: [0xd0, 0x6f, 0x0b],
} satisfies Record<C.WasmValueType, Bytes>;

const PREAMBLE = [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0];

const KINDS = ["func", "table", "memory", "global"] as const;

const leb = (value: number, padded = false): Bytes => {
  const out: Array<number> = [];
  let rest = value;
  do {
    out.push((rest % 128) + 128);
    rest = Math.floor(rest / 128);
  } while (rest > 0 || (padded && out.length < 5));
  return Arr.map(out, (b, i) => (i === out.length - 1 ? b - 128 : b));
};

const vec = (items: ReadonlyArray<Bytes>): Bytes => [
  ...leb(items.length),
  ...Arr.flatten(items),
];

const text = (value: string): Bytes => {
  const bytes = new TextEncoder().encode(value);
  return [...leb(bytes.length), ...bytes];
};

const funcBytes = (type: Func): Bytes => [
  0x60,
  ...vec(Arr.map(type.params, (v) => [VALUE_CODES[v]])),
  ...vec(Arr.map(type.results, (v) => [VALUE_CODES[v]])),
];

const assemble = (sections: ReadonlyArray<Section>, padded = false) =>
  Uint8Array.from([
    ...PREAMBLE,
    ...Arr.flatMap(sections, ([id, body]) => [
      id,
      ...leb(body.length, padded),
      ...body,
    ]),
  ]);

interface Module {
  readonly imports: ReadonlyArray<C.WasmAbiImport>;
  readonly exports: ReadonlyArray<C.WasmAbiExport>;
}

const sectionsOf = (m: Module): ReadonlyArray<Section> => {
  const types: Array<Bytes> = [];
  const typeUse = (type: Func) => leb(types.push(funcBytes(type)) - 1);
  const typeBytes = (type: C.WasmExternType): Bytes => {
    if (type._tag === "func") return typeUse(type);
    if (type._tag === "table") return [VALUE_CODES[type.element], 1, 1, 9];
    if (type._tag === "memory") return [0, 1];
    return [VALUE_CODES[type.value], type.mutable ? 1 : 0];
  };
  const imported = Arr.map(m.imports, (x) => [
    ...text(x.module),
    ...text(x.name),
    KINDS.indexOf(x.type._tag),
    ...typeBytes(x.type),
  ]);
  const next = {
    func: 0,
    table: 0,
    memory: 0,
    global: 0,
  };
  for (const x of m.imports) next[x.type._tag] += 1;
  const local = {
    func: new Array<Bytes>(),
    table: new Array<Bytes>(),
    memory: new Array<Bytes>(),
    global: new Array<Bytes>(),
  };
  const exported = Arr.map(m.exports, ({ name, type }) => {
    const body = typeBytes(type);
    local[type._tag].push(
      type._tag === "global" ? [...body, ...CONSTANTS[type.value]] : body
    );
    const index = next[type._tag];
    next[type._tag] += 1;
    return [...text(name), KINDS.indexOf(type._tag), ...leb(index)];
  });
  return [
    [0, [...text("producer"), 1, 2, 3]],
    [1, vec(types)],
    [2, vec(imported)],
    [3, vec(local.func)],
    [4, vec(local.table)],
    [5, vec(local.memory)],
    [6, vec(local.global)],
    [7, vec(exported)],
    [12, [0]],
    [10, vec(Arr.map(local.func, () => [3, 0, 0, 0x0b]))],
    [11, [0]],
  ];
};

const drawTypes = (t: Tape, max: number) =>
  Arr.makeBy(t.int(0, max), () => t.pick(VALUES) ?? "i32");

const drawFunc = (t: Tape): Func => ({
  _tag: "func",
  params: drawTypes(t, 4),
  results: drawTypes(t, 2),
});

const drawExtern = (t: Tape): C.WasmExternType => {
  const kind = t.pick(KINDS) ?? "func";
  if (kind === "func") return drawFunc(t);
  if (kind === "table")
    return {
      _tag: "table",
      element: t.int(0, 1) === 0 ? "funcref" : "externref",
    };
  if (kind === "memory") return { _tag: "memory" };
  return {
    _tag: "global",
    value: t.pick(VALUES) ?? "i32",
    mutable: t.int(0, 1) === 1,
  };
};

const NAMES = ["", "memory", "m::pick", "\uFEFFpick", "é😀", "a.b", "a"];

const drawModule = (t: Tape): Module => {
  const imports = Arr.makeBy(t.int(1, 4), (i) => ({
    module: t.pick(NAMES) ?? "env",
    name: `${t.pick(NAMES) ?? ""}${String(i)}`,
    type: drawExtern(t),
  }));
  const exports = Arr.makeBy(t.int(1, 5), (i) => ({
    name: `${t.pick(NAMES) ?? ""}${String(i)}`,
    type: drawExtern(t),
  }));
  return { imports, exports };
};

const bodyless = (m: Module): Module => ({
  imports: m.imports,
  exports: Arr.map(m.exports, (x) =>
    x.type._tag === "func" ? { ...x, type: { ...x.type, results: [] } } : x
  ),
});

const abiOf = (m: Module): C.WasmAbiSpec => ({
  schemaVersion: C.WASM_ABI_SCHEMA_VERSION,
  ...m,
});

const descriptor = (type: C.WasmExternType): WebAssembly.ImportExportKind =>
  type._tag === "func" ? "function" : type._tag;

const otherValue = (t: Tape, value: C.WasmValueType): C.WasmValueType =>
  VALUES[
    (VALUES.indexOf(value) + t.int(1, VALUES.length - 1)) % VALUES.length
  ] ?? "i32";

const alterValues = (
  t: Tape,
  xs: ReadonlyArray<C.WasmValueType>
): ReadonlyArray<C.WasmValueType> => {
  if (xs.length === 0) return ["i32"];
  const at = t.int(0, xs.length - 1);
  const choice = t.int(0, 2);
  if (choice === 0) return [...xs, "i64"];
  if (choice === 1) return Arr.filter(xs, (_, i) => i !== at);
  return Arr.map(xs, (x, i) => (i === at ? otherValue(t, x) : x));
};

const alterType = (t: Tape, type: C.WasmExternType): C.WasmExternType => {
  if (type._tag === "func")
    return t.int(0, 1) === 0
      ? { ...type, params: alterValues(t, type.params) }
      : { ...type, results: alterValues(t, type.results) };
  if (type._tag === "table")
    return {
      ...type,
      element: type.element === "funcref" ? "externref" : "funcref",
    };
  if (type._tag === "memory") return { _tag: "table", element: "funcref" };
  return t.int(0, 1) === 0
    ? { ...type, mutable: !type.mutable }
    : { ...type, value: otherValue(t, type.value) };
};

const alterAt = <T extends { readonly type: C.WasmExternType }>(
  t: Tape,
  xs: ReadonlyArray<T>
): ReadonlyArray<T> => {
  const at = t.int(0, xs.length - 1);
  return Arr.map(xs, (x, i) =>
    i === at ? { ...x, type: alterType(t, x.type) } : x
  );
};

const dropAt = <T>(t: Tape, xs: ReadonlyArray<T>) => {
  const at = t.int(0, xs.length - 1);
  return Arr.filter(xs, (_, i) => i !== at);
};

const PERTURB = {
  "undeclared-import": (t, m) => ({
    ...m,
    imports: [
      ...m.imports,
      { module: "host", name: "escape", type: drawExtern(t) },
    ],
  }),
  "missing-import": (t, m) => ({ ...m, imports: dropAt(t, m.imports) }),
  "duplicate-import": (t, m) => ({
    ...m,
    imports: [
      ...m.imports,
      ...Arr.take(Arr.drop(m.imports, t.int(0, m.imports.length - 1)), 1),
    ],
  }),
  "import-type-mismatch": (t, m) => ({ ...m, imports: alterAt(t, m.imports) }),
  "undeclared-export": (t, m) => ({
    ...m,
    exports: [...m.exports, { name: "stray", type: drawExtern(t) }],
  }),
  "missing-export": (t, m) => ({ ...m, exports: dropAt(t, m.exports) }),
  "export-type-mismatch": (t, m) => ({ ...m, exports: alterAt(t, m.exports) }),
} satisfies Record<
  Exclude<C.WasmAbiViolationCode, "malformed-binary">,
  (t: Tape, m: Module) => Module
>;

const VIOLATIONS = Rec.keys(PERTURB);

const weakened =
  (ignored: C.WasmAbiViolationCode) =>
  (i: { readonly bytes: Uint8Array; readonly abi: C.WasmAbiSpec }) =>
    Arr.every(checkWasmAbi(i).findings, (f) => f.code === ignored);

const FUNC_TYPE: Section = [1, [1, 0x60, 0, 0]];

const global = (type: C.WasmValueType, init: Bytes): Section => [
  6,
  [1, VALUE_CODES[type], 0, ...init],
];

const withCode = (code: Bytes) =>
  assemble([FUNC_TYPE, [3, [1, 0]], [7, [1, 1, 0x66, 0, 0]], [10, code]]);

const NEST = Arr.replicate(0x80, 4);

const MALFORMED = {
  empty: new Uint8Array(),
  magic: Uint8Array.from([1, ...Arr.drop(PREAMBLE, 1)]),
  version: Uint8Array.from([...Arr.take(PREAMBLE, 4), 2, 0, 0, 0]),
  component: Uint8Array.from([...Arr.take(PREAMBLE, 4), 0x0d, 0, 1, 0]),
  sectionWithoutSize: Uint8Array.from([...PREAMBLE, 1]),
  sectionPastEnd: Uint8Array.from([...PREAMBLE, 1, 9, 0]),
  sizeTooLong: Uint8Array.from([...PREAMBLE, 1, ...NEST, 0x80, 0, 0]),
  sizeTooWide: Uint8Array.from([...PREAMBLE, 1, ...NEST, 0x10, 0]),
  countTooWide: assemble([[1, [...NEST, 0x10]]]),
  hugeCount: assemble([[1, [0xff, 0xff, 0xff, 0xff, 0x0f]]]),
  trailingSectionBytes: assemble([[1, [0, 0]]]),
  smuggledSection: assemble([[1, [0, 0, 1, 0]]]),
  countTooLong: assemble([[1, [...NEST, 0x80, 0]]]),
  limitsFlagWithoutMaximum: assemble([[5, [1, 2, 0]]]),
  trailingGarbage: Uint8Array.from([...assemble([FUNC_TYPE]), 0xff]),
  unknownSection: assemble([[14, []]]),
  tagSection: assemble([[13, [0]]]),
  duplicateSection: assemble([FUNC_TYPE, FUNC_TYPE]),
  misorderedSection: assemble([[3, [0]], FUNC_TYPE]),
  lateDataCount: assemble([
    [10, [0]],
    [12, [0]],
  ]),
  customWithoutName: assemble([[0, []]]),
  customNamePastEnd: assemble([[0, [4, 0x61]]]),
  typeForm: assemble([[1, [1, 0x5f, 0, 0]]]),
  valueType: assemble([[1, [1, 0x60, 1, 0x40, 0]]]),
  importKind: assemble([[2, [1, 0, 0, 4, 0, 0]]]),
  importTypeIndex: assemble([FUNC_TYPE, [2, [1, 0, 0, 0, 1]]]),
  importName: assemble([[2, [1, 1, 0xff, 0, 2, 0, 1]]]),
  surrogateName: assemble([[2, [1, 3, 0xed, 0xa0, 0x80, 0, 2, 0, 1]]]),
  functionTypeIndex: assemble([FUNC_TYPE, [3, [1, 1]], [10, [1, 2, 0, 0x0b]]]),
  missingBody: assemble([FUNC_TYPE, [3, [1, 0]]]),
  extraBody: assemble([FUNC_TYPE, [10, [1, 2, 0, 0x0b]]]),
  absentCodeBody: withCode([1]),
  truncatedCodeBody: withCode([1, 3, 0, 0x0b]),
  emptyCodeBody: withCode([1, 0]),
  unterminatedCodeBody: withCode([1, 2, 0, 0]),
  codeLocalsPastBody: withCode([1, 2, 5, 0x0b]),
  codeLocalType: withCode([1, 4, 1, 1, 0x40, 0x0b]),
  trailingCodeByte: withCode([1, 2, 0, 0x0b, 0]),
  smuggledCodeSection: withCode([1, 2, 0, 0x0b, 0, 1, 0]),
  tableElement: assemble([[4, [1, 0x7f, 0, 0]]]),
  tableLimits: assemble([[4, [1, 0x70, 1, 2, 1]]]),
  memoryLimits: assemble([[5, [1, 1, 2, 1]]]),
  memoryCeiling: assemble([[5, [1, 0, 0x81, 0x80, 4]]]),
  memoryMaximumCeiling: assemble([[5, [1, 1, 0, 0x81, 0x80, 4]]]),
  limitsFlag: assemble([[5, [1, 8, 0, 1]]]),
  globalMutability: assemble([[6, [1, 0x7f, 2, 0x41, 0, 0x0b]]]),
  globalInitType: assemble([global("i32", CONSTANTS.i64)]),
  globalInitEmpty: assemble([global("i32", [0x0b])]),
  globalInitExtra: assemble([global("i32", [0x41, 0, 0x41, 0, 0x0b])]),
  globalInitOpen: assemble([global("i32", [0x41, 0])]),
  globalInitOpcode: assemble([global("i32", [0x41, 0, 0x45, 0x0b])]),
  globalInitUnderflow: assemble([global("i32", [0x41, 0, 0x6a, 0x0b])]),
  globalInitSelf: assemble([global("i32", [0x23, 0, 0x0b])]),
  globalInitFunction: assemble([global("funcref", [0xd2, 0, 0x0b])]),
  globalInitMutable: assemble([
    [2, [1, 0, 0, 3, 0x7f, 1]],
    global("i32", [0x23, 0, 0x0b]),
  ]),
  globalInitTruncated: assemble([global("f64", [0x44, 0, 0x0b])]),
  signed32TooWide: assemble([
    global("i32", [0x41, 0xff, 0xff, 0xff, 0xff, 0x0f, 0x0b]),
  ]),
  signed32TooLong: assemble([global("i32", [0x41, ...NEST, 0x80, 0, 0x0b])]),
  signed64TooWide: assemble([
    global("i64", [0x42, ...Arr.replicate(0x80, 9), 1, 0x0b]),
  ]),
  exportIndex: assemble([[7, [1, 0, 2, 0]]]),
  exportKind: assemble([
    [5, [1, 0, 1]],
    [7, [1, 0, 5, 0]],
  ]),
  duplicateExport: assemble([
    [5, [1, 0, 1]],
    [7, [2, 0, 2, 0, 0, 2, 0]],
  ]),
  startIndex: assemble([[8, [0]]]),
  startSignature: assemble([
    [1, [1, 0x60, 1, 0x7f, 0]],
    [2, [1, 0, 0, 0, 0]],
    [8, [0]],
  ]),
} satisfies Readonly<Record<string, Uint8Array>>;

const ACCEPTED = {
  preamble: assemble([]),
  codeBody: withCode([1, 2, 0, 0x0b]),
  codeLocals: withCode([1, 6, 2, 1, 0x7f, 2, 0x7e, 0x0b]),
  extendedConstant: assemble([
    global("i32", [0x41, 2, 0x41, 3, 0x6c, 0x41, 1, 0x6a, 0x0b]),
  ]),
  extendedLong: assemble([global("i64", [0x42, 2, 0x42, 3, 0x7d, 0x0b])]),
  importedConstant: assemble([
    [2, [1, 0, 0, 3, 0x7f, 0]],
    global("i32", [0x23, 0, 0x0b]),
  ]),
  functionReference: assemble([
    FUNC_TYPE,
    [2, [1, 0, 0, 0, 0]],
    global("funcref", [0xd2, 0, 0x0b]),
    [8, [0]],
  ]),
  memoryCeiling: assemble([[5, [1, 1, 0, 0x80, 0x80, 4]]]),
} satisfies Readonly<Record<string, Uint8Array>>;

const samplesOf = (
  samples: Readonly<Record<string, Uint8Array>>,
  valid: boolean
) =>
  Arr.map(Rec.toEntries(samples), ([label, bytes]) => ({
    label,
    bytes,
    valid,
  }));

const SAMPLES = [...samplesOf(MALFORMED, false), ...samplesOf(ACCEPTED, true)];

const EMPTY_ABI = {
  schemaVersion: C.WASM_ABI_SCHEMA_VERSION,
  imports: [],
  exports: [],
};

const MEMORY = { name: "memory", type: { _tag: "memory" } };

const ABIS = {
  closed: EMPTY_ABI,
  absent: undefined,
  notAnObject: "wasm-abi/1",
  nullAbi: null,
  noVersion: { imports: [], exports: [] },
  otherVersion: { ...EMPTY_ABI, schemaVersion: "wasm-abi/2" },
  noImports: { schemaVersion: C.WASM_ABI_SCHEMA_VERSION, exports: [] },
  noExports: { schemaVersion: C.WASM_ABI_SCHEMA_VERSION, imports: [] },
  excessKey: { ...EMPTY_ABI, allowExtra: true },
  unknownKind: {
    ...EMPTY_ABI,
    exports: [{ name: "x", type: { _tag: "tag" } }],
  },
  unknownValue: {
    ...EMPTY_ABI,
    exports: [
      { name: "x", type: { _tag: "func", params: ["i31"], results: [] } },
    ],
  },
  repeatedExport: { ...EMPTY_ABI, exports: [MEMORY, MEMORY] },
  repeatedImport: {
    ...EMPTY_ABI,
    imports: [
      { module: "env", ...MEMORY },
      { module: "env", ...MEMORY },
    ],
  },
} satisfies Readonly<Record<string, unknown>>;

it.effect(
  "malformed, unsupported, and out-of-bounds binaries fail closed like the engine",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { sample: SAMPLES },
        prop: ({ sample: { label, bytes, valid } }) =>
          Effect.sync(() => {
            const inspected = inspectWasmInterface(bytes);
            assert.strictEqual(Result.isSuccess(inspected), valid, label);
            if (label !== "tagSection" && label !== "component")
              assert.strictEqual(
                WebAssembly.validate(Uint8Array.from(bytes)),
                valid,
                label
              );
            if (!valid)
              assert.deepStrictEqual(
                Arr.map(checkWasmAbi({ bytes }).findings, (f) => f.code),
                ["malformed-binary"],
                label
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "realize refuses an open or ambiguous ABI contract before it runs",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { label: Rec.keys(ABIS) },
        prop: ({ label }) =>
          Effect.gen(function* () {
            const outcome = yield* runCrateRustRealization({
              workspaceRoot: import.meta.dirname,
              request: {},
              wasmAbi: ABIS[label],
            });
            assert.strictEqual(
              outcome._tag === "Rejected" ? outcome.stage : undefined,
              label === "closed" || label === "absent" ? "validate" : "wasm",
              label
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "truncating or corrupting a module never yields a contract match the engine refuses",
  () =>
    checkTapeRuns({
      seed: 0x3320_9000,
      runs: 150,
      concurrency: 1,
      gen: (t) => {
        const module = bodyless(drawModule(t));
        const bytes = assemble(sectionsOf(module));
        return {
          module,
          bytes,
          cut: t.int(0, bytes.length - 1),
          at: t.int(0, bytes.length - 1),
          flip: t.int(1, 255),
        };
      },
      prop: ({ module, bytes, cut, at, flip }) =>
        Effect.sync(() => {
          const abi = abiOf(module);
          const accepts = (candidate: Uint8Array) =>
            checkWasmAbi({ bytes: candidate, abi }).accepted;
          assert.isTrue(accepts(bytes));
          const prefix = Uint8Array.from(bytes.subarray(0, cut));
          assert.isTrue(!accepts(prefix) || WebAssembly.validate(prefix));
          const corrupt = Uint8Array.from(bytes, (b, i) =>
            i === at ? b ^ flip : b
          );
          const inspected = inspectWasmInterface(corrupt);
          if (WebAssembly.validate(corrupt) && Result.isSuccess(inspected))
            assert.deepStrictEqual(
              Arr.map(inspected.success.exports, (x) => ({
                name: x.name,
                kind: descriptor(x.type),
              })),
              WebAssembly.Module.exports(new WebAssembly.Module(corrupt))
            );
        }),
    }),
  30_000
);

it.effect(
  "generated modules that match their closed ABI pass and agree with the engine",
  () =>
    checkTapeRuns({
      seed: 0x3320_0001,
      runs: 200,
      concurrency: 1,
      gen: (t) => ({
        module: bodyless(drawModule(t)),
        padded: t.int(0, 1) === 1,
      }),
      prop: ({ module, padded }) =>
        Effect.sync(() => {
          const bytes = assemble(sectionsOf(module), padded);
          const engine = new WebAssembly.Module(bytes);
          assert.deepStrictEqual(
            WebAssembly.Module.imports(engine),
            Arr.map(module.imports, (x) => ({
              module: x.module,
              name: x.name,
              kind: descriptor(x.type),
            }))
          );
          assert.deepStrictEqual(
            WebAssembly.Module.exports(engine),
            Arr.map(module.exports, (x) => ({
              name: x.name,
              kind: descriptor(x.type),
            }))
          );
          assert.deepStrictEqual(
            inspectWasmInterface(bytes),
            Result.succeed(module)
          );
          const abi = abiOf(module);
          assert.deepStrictEqual(C.decodeWasmAbiSpec(abi), Result.succeed(abi));
          const verdict = checkWasmAbi({ bytes, abi });
          assert.deepStrictEqual(verdict, {
            schemaVersion: C.WASM_ABI_SCHEMA_VERSION,
            accepted: true,
            findings: [],
          });
          assert.strictEqual(formatWasmAbiFindings(verdict), "");
          const closed = checkWasmAbi({ bytes });
          assert.isFalse(closed.accepted);
          assert.deepStrictEqual(
            Arr.map(closed.findings, (f) => [f.code, f.symbol]),
            Arr.map(module.imports, (x) => [
              "undeclared-import",
              C.wasmImportSymbol(x),
            ])
          );
          const pure = assemble(sectionsOf({ ...module, imports: [] }));
          assert.isTrue(checkWasmAbi({ bytes: pure }).accepted);
        }),
    }),
  30_000
);

it.effect(
  "every perturbation fails closed and refutes exactly the gate that ignores it",
  () =>
    Effect.gen(function* () {
      const refuted = new Set<C.WasmAbiViolationCode>();
      const verdict = yield* exhaustive({
        axes: { code: VIOLATIONS },
        prop: ({ code }) =>
          checkTapeRuns({
            seed: 0x3320_1000 + VIOLATIONS.indexOf(code) * 1000,
            runs: 60,
            concurrency: 1,
            gen: (t) => {
              const module = drawModule(t);
              return { module, changed: PERTURB[code](t, module) };
            },
            prop: ({ module, changed }) =>
              Effect.sync(() => {
                const abi = abiOf(module);
                const valid = { bytes: assemble(sectionsOf(module)), abi };
                const broken = { bytes: assemble(sectionsOf(changed)), abi };
                const got = checkWasmAbi(broken);
                assert.isFalse(got.accepted);
                assert.deepStrictEqual(
                  Arr.map(got.findings, (f) => f.code),
                  [code]
                );
                assert.isTrue(S.is(C.WasmAbiVerdict)(got));
                assert.isFalse(
                  S.is(C.WasmAbiVerdict)({ ...got, accepted: true })
                );
                assert.isTrue(
                  Str.startsWith(`${code} `)(formatWasmAbiFindings(got))
                );
                assert.isTrue(checkWasmAbi(valid).accepted);
                for (const ignored of VIOLATIONS) {
                  const weak = weakened(ignored);
                  assert.isTrue(weak(valid));
                  assert.strictEqual(weak(broken), ignored === code);
                  if (weak(broken)) refuted.add(ignored);
                }
              }),
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...refuted], VIOLATIONS);
    }),
  30_000
);
