import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import * as C from "../contract/index.ts";

export interface WasmInterface {
  readonly imports: ReadonlyArray<C.WasmAbiImport>;
  readonly exports: ReadonlyArray<C.WasmAbiExport>;
}

type FuncType = Extract<C.WasmExternType, { readonly _tag: "func" }>;
type GlobalType = Extract<C.WasmExternType, { readonly _tag: "global" }>;
type TableType = Extract<C.WasmExternType, { readonly _tag: "table" }>;

const PREAMBLE = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
const SECTION_ORDER = [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11];
const MAX_PAGES = 65_536;
const MAX_U32 = 0xffff_ffff;

const REFERENCE_TYPES = new Map<number, C.WasmReferenceType>([
  [0x70, "funcref"],
  [0x6f, "externref"],
]);
const VALUE_TYPES = new Map<number, C.WasmValueType>([
  [0x7f, "i32"],
  [0x7e, "i64"],
  [0x7d, "f32"],
  [0x7c, "f64"],
  [0x7b, "v128"],
  ...REFERENCE_TYPES,
]);

const ARITHMETIC = new Map<number, C.WasmValueType>([
  [0x6a, "i32"],
  [0x6b, "i32"],
  [0x6c, "i32"],
  [0x7c, "i64"],
  [0x7d, "i64"],
  [0x7e, "i64"],
]);

const UTF8 = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

export const inspectWasmInterface = (
  bytes: Uint8Array
): Result.Result<WasmInterface, string> => {
  let pos = 0;
  let end = bytes.length;
  let problem: string | undefined;
  const types: Array<FuncType> = [];
  const funcs: Array<FuncType> = [];
  const tables: Array<TableType> = [];
  const memories: Array<C.WasmExternType> = [];
  const globals: Array<GlobalType> = [];
  const imports: Array<C.WasmAbiImport> = [];
  const exports = new Map<string, C.WasmExternType>();
  let definedFuncs = 0;
  let bodies = 0;

  const fail = (reason: string) => {
    problem ??= `${reason} near byte ${String(pos)}`;
  };
  const require = <T>(value: T | undefined, reason: string): T | undefined => {
    if (value === undefined) fail(reason);
    return value;
  };
  const byte = (): number => {
    if (pos >= end) {
      fail("truncated input");
      return 0;
    }
    const value = bytes[pos] ?? 0;
    pos += 1;
    return value;
  };
  const skip = (count: number) => {
    if (count > end - pos) fail("truncated input");
    else pos += count;
  };
  const u32 = (): number => {
    let value = 0;
    for (let i = 0; i < 5; i += 1) {
      const b = byte();
      value += (b & 0x7f) * 2 ** (7 * i);
      if (b < 0x80) {
        if (value > MAX_U32) fail("LEB128 integer exceeds 32 bits");
        return value;
      }
    }
    fail("LEB128 integer exceeds 5 bytes");
    return 0;
  };
  const signedLeb = (bits: 32 | 64) => {
    const last = Math.ceil(bits / 7) - 1;
    const signBit = bits - 7 * last - 1;
    for (let i = 0; i <= last; i += 1) {
      const b = byte();
      if (b >= 0x80) continue;
      const sign = b >> signBit;
      if (i === last && sign !== 0 && sign !== 0x7f >> signBit)
        fail(`signed LEB128 integer exceeds ${String(bits)} bits`);
      return;
    }
    fail(`signed LEB128 integer exceeds ${String(last + 1)} bytes`);
  };
  const vector = (item: () => void) => {
    const count = u32();
    for (let i = 0; i < count && problem === undefined; i += 1) item();
  };
  const name = (): string => {
    const length = u32();
    const start = pos;
    skip(length);
    if (problem !== undefined) return "";
    const decoded = Result.try(() => UTF8.decode(bytes.subarray(start, pos)));
    if (Result.isSuccess(decoded)) return decoded.success;
    fail("name is not UTF-8");
    return "";
  };
  const valueType = (): C.WasmValueType =>
    require(VALUE_TYPES.get(byte()), "unsupported value type") ?? "i32";
  const referenceType = (): C.WasmReferenceType =>
    require(REFERENCE_TYPES.get(byte()), "unsupported reference type") ??
    "funcref";
  const valueTypes = (): ReadonlyArray<C.WasmValueType> => {
    const out: Array<C.WasmValueType> = [];
    vector(() => out.push(valueType()));
    return out;
  };
  const limits = (ceiling: number) => {
    const flag = byte();
    if (flag > 1) fail("unsupported limits");
    const minimum = u32();
    const maximum = flag === 1 ? u32() : ceiling;
    if (maximum > ceiling) fail("limits exceed ceiling");
    if (minimum > maximum) fail("invalid limits");
  };
  const funcType = (): FuncType => {
    if (byte() !== 0x60) fail("unsupported type form");
    return { _tag: "func", params: valueTypes(), results: valueTypes() };
  };
  const typeUse = (): FuncType =>
    require(types[u32()], "type index out of bounds") ?? {
      _tag: "func",
      params: [],
      results: [],
    };
  const tableType = (): TableType => {
    const element = referenceType();
    limits(MAX_U32);
    return { _tag: "table", element };
  };
  const memoryType = (): C.WasmExternType => {
    limits(MAX_PAGES);
    return { _tag: "memory" };
  };
  const globalType = (): GlobalType => {
    const value = valueType();
    const mutability = byte();
    if (mutability > 1) fail("invalid global mutability");
    return { _tag: "global", value, mutable: mutability === 1 };
  };
  const constantOperand = (
    opcode: number,
    stack: Array<C.WasmValueType>
  ): C.WasmValueType | undefined => {
    if (opcode === 0x41) {
      signedLeb(32);
      return "i32";
    }
    if (opcode === 0x42) {
      signedLeb(64);
      return "i64";
    }
    if (opcode === 0x43) {
      skip(4);
      return "f32";
    }
    if (opcode === 0x44) {
      skip(8);
      return "f64";
    }
    if (opcode === 0xfd && u32() === 12) {
      skip(16);
      return "v128";
    }
    if (opcode === 0xd0) return referenceType();
    if (opcode === 0xd2 && funcs[u32()] !== undefined) return "funcref";
    if (opcode === 0x23) {
      const source = globals[u32()];
      return source?.mutable === false ? source.value : undefined;
    }
    const operand = ARITHMETIC.get(opcode);
    return stack.pop() === operand && stack.pop() === operand
      ? operand
      : undefined;
  };
  const constantExpression = (expected: C.WasmValueType) => {
    const stack: Array<C.WasmValueType> = [];
    for (
      let opcode = byte();
      opcode !== 0x0b && problem === undefined;
      opcode = byte()
    ) {
      const pushed = require(constantOperand(
        opcode,
        stack
      ), "unsupported constant expression");
      if (pushed !== undefined) stack.push(pushed);
    }
    if (stack.length !== 1 || stack[0] !== expected)
      fail("constant expression type mismatch");
  };
  const externImport = (): C.WasmExternType | undefined => {
    const kind = byte();
    if (kind === 0) {
      const type = typeUse();
      funcs.push(type);
      return type;
    }
    if (kind === 1) {
      const type = tableType();
      tables.push(type);
      return type;
    }
    if (kind === 2) {
      const type = memoryType();
      memories.push(type);
      return type;
    }
    if (kind === 3) {
      const type = globalType();
      globals.push(type);
      return type;
    }
    return undefined;
  };
  const codeBody = () => {
    const size = u32();
    if (size > end - pos) {
      fail("code body exceeds section");
      return;
    }
    const sectionEnd = end;
    end = pos + size;
    vector(() => {
      u32();
      valueType();
    });
    if (bytes[end - 1] !== 0x0b) fail("unterminated code body");
    pos = end;
    end = sectionEnd;
    bodies += 1;
  };
  const readers = new Map<number, () => void>([
    [1, () => vector(() => types.push(funcType()))],
    [
      2,
      () =>
        vector(() => {
          const symbol = { module: name(), name: name() };
          const type = require(externImport(), "unsupported import kind");
          if (type !== undefined) imports.push({ ...symbol, type });
        }),
    ],
    [
      3,
      () =>
        vector(() => {
          funcs.push(typeUse());
          definedFuncs += 1;
        }),
    ],
    [4, () => vector(() => tables.push(tableType()))],
    [5, () => vector(() => memories.push(memoryType()))],
    [
      6,
      () =>
        vector(() => {
          const type = globalType();
          constantExpression(type.value);
          globals.push(type);
        }),
    ],
    [
      7,
      () =>
        vector(() => {
          const symbol = name();
          const kind = byte();
          let space: ReadonlyArray<C.WasmExternType> | undefined;
          if (kind === 0) space = funcs;
          else if (kind === 1) space = tables;
          else if (kind === 2) space = memories;
          else if (kind === 3) space = globals;
          const type = require(space?.[u32()], "export index out of bounds");
          if (exports.has(symbol)) fail("duplicate export name");
          if (type !== undefined) exports.set(symbol, type);
        }),
    ],
    [
      8,
      () => {
        const start = funcs[u32()];
        if (start?.params.length !== 0 || start.results.length !== 0)
          fail("invalid start function");
      },
    ],
    [10, () => vector(codeBody)],
  ]);

  if (!Arr.every(PREAMBLE, (expected) => byte() === expected))
    return Result.fail("invalid WASM magic or version");
  let rank = -1;
  while (pos < bytes.length && problem === undefined) {
    end = bytes.length;
    const id = byte();
    const size = u32();
    if (size > bytes.length - pos) {
      fail("section exceeds input");
      break;
    }
    end = pos + size;
    if (id === 0) {
      name();
      pos = end;
      continue;
    }
    const next = SECTION_ORDER.indexOf(id);
    if (next <= rank) fail("unknown, duplicate, or misordered section");
    rank = next;
    const read = readers.get(id);
    if (read === undefined) pos = end;
    else read();
    if (pos !== end) fail("section size mismatch");
  }
  if (bodies !== definedFuncs) fail("function and code counts differ");
  return problem === undefined
    ? Result.succeed({
        imports,
        exports: Arr.map([...exports], ([symbol, type]) => ({
          name: symbol,
          type,
        })),
      })
    : Result.fail(problem);
};

const renderType = (type: C.WasmExternType): string => {
  if (type._tag === "func")
    return `func(${Arr.join(type.params, ",")})->(${Arr.join(type.results, ",")})`;
  if (type._tag === "table") return `table(${type.element})`;
  if (type._tag === "global")
    return `global(${type.mutable ? "mut " : ""}${type.value})`;
  return "memory";
};

const sameValueTypes = (
  a: ReadonlyArray<C.WasmValueType>,
  b: ReadonlyArray<C.WasmValueType>
): boolean => {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i += 1) if (a[i] !== b[i]) return false;
  return true;
};

const sameExternType = (a: C.WasmExternType, b: C.WasmExternType): boolean => {
  if (a === b) return true;
  if (a._tag !== b._tag) return false;
  if (a._tag === "func" && b._tag === "func")
    return (
      sameValueTypes(a.params, b.params) && sameValueTypes(a.results, b.results)
    );
  if (a._tag === "table" && b._tag === "table") return a.element === b.element;
  if (a._tag === "global" && b._tag === "global")
    return a.value === b.value && a.mutable === b.mutable;
  return true;
};

const closeSymbols = (i: {
  readonly side: "import" | "export";
  readonly declared: ReadonlyArray<readonly [string, C.WasmExternType]>;
  readonly observed: ReadonlyArray<readonly [string, C.WasmExternType]>;
}): ReadonlyArray<C.WasmAbiFinding> => {
  const declared = new Map(i.declared);
  const observed = new Map(i.observed);
  const findings: Array<C.WasmAbiFinding> = [];
  for (const [symbol, type] of observed) {
    const wanted = declared.get(symbol);
    if (wanted !== undefined && sameExternType(wanted, type)) continue;
    const expected = wanted === undefined ? "absent" : renderType(wanted);
    const actual = renderType(type);
    if (expected !== actual)
      findings.push({
        code:
          wanted === undefined
            ? `undeclared-${i.side}`
            : `${i.side}-type-mismatch`,
        symbol,
        expected,
        actual,
      });
  }
  for (const [symbol, type] of declared)
    if (!observed.has(symbol))
      findings.push({
        code: `missing-${i.side}`,
        symbol,
        expected: renderType(type),
        actual: "absent",
      });
  return findings;
};

const importEntry = (x: C.WasmAbiImport) =>
  [C.wasmImportSymbol(x), x.type] as const;
const exportEntry = (x: C.WasmAbiExport) => [x.name, x.type] as const;

export const checkWasmAbi = (i: {
  readonly bytes: Uint8Array;
  readonly abi?: C.WasmAbiSpec | undefined;
}): C.WasmAbiVerdict => {
  const verdict = (findings: ReadonlyArray<C.WasmAbiFinding>) => ({
    schemaVersion: C.WASM_ABI_SCHEMA_VERSION,
    accepted: findings.length === 0,
    findings,
  });
  const inspected = inspectWasmInterface(i.bytes);
  if (Result.isFailure(inspected))
    return verdict([
      {
        code: "malformed-binary",
        symbol: "module",
        expected: "supported WASM module",
        actual: inspected.failure,
      },
    ]);
  const { imports, exports } = inspected.success;
  const seenImports = new Set<string>();
  const duplicateImports: Array<C.WasmAbiFinding> = [];
  const observedImports: Array<readonly [string, C.WasmExternType]> = [];
  for (const imp of imports) {
    const symbol = C.wasmImportSymbol(imp);
    if (seenImports.has(symbol))
      duplicateImports.push({
        code: "duplicate-import" as const,
        symbol,
        expected: "one import",
        actual: "repeated import",
      });
    else seenImports.add(symbol);
    observedImports.push([symbol, imp.type]);
  }
  return verdict([
    ...duplicateImports,
    ...closeSymbols({
      side: "import",
      declared: Arr.map(i.abi?.imports ?? [], importEntry),
      observed: observedImports,
    }),
    ...(i.abi === undefined
      ? []
      : closeSymbols({
          side: "export",
          declared: Arr.map(i.abi.exports, exportEntry),
          observed: Arr.map(exports, exportEntry),
        })),
  ]);
};

export const formatWasmAbiFindings = (verdict: C.WasmAbiVerdict): string =>
  Arr.join(
    Arr.map(
      verdict.findings,
      (f) => `${f.code} ${f.symbol}: expected ${f.expected}, found ${f.actual}`
    ),
    "; "
  );
