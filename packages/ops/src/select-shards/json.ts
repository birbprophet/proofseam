import type { JsonRec, JsonValue, SourceTree } from "./types.ts";

export const parseStrictJson = (input: string): JsonValue => {
  let i = 0;
  const len = input.length;
  const skipWs = (): void => {
    while (i < len) {
      const ch = input.charCodeAt(i);
      if (ch === 0x20 || ch === 0x09 || ch === 0x0a || ch === 0x0d) i += 1;
      else break;
    }
  };
  const expect = (ch: string): void => {
    if (input[i] !== ch) throw new Error(`expected '${ch}' at offset ${i}`);
    i += 1;
  };
  const parseHex4 = (): number => {
    const slice = input.slice(i, i + 4);
    if (!/^[0-9a-fA-F]{4}$/u.test(slice))
      throw new Error(`invalid unicode escape at offset ${i}`);
    i += 4;
    return Number.parseInt(slice, 16);
  };
  const parseString = (): string => {
    expect('"');
    let out = "";
    while (i < len) {
      const code = input.charCodeAt(i);
      if (code === 0x22) {
        i += 1;
        return out;
      }
      if (code < 0x20)
        throw new Error(`unescaped control character at offset ${i}`);
      if (code === 0x5c) {
        i += 1;
        const esc = input[i];
        i += 1;
        if (esc === '"' || esc === "\\" || esc === "/") out += esc;
        else if (esc === "b") out += "\b";
        else if (esc === "f") out += "\f";
        else if (esc === "n") out += "\n";
        else if (esc === "r") out += "\r";
        else if (esc === "t") out += "\t";
        else if (esc === "u") {
          const unit = parseHex4();
          if (unit >> 10 === 0x36) {
            if (input[i] !== "\\" || input[i + 1] !== "u")
              throw new Error(`missing low surrogate at offset ${i}`);
            i += 2;
            const low = parseHex4();
            if (low >> 10 !== 0x37)
              throw new Error(`invalid low surrogate at offset ${i}`);
            out += String.fromCharCode(unit, low);
          } else if (unit >> 10 === 0x37) {
            throw new Error(`unexpected low surrogate at offset ${i}`);
          } else {
            out += String.fromCharCode(unit);
          }
        } else {
          throw new Error(`invalid escape at offset ${i}`);
        }
      } else {
        out += input[i] ?? "";
        i += 1;
      }
    }
    throw new Error("unterminated string");
  };
  const parseNumber = (): number => {
    const rest = input.slice(i);
    const match = /^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/u.exec(rest);
    if (match === null) throw new Error(`invalid number at offset ${i}`);
    i += match[0].length;
    const value = Number(match[0]);
    if (!Number.isFinite(value))
      throw new Error(`non-finite number at offset ${i}`);
    return value;
  };
  const parseLiteral = (
    text: string,
    value: null | boolean
  ): null | boolean => {
    if (!input.startsWith(text, i))
      throw new Error(`unexpected token at offset ${i}`);
    i += text.length;
    return value;
  };
  const parseValue = (depth: number): JsonValue => {
    if (depth > 64) throw new Error("json nesting too deep");
    skipWs();
    const ch = input[i];
    if (ch === "{") {
      i += 1;
      const entries = new Map<string, JsonValue>();
      skipWs();
      if (input[i] === "}") {
        i += 1;
        return {};
      }
      for (;;) {
        skipWs();
        const key = parseString();
        if (key === "__proto__" || entries.has(key))
          throw new Error(`invalid or duplicate json key: ${key}`);
        skipWs();
        expect(":");
        entries.set(key, parseValue(depth + 1));
        skipWs();
        if (input[i] === "}") {
          i += 1;
          return Object.fromEntries(entries);
        }
        expect(",");
      }
    }
    if (ch === "[") {
      i += 1;
      const arr: Array<JsonValue> = [];
      skipWs();
      if (input[i] === "]") {
        i += 1;
        return arr;
      }
      for (;;) {
        arr.push(parseValue(depth + 1));
        skipWs();
        if (input[i] === "]") {
          i += 1;
          return arr;
        }
        expect(",");
      }
    }
    if (ch === '"') return parseString();
    if (ch === "t") return parseLiteral("true", true);
    if (ch === "f") return parseLiteral("false", false);
    if (ch === "n") return parseLiteral("null", null);
    return parseNumber();
  };
  const result = parseValue(0);
  skipWs();
  if (i !== len) throw new Error(`trailing json content at offset ${i}`);
  return result;
};

export const isRecord = (v: unknown): v is JsonRec =>
  v !== null && typeof v === "object" && !Array.isArray(v);

export const parseTexts = (
  input: string,
  width: number
): ReadonlyArray<ReadonlyArray<string>> => {
  const rows = parseStrictJson(input);
  if (!Array.isArray(rows)) throw new Error("expected module rows");
  return rows.map((row: unknown) => {
    const texts: ReadonlyArray<unknown> = Array.isArray(row) ? row : [];
    const strings = texts.filter((text) => typeof text === "string");
    if (strings.length < width || strings.length !== texts.length)
      throw new Error("invalid module row");
    return strings;
  });
};

export const canonicalJsonValue = (value: unknown): string => {
  if (value === null || typeof value !== "object") return JSON.stringify(value);
  if (Array.isArray(value))
    return `[${value.map(canonicalJsonValue).join(",")}]`;
  const rec: JsonRec = isRecord(value) ? value : {};
  const entries = Object.keys(rec)
    .sort()
    .map((key) => `${JSON.stringify(key)}:${canonicalJsonValue(rec[key])}`);
  return `{${entries.join(",")}}`;
};

export const breakIdentity = (raw: unknown): string | undefined => {
  if (!isRecord(raw)) return undefined;
  const file = raw["file"];
  const find = raw["find"];
  const replace = raw["replace"];
  if (
    typeof file !== "string" ||
    typeof find !== "string" ||
    typeof replace !== "string"
  )
    return undefined;
  return JSON.stringify([file, find, replace]);
};

export const readJsonObjectPaths = (
  tree: SourceTree,
  file: string,
  field: string,
  isUnsafePath: (f: unknown) => boolean,
  key = "path"
): ReadonlyArray<string> => {
  if (!tree.files.has(file)) return [];
  const parsed = parseStrictJson(tree.read(file));
  if (!isRecord(parsed)) throw new Error(`${file} must be a JSON object`);
  const list = parsed[field];
  if (list === undefined) return [];
  if (!Array.isArray(list))
    throw new Error(`${file}.${field} must be an array`);
  return list.map((item) => {
    if (
      !isRecord(item) ||
      typeof item[key] !== "string" ||
      isUnsafePath(item[key])
    )
      throw new Error(`invalid ${file}.${field} entry`);
    return item[key];
  });
};
