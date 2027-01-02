import { readFileSync } from "node:fs";
import { basename, dirname, posix, resolve } from "node:path";

import { BAD_GLOB } from "./weights.ts";

type JsonValue =
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonValue>
  | { readonly [key: string]: JsonValue };

const JSON_NUMBER = /-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/uy;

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
    let chunkStart = i;
    while (i < len) {
      const code = input.charCodeAt(i);
      if (code === 0x22) {
        const chunk = input.slice(chunkStart, i);
        i += 1;
        return out === "" ? chunk : out + chunk;
      }
      if (code < 0x20)
        throw new Error(`unescaped control character at offset ${i}`);
      if (code === 0x5c) {
        if (i > chunkStart) out += input.slice(chunkStart, i);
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
        chunkStart = i;
      } else {
        i += 1;
      }
    }
    throw new Error("unterminated string");
  };
  const parseNumber = (): number => {
    JSON_NUMBER.lastIndex = i;
    const match = JSON_NUMBER.exec(input);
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

type JsonVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonVal>
  | { readonly [key: string]: JsonVal };
type JsonRec = Readonly<Record<string, JsonVal>>;

export const isRecord = (v: unknown): v is JsonRec =>
  v !== null && typeof v === "object" && !Array.isArray(v);

export const isUnsafePath = (f: unknown): boolean =>
  typeof f !== "string" ||
  /[\\\p{Cc}]/u.test(f) ||
  f.split("/").some((part) => part === "" || part === "." || part === "..");

const checkKeys = (obj: JsonRec, allowed: ReadonlyArray<string>): void => {
  for (const key of Object.keys(obj)) {
    if (!allowed.includes(key)) throw new Error(`unexpected key: ${key}`);
  }
};

const putTrigger = (p: unknown, triggers: Set<string>): void => {
  if (typeof p !== "string" || isUnsafePath(p) || BAD_GLOB.test(p))
    throw new Error(`invalid trigger path: ${String(p)}`);
  triggers.add(p);
};

const putTriggers = (arr: unknown, triggers: Set<string>): void => {
  if (!Array.isArray(arr)) throw new Error("expected trigger array");
  for (const p of arr) putTrigger(p, triggers);
};

export const parseSpecsTriggers = (raw: unknown): Set<string> => {
  const triggers = new Set<string>();
  if (!isRecord(raw)) throw new Error("specs.json must be an object");
  checkKeys(raw, ["critical", "specs", "mbt"]);
  if (raw["critical"] !== undefined) putTriggers(raw["critical"], triggers);
  const groups: ReadonlyArray<readonly [string, ReadonlyArray<string>]> = [
    [
      "specs",
      [
        "covers",
        "mode",
        "minStates",
        "minStatesReason",
        "designOnly",
        "timeoutSeconds",
        "conform",
        "mutations",
        "twinTestRef",
        "synced",
      ],
    ],
    ["mbt", ["covers", "breaks", "timeoutSeconds"]],
  ];
  for (const [group, entryKeys] of groups) {
    const section = raw[group];
    if (section === undefined) continue;
    if (!isRecord(section)) throw new Error(`${group} must be an object`);
    for (const [entryPath, entry] of Object.entries(section)) {
      putTrigger(entryPath, triggers);
      if (!isRecord(entry))
        throw new Error(`${group}.${entryPath} must be object`);
      checkKeys(entry, entryKeys);
      if (entry["covers"] !== undefined) putTriggers(entry["covers"], triggers);
      const timeoutSeconds = entry["timeoutSeconds"];
      if (
        timeoutSeconds !== undefined &&
        (typeof timeoutSeconds !== "number" ||
          !Number.isInteger(timeoutSeconds) ||
          timeoutSeconds < 1 ||
          timeoutSeconds > 120)
      )
        throw new Error("invalid timeoutSeconds");
      const conform = entry["conform"];
      if (conform !== undefined) {
        if (!isRecord(conform)) throw new Error("invalid conform");
        checkKeys(conform, [
          "model",
          "trace",
          "maxHidden",
          "requireAllFields",
          "requireAllActions",
          "requireActions",
        ]);
        putTrigger(conform["trace"], triggers);
      }
      const mutations = entry["mutations"];
      if (mutations !== undefined) {
        if (!isRecord(mutations)) throw new Error("invalid mutations");
        checkKeys(mutations, ["model", "switches"]);
        const switches = mutations["switches"];
        if (!Array.isArray(switches) || switches.length === 0)
          throw new Error("invalid switches");
        for (const fault of switches) {
          if (!isRecord(fault)) throw new Error("invalid switch");
          checkKeys(fault, ["const", "violates"]);
          if (
            typeof fault["const"] !== "string" ||
            typeof fault["violates"] !== "string"
          )
            throw new Error("invalid mutation target");
        }
      }
      const twin = entry["twinTestRef"];
      if (twin !== undefined) {
        if (!isRecord(twin)) throw new Error("twinTestRef must be an object");
        checkKeys(twin, ["path", "test"]);
        putTrigger(twin["path"], triggers);
      }
      const synced = entry["synced"];
      if (synced !== undefined) {
        if (!isRecord(synced)) throw new Error("synced must be an object");
        for (const syncedPath of Object.keys(synced))
          putTrigger(syncedPath, triggers);
      }
      const breaks = entry["breaks"];
      if (breaks !== undefined) {
        if (!Array.isArray(breaks)) throw new Error("breaks must be an array");
        for (const brk of breaks) {
          if (!isRecord(brk)) throw new Error("break must be an object");
          checkKeys(brk, ["file", "find", "replace", "killedBy"]);
          const killedBy = brk["killedBy"];
          if (
            killedBy !== undefined &&
            (typeof killedBy !== "string" || killedBy.trim() === "")
          )
            throw new Error("killedBy must be a non-blank string");
          putTrigger(brk["file"], triggers);
        }
      }
    }
  }
  return triggers;
};

export const twinInputsOf = (raw: unknown): ReadonlySet<string> => {
  if (!isRecord(raw) || !isRecord(raw["specs"])) return new Set();
  const specs = Object.fromEntries(
    Object.entries(raw["specs"]).filter(
      ([, entry]) => isRecord(entry) && entry["twinTestRef"] !== undefined
    )
  );
  return parseSpecsTriggers({ specs });
};

const INCLUDE_PATH = /^(?!\/)[^\0\\]+\.json$/u;
const isJsonArray = (v: JsonVal): v is ReadonlyArray<JsonVal> =>
  Array.isArray(v);

const mergeSectionEntries = (input: {
  readonly file: string;
  readonly section: string;
  readonly owners: Map<string, string>;
  readonly dst: Map<string, JsonVal>;
  readonly src: JsonVal;
}): void => {
  if (input.src === undefined) return;
  if (!isRecord(input.src))
    throw new Error(`${input.file}: ${input.section} must be an object`);
  for (const [key, value] of Object.entries(input.src)) {
    const ownerKey = `${input.section} ${key}`;
    const owner = input.owners.get(ownerKey);
    if (owner !== undefined)
      throw new Error(
        `${input.file}: duplicate ${input.section} ${key}; in ${owner}`
      );
    input.owners.set(ownerKey, input.file);
    input.dst.set(key, value);
  }
};

export const resolveSpecsManifest = ({
  entry = "specs.json",
  readFile,
}: {
  readonly entry?: string;
  readonly readFile: (relPath: string) => string;
}): JsonRec => {
  const loaded = new Set<string>();
  const owners = new Map<string, string>();
  const critical: Array<JsonVal> = [];
  const specs = new Map<string, JsonVal>();
  const mbt = new Map<string, JsonVal>();
  const seenSections = new Set<"critical" | "specs" | "mbt">();

  const visit = (file: string, stack: ReadonlyArray<string>): void => {
    if (loaded.has(file)) return;
    loaded.add(file);
    const parsed = parseStrictJson(readFile(file));
    if (!isRecord(parsed)) throw new Error(`${file} must be an object`);
    checkKeys(parsed, ["includes", "critical", "specs", "mbt"]);
    const rawCritical = parsed["critical"];
    if (rawCritical !== undefined) {
      if (!isJsonArray(rawCritical))
        throw new Error(`${file}: critical must be an array`);
      seenSections.add("critical");
      for (const item of rawCritical) critical.push(item);
    }
    if (parsed["specs"] !== undefined) {
      seenSections.add("specs");
      mergeSectionEntries({
        file,
        section: "specs",
        owners,
        dst: specs,
        src: parsed["specs"],
      });
    }
    if (parsed["mbt"] !== undefined) {
      seenSections.add("mbt");
      mergeSectionEntries({
        file,
        section: "mbt",
        owners,
        dst: mbt,
        src: parsed["mbt"],
      });
    }
    const includes = parsed["includes"];
    if (includes === undefined) return;
    if (!isJsonArray(includes))
      throw new Error(`${file}: includes must be an array`);
    const seen = new Set<string>();
    const dir = posix.dirname(file);
    for (const inc of includes) {
      if (typeof inc !== "string" || !INCLUDE_PATH.test(inc) || seen.has(inc))
        throw new Error(
          `${file}: invalid include entry ${JSON.stringify(inc)}`
        );
      seen.add(inc);
      const target = posix.normalize(posix.join(dir, inc));
      if (
        posix.isAbsolute(target) ||
        target === ".." ||
        target.startsWith("../")
      )
        throw new Error(`${file}: includes "${inc}" outside root`);
      if (stack.includes(target) || target === file)
        throw new Error(`${file}: include cycle ${target}`);
      visit(target, [...stack, file]);
    }
  };

  visit(entry, []);
  return {
    ...(seenSections.has("critical") ? { critical } : {}),
    ...(seenSections.has("specs") ? { specs: Object.fromEntries(specs) } : {}),
    ...(seenSections.has("mbt") ? { mbt: Object.fromEntries(mbt) } : {}),
  };
};

export const readSpecs = (filePath: string): unknown => {
  const full = resolve(filePath);
  const rootDir = dirname(full);
  return resolveSpecsManifest({
    entry: basename(full),
    readFile: (rel) => readFileSync(resolve(rootDir, rel), "utf8"),
  });
};

export const loadSpecsTriggers = (filePath = "specs.json"): Set<string> =>
  parseSpecsTriggers(readSpecs(filePath));

export interface FormalSuite {
  readonly path: string;
  readonly breaks: number;
  readonly inputs: ReadonlySet<string>;
  readonly closure?: ReadonlySet<string>;
}

export const parseFormalSuites = (raw: unknown): ReadonlyArray<FormalSuite> => {
  parseSpecsTriggers(raw);
  const mbt = isRecord(raw) ? raw["mbt"] : undefined;
  if (!isRecord(mbt)) return [];
  return Object.entries(mbt).map(([path, entry]) => {
    const inputs = parseSpecsTriggers({ mbt: { [path]: entry } });
    const breaks = isRecord(entry) ? entry["breaks"] : undefined;
    return { path, breaks: Array.isArray(breaks) ? breaks.length : 0, inputs };
  });
};

export const loadFormalSuites = (
  filePath = "specs.json"
): ReadonlyArray<FormalSuite> => parseFormalSuites(readSpecs(filePath));

const canonicalJsonValue = (value: unknown): string => {
  if (value === null || typeof value !== "object") return JSON.stringify(value);
  if (Array.isArray(value))
    return `[${value.map(canonicalJsonValue).join(",")}]`;
  const rec: JsonRec = isRecord(value) ? value : {};
  const entries = Object.keys(rec)
    .sort()
    .map((key) => `${JSON.stringify(key)}:${canonicalJsonValue(rec[key])}`);
  return `{${entries.join(",")}}`;
};

const breakIdentity = (raw: unknown): string | undefined => {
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

export const diffSpecsJson = ({
  baseRaw,
  headRaw,
}: {
  readonly baseRaw: string;
  readonly headRaw: string;
}): { readonly affectedSuites: ReadonlyArray<string> } | undefined => {
  try {
    const base = parseStrictJson(baseRaw);
    const head = parseStrictJson(headRaw);
    parseSpecsTriggers(base);
    parseSpecsTriggers(head);
    if (!isRecord(base) || !isRecord(head)) return undefined;
    if (
      canonicalJsonValue(base["critical"] ?? []) !==
      canonicalJsonValue(head["critical"] ?? [])
    )
      return undefined;
    if (
      canonicalJsonValue(base["specs"] ?? {}) !==
      canonicalJsonValue(head["specs"] ?? {})
    )
      return undefined;
    const baseMbt = isRecord(base["mbt"]) ? base["mbt"] : {};
    const headMbt = isRecord(head["mbt"]) ? head["mbt"] : {};
    const affected = new Set<string>();
    for (const [suite, baseEntry] of Object.entries(baseMbt)) {
      if (!Object.hasOwn(headMbt, suite)) return undefined;
      const headEntry = headMbt[suite] ?? null;
      if (canonicalJsonValue(baseEntry) === canonicalJsonValue(headEntry))
        continue;
      if (!isRecord(baseEntry) || !isRecord(headEntry)) return undefined;
      const baseBreaks: ReadonlyArray<unknown> = Array.isArray(
        baseEntry["breaks"]
      )
        ? baseEntry["breaks"]
        : [];
      const headBreaks: ReadonlyArray<unknown> = Array.isArray(
        headEntry["breaks"]
      )
        ? headEntry["breaks"]
        : [];
      const headSet = new Set<string>();
      for (const brk of headBreaks) {
        const key = breakIdentity(brk);
        if (key === undefined) return undefined;
        headSet.add(key);
      }
      for (const brk of baseBreaks) {
        const key = breakIdentity(brk);
        if (key === undefined || !headSet.has(key)) return undefined;
      }
      affected.add(suite);
    }
    for (const suite of Object.keys(headMbt))
      if (!Object.hasOwn(baseMbt, suite)) affected.add(suite);
    if (affected.size === 0) return undefined;
    return { affectedSuites: [...affected].sort() };
  } catch {
    return undefined;
  }
};
