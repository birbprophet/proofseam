import {
  breakIdentity,
  canonicalJsonValue,
  isRecord,
  parseStrictJson,
} from "./json.ts";
import type { FormalSuite, JsonRec } from "./types.ts";

export interface SpecsHooks {
  readonly putTrigger: (p: unknown, triggers: Set<string>) => void;
  readonly isBlankKilledBy: (killedBy: string) => boolean;
  readonly buildSuite: (
    path: string,
    breaks: unknown,
    inputs: ReadonlySet<string>
  ) => FormalSuite;
}

const checkKeys = (obj: JsonRec, allowed: ReadonlyArray<string>): void => {
  for (const key of Object.keys(obj)) {
    if (!allowed.includes(key)) throw new Error(`unexpected key: ${key}`);
  }
};

export const parseSpecsTriggersImpl = (
  raw: unknown,
  hooks: SpecsHooks
): Set<string> => {
  const triggers = new Set<string>();
  const putTriggers = (arr: unknown): void => {
    if (!Array.isArray(arr)) throw new Error("expected trigger array");
    for (const p of arr) hooks.putTrigger(p, triggers);
  };
  if (!isRecord(raw)) throw new Error("specs.json must be an object");
  checkKeys(raw, ["critical", "specs", "mbt"]);
  if (raw["critical"] !== undefined) putTriggers(raw["critical"]);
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
      hooks.putTrigger(entryPath, triggers);
      if (!isRecord(entry))
        throw new Error(`${group}.${entryPath} must be object`);
      checkKeys(entry, entryKeys);
      if (entry["covers"] !== undefined) putTriggers(entry["covers"]);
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
        hooks.putTrigger(conform["trace"], triggers);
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
        hooks.putTrigger(twin["path"], triggers);
      }
      const synced = entry["synced"];
      if (synced !== undefined) {
        if (!isRecord(synced)) throw new Error("synced must be an object");
        for (const syncedPath of Object.keys(synced))
          hooks.putTrigger(syncedPath, triggers);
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
            (typeof killedBy !== "string" || hooks.isBlankKilledBy(killedBy))
          )
            throw new Error("killedBy must be a non-blank string");
          hooks.putTrigger(brk["file"], triggers);
        }
      }
    }
  }
  return triggers;
};

export const twinInputsOfImpl = (
  raw: unknown,
  parseSpecsTriggers: (raw: unknown) => Set<string>
): ReadonlySet<string> => {
  if (!isRecord(raw) || !isRecord(raw["specs"])) return new Set();
  const specs = Object.fromEntries(
    Object.entries(raw["specs"]).filter(
      ([, entry]) => isRecord(entry) && entry["twinTestRef"] !== undefined
    )
  );
  return parseSpecsTriggers({ specs });
};

export const parseFormalSuitesImpl = (
  raw: unknown,
  parseSpecsTriggers: (raw: unknown) => Set<string>,
  hooks: SpecsHooks
): ReadonlyArray<FormalSuite> => {
  parseSpecsTriggers(raw);
  const mbt = isRecord(raw) ? raw["mbt"] : undefined;
  if (!isRecord(mbt)) return [];
  return Object.entries(mbt).map(([path, entry]) => {
    const inputs = parseSpecsTriggers({ mbt: { [path]: entry } });
    const breaks = isRecord(entry) ? entry["breaks"] : undefined;
    return hooks.buildSuite(path, breaks, inputs);
  });
};

export const closeTriggers = ({
  triggers,
  suites,
}: {
  readonly triggers: ReadonlySet<string>;
  readonly suites: ReadonlyArray<FormalSuite>;
}): ReadonlySet<string> =>
  new Set([
    ...triggers,
    ...suites.flatMap(({ inputs, closure }) => [...(closure ?? inputs)]),
  ]);

export const diffSpecsJsonImpl = (
  {
    baseRaw,
    headRaw,
  }: {
    readonly baseRaw: string;
    readonly headRaw: string;
  },
  parseSpecsTriggers: (raw: unknown) => Set<string>
): { readonly affectedSuites: ReadonlyArray<string> } | undefined => {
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
