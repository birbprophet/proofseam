import { execFileSync } from "node:child_process";
import { appendFileSync, readFileSync, realpathSync } from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";

export const ALL_SHARDS: ReadonlyArray<string> = Object.freeze([
  "formal",
  "lean",
  "rust",
  "packages",
  "core-mbt",
]);

const FAIL = new Set<string>([
  "bun.lock",
  "toolchain.manifest.json",
  ".node-version",
  ".github/workflows/ready.yml",
  ".github/scripts/select-shards.ts",
  "specs.json",
  "lean/lakefile.toml",
  "lean/lake-manifest.json",
  "lean/lean-toolchain",
  "rust/Cargo.lock",
  "rust-toolchain.toml",
  "packages/core/src/index.ts",
  "packages/core/src/mem.ts",
]);

const FAIL_BASENAME =
  /(^|\/)(package\.json|tsconfig[^/]*\.json|vite\.config\.ts|Cargo\.toml)$/u;

const BAD_GLOB = /[*?[\]{}!#]/u;

export const FORMAL_SHARD_TARGET_SECONDS = 220;
export const CORE_SHARD_COUNT = 2;

const SPLIT_SUFFIX = /-\d+(?=(?:-mbt|\.mbt|-mutants)\.test\.ts$)/u;
const SUITE_START_SECONDS = 1;
const DEFAULT_RUN_SECONDS = 0.7;
const RUN_SECONDS: ReadonlyMap<string, number> = new Map([
  ["apps/web/test/deploy-preflight-mbt.test.ts", 1.2],
  ["packages/cli/test/contract-lock-self-mbt.test.ts", 3.7],
  ["packages/cli/test/dogfood-lake-mbt.test.ts", 0.4],
  ["packages/cli/test/dogfood-seal-mbt.test.ts", 1.2],
  ["packages/cli/test/dogfood-statements-mbt.test.ts", 1.1],
  ["packages/cli/test/base-statements.mbt.test.ts", 24],
  ["packages/cli/test/empty-check.mbt.test.ts", 10],
  ["packages/cli/test/empty-run.mbt.test.ts", 16],
  ["packages/cli/test/merge-base-mbt.test.ts", 2.2],
  ["packages/cli/test/verify-assay-check-integration-mbt.test.ts", 25],
  ["packages/cli/test/verify-assay-integration-mbt.test.ts", 28],
  ["packages/core/test/realize/sdf-equiv.test.ts", 1.3],
  ["packages/core/test/verifier/anti-theater-mint-mbt.test.ts", 18],
  ["packages/core/test/verifier/assay-discovery-mbt.test.ts", 12],
  ["packages/core/test/verifier/assay-emitter-integration-mbt.test.ts", 32],
  ["packages/core/test/verifier/assay-libs-mbt.test.ts", 5],
  ["packages/core/test/verifier/assay-universality-mbt.test.ts", 13],
  ["packages/core/test/verifier/axiom-closure-mbt.test.ts", 11],
  ["packages/core/test/verifier/axiom-types.mbt.test.ts", 11],
  ["packages/core/test/verifier/choice-spec.mbt.test.ts", 13],
  ["packages/core/test/verifier/choice-target.mbt.test.ts", 17],
  ["packages/core/test/verifier/closure-budget-show.mbt.test.ts", 31],
  ["packages/core/test/verifier/closure-budget.mbt.test.ts", 28],
  ["packages/core/test/verifier/decidable-audit.mbt.test.ts", 11],
  ["packages/core/test/verifier/driver-cache-mbt.test.ts", 5.5],
  ["packages/core/test/verifier/forbidden-closure.mbt.test.ts", 9],
  ["packages/core/test/verifier/forbidden-seam.mbt.test.ts", 30],
  ["packages/core/test/verifier/generated-entry.mbt.test.ts", 8],
  ["packages/core/test/verifier/kcheck-arena-mutants.test.ts", 2],
  ["packages/core/test/verifier/kcheck-conformance-mutants.test.ts", 5],
  ["packages/core/test/verifier/kcheck-realize-mbt.test.ts", 5.5],
  ["packages/core/test/verifier/kcheck-rules-mutants.test.ts", 6.5],
  ["packages/core/test/verifier/kcheck-session-mutants.test.ts", 2],
  ["packages/core/test/verifier/kcheck-whnf-mutants.test.ts", 1.5],
  ["packages/core/test/verifier/lean-options.mbt.test.ts", 10],
  ["packages/core/test/verifier/meta-compare.mbt.test.ts", 10],
  ["packages/core/test/verifier/meta-deps.mbt.test.ts", 20],
  ["packages/core/test/verifier/meta-inert.mbt.test.ts", 4],
  ["packages/core/test/verifier/meta-provenance.mbt.test.ts", 20],
  ["packages/core/test/verifier/meta-source.mbt.test.ts", 18],
  ["packages/core/test/verifier/module-graph.mbt.test.ts", 18],
  ["packages/core/test/verifier/olean-boundary.mbt.test.ts", 18],
  ["packages/core/test/verifier/olean-extension-mbt.test.ts", 3.3],
  ["packages/core/test/verifier/olean-hostile.mbt.test.ts", 22],
  ["packages/core/test/verifier/olean-parts.mbt.test.ts", 10],
  ["packages/core/test/verifier/olean-reuse.mbt.test.ts", 21],
  ["packages/core/test/verifier/olean-root-pins.mbt.test.ts", 20],
  ["packages/core/test/verifier/olean-roots.mbt.test.ts", 28],
  ["packages/core/test/verifier/premise-enumeration.mbt.test.ts", 9.5],
  ["packages/core/test/verifier/simp-entry.mbt.test.ts", 11],
  ["packages/core/test/verifier/statement-closure.mbt.test.ts", 20],
  ["packages/core/test/verifier/type-def-budget-mbt.test.ts", 13],
  ["packages/core/test/verifier/vacuity-abort-mbt.test.ts", 11],
  ["packages/core/test/verifier/vacuity-premise-mbt.test.ts", 7.4],
  ["packages/core/test/witness/obligation-tautology.mbt.test.ts", 1.1],
]);

type JsonValue =
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonValue>
  | { readonly [key: string]: JsonValue };

const parseStrictJson = (input: string): JsonValue => {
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

const isRecord = (v: unknown): v is Readonly<Record<string, unknown>> =>
  v !== null && typeof v === "object" && !Array.isArray(v);

export const isUnsafePath = (f: unknown): boolean =>
  typeof f !== "string" ||
  f.length === 0 ||
  f.startsWith("/") ||
  f.startsWith("./") ||
  f.includes("\\") ||
  /[\r\n]/u.test(f) ||
  f.split("/").includes("..");

const checkKeys = (
  obj: Readonly<Record<string, unknown>>,
  allowed: ReadonlyArray<string>
): void => {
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
        group === "mbt" &&
        timeoutSeconds !== undefined &&
        (typeof timeoutSeconds !== "number" ||
          !Number.isInteger(timeoutSeconds) ||
          timeoutSeconds < 1 ||
          timeoutSeconds > 120)
      )
        throw new Error("invalid timeoutSeconds");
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
          checkKeys(brk, ["file", "find", "replace"]);
          putTrigger(brk["file"], triggers);
        }
      }
    }
  }
  return triggers;
};

const readSpecs = (filePath: string): unknown =>
  parseStrictJson(readFileSync(filePath, "utf8"));

export const loadSpecsTriggers = (filePath = "specs.json"): Set<string> =>
  parseSpecsTriggers(readSpecs(filePath));

export interface FormalSuite {
  readonly path: string;
  readonly breaks: number;
  readonly inputs: ReadonlySet<string>;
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

export const formalSuiteSeconds = ({
  path,
  breaks,
}: Pick<FormalSuite, "path" | "breaks">): number =>
  SUITE_START_SECONDS +
  (breaks + 1) *
    (RUN_SECONDS.get(path.replace(SPLIT_SUFFIX, "")) ?? DEFAULT_RUN_SECONDS);

export interface FormalShard {
  readonly slots: ReadonlyArray<number>;
  readonly total: number;
  readonly seconds: number;
}

export const packFormalShards = (
  suites: ReadonlyArray<FormalSuite>
): ReadonlyArray<FormalShard> => {
  const bySlot = (a: FormalSuite, b: FormalSuite): number => {
    if (a.breaks !== b.breaks) return b.breaks - a.breaks;
    return a.path < b.path ? -1 : 1;
  };
  const costs = [...suites].sort(bySlot).map((suite, index) => ({
    slot: index + 1,
    seconds: formalSuiteSeconds(suite),
  }));
  if (costs.length === 0) return [{ slots: [1], total: 1, seconds: 0 }];
  const work = costs.reduce((sum, { seconds }) => sum + seconds, 0);
  const bins = Array.from(
    {
      length: Math.min(
        costs.length,
        Math.ceil(work / FORMAL_SHARD_TARGET_SECONDS)
      ),
    },
    () => ({ slots: new Array<number>(), seconds: 0 })
  );
  for (const { slot, seconds } of costs.sort((a, b) => b.seconds - a.seconds)) {
    const lightest = bins.reduce((best, bin) =>
      bin.seconds < best.seconds ? bin : best
    );
    lightest.slots.push(slot);
    lightest.seconds += seconds;
  }
  return bins.map((bin) => ({ ...bin, total: costs.length }));
};

const under = (f: string, prefix: string): boolean =>
  f === prefix || f.startsWith(`${prefix}/`);
const below = (f: string, prefix: string): boolean =>
  f.startsWith(`${prefix}/`);

const routeFiles = (
  files: ReadonlyArray<unknown>,
  triggers: ReadonlySet<string>
): { readonly ids: ReadonlyArray<string>; readonly fullFormal: boolean } => {
  const selected = new Set<string>();
  let fullFormal = false;
  const add = (...ids: ReadonlyArray<string>): void => {
    for (const id of ids) selected.add(id);
  };
  for (const f of files) {
    if (
      typeof f !== "string" ||
      isUnsafePath(f) ||
      BAD_GLOB.test(f) ||
      FAIL.has(f) ||
      FAIL_BASENAME.test(f) ||
      under(f, ".github/workflows") ||
      under(f, ".semguard") ||
      under(f, "packages/core/src/contract")
    )
      return { ids: [...ALL_SHARDS], fullFormal: true };
    const lower = f.toLowerCase();
    if (
      triggers.has(f) ||
      lower.endsWith(".spock") ||
      lower.endsWith(".spec.json")
    ) {
      add("formal");
      if (lower.endsWith(".spock") || lower.endsWith(".spec.json"))
        fullFormal = true;
    }
    if (
      f === "packages/core/scripts/lean-check.ts" ||
      f === "packages/core/test/realize/sdf-equiv.test.ts"
    ) {
      add("lean");
      continue;
    }
    if (f === "packages/cli/test/package-smoke.test.ts") {
      add("packages");
      continue;
    }
    if (under(f, "examples/quickstart")) {
      add("core-mbt");
      continue;
    }
    if (
      under(f, "docs") ||
      under(f, "apps/web") ||
      under(f, "examples") ||
      (!f.includes("/") && f.endsWith(".md"))
    )
      continue;
    if (under(f, "packages/cli")) add("packages", "core-mbt");
    else if (
      below(f, "packages/core/src/realize") ||
      below(f, "packages/core/test/realize")
    )
      add("packages");
    else if (below(f, "packages/core/src/witness")) add("core-mbt", "packages");
    else if (below(f, "packages/core/test/witness")) add("core-mbt");
    else if (below(f, "packages/core/src/verifier"))
      add("core-mbt", "packages");
    else if (below(f, "packages/core/test/verifier")) add("core-mbt");
    else if (under(f, "formal")) {
      add("formal");
      fullFormal = true;
    } else if (under(f, "lean")) add("lean", "packages", "core-mbt");
    else if (under(f, "rust") || f === "deny.toml") {
      add("rust");
      if (under(f, "rust/proofseam-kcheck/tests")) {
        if (f === "rust/proofseam-kcheck/tests/conformance.jsonl") add("lean");
      } else {
        if (
          under(f, "rust/proofseam-kcheck") ||
          under(f, "rust/proofseam-kcheck-core")
        )
          add("core-mbt", "lean");
        else if (under(f, "rust/proofseam-core/src")) add("core-mbt");
      }
      if (under(f, "rust/proofseam-core")) add("packages", "lean");
    } else return { ids: [...ALL_SHARDS], fullFormal: true };
  }
  return {
    ids: ALL_SHARDS.filter((id) => selected.has(id)),
    fullFormal,
  };
};

export const selectShards = (input: {
  readonly files: ReadonlyArray<unknown>;
  readonly triggers: ReadonlySet<string>;
}): Array<string> => {
  const { files, triggers } = input;
  if (!Array.isArray(files) || files.length === 0) return [...ALL_SHARDS];
  return [...routeFiles(files, triggers).ids];
};

export interface SelectPlan {
  readonly ids: ReadonlyArray<string>;
  readonly fullFormal: boolean;
}

export const selectPlan = (input: {
  readonly files: ReadonlyArray<unknown>;
  readonly triggers: ReadonlySet<string>;
}): SelectPlan => {
  const { files, triggers } = input;
  if (!Array.isArray(files) || files.length === 0)
    return { ids: [...ALL_SHARDS], fullFormal: true };
  return routeFiles(files, triggers);
};

export interface SelectMatrixEntry {
  readonly id: `formal-${number}` | "lean" | `core-${number}` | "dogfood";
  readonly formal: boolean;
  readonly formal_scoped?: boolean;
  readonly formal_slots?: string;
  readonly formal_total?: number;
  readonly lean: boolean;
  readonly core_mbt: boolean;
  readonly core_shard?: string;
  readonly dogfood: boolean;
}

export interface SelectOutput {
  readonly matrix: ReadonlyArray<SelectMatrixEntry>;
  readonly has_shards: boolean;
  readonly packages: boolean;
  readonly rust: boolean;
  readonly payload: string;
}

export const buildSelectOutput = ({
  ids,
  fullFormal,
  suites,
  changed,
}: SelectPlan & {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly changed: ReadonlyArray<string>;
}): SelectOutput => {
  const selected = new Set(ids);
  if (fullFormal && !selected.has("formal"))
    throw new Error("full formal run must include formal shard");
  const matrix: Array<SelectMatrixEntry> = [];
  const lean = selected.has("lean");
  const core_mbt = selected.has("core-mbt");
  const idle = { formal: false, lean: false, core_mbt: false, dogfood: false };
  if (selected.has("formal")) {
    const affected = fullFormal
      ? suites
      : suites.filter(({ inputs }) => changed.some((file) => inputs.has(file)));
    for (const [position, shard] of packFormalShards(affected).entries())
      matrix.push({
        ...idle,
        id: `formal-${position + 1}`,
        formal: true,
        formal_scoped: !fullFormal,
        formal_slots: shard.slots.join(" "),
        formal_total: shard.total,
      });
  }
  if (lean) matrix.push({ ...idle, id: "lean", lean });
  if (core_mbt) {
    for (let index = 1; index <= CORE_SHARD_COUNT; index += 1)
      matrix.push({
        ...idle,
        id: `core-${index}`,
        core_mbt,
        core_shard: `${index}/${CORE_SHARD_COUNT}`,
      });
    matrix.push({ ...idle, id: "dogfood", dogfood: true });
  }
  const has_shards = matrix.length > 0;
  const packages = selected.has("packages");
  const rust = selected.has("rust");
  const payload = `matrix=${JSON.stringify(matrix)}\nhas_shards=${has_shards ? "true" : "false"}\npackages=${packages ? "true" : "false"}\nrust=${rust ? "true" : "false"}\n`;
  return { matrix, has_shards, packages, rust, payload };
};

export const runCli = (
  env: Readonly<Record<string, string | undefined>> = process.env
): void => {
  const event = env["EVENT_NAME"] ?? "";
  const base = env["BASE"] ?? "";
  const canDiff =
    (event === "pull_request" || event === "push") &&
    /^[0-9a-f]{40,64}$/iu.test(base) &&
    !/^0+$/u.test(base);
  const git = (args: ReadonlyArray<string>, trim = true): string => {
    const out = execFileSync("git", [...args], {
      encoding: "utf8",
      stdio: ["ignore", "pipe", "pipe"],
    });
    return trim ? out.trim() : out;
  };
  const suites = loadFormalSuites();
  let changed: ReadonlyArray<string> = [];
  let plan: SelectPlan = { ids: [...ALL_SHARDS], fullFormal: true };
  if (canDiff) {
    try {
      const mb = git(["merge-base", base, "HEAD"]);
      const sidecars = git(
        ["ls-tree", "-r", "-z", "--name-only", "HEAD"],
        false
      )
        .split("\0")
        .some((f) => f.toLowerCase().endsWith(".spec.json"));
      if (
        mb.length > 0 &&
        (event !== "push" || mb.toLowerCase() === base.toLowerCase()) &&
        !sidecars
      ) {
        changed = git(
          ["diff", "--name-only", "--no-renames", "-z", mb, "HEAD"],
          false
        )
          .split("\0")
          .filter((f) => f.length > 0);
        plan = selectPlan({
          files: changed,
          triggers: loadSpecsTriggers(),
        });
      }
    } catch {
      plan = { ids: [...ALL_SHARDS], fullFormal: true };
    }
  }
  const { payload } = buildSelectOutput({ ...plan, suites, changed });
  const out = env["GITHUB_OUTPUT"];
  if (out !== undefined && out !== "") appendFileSync(out, payload, "utf8");
  else process.stdout.write(payload);
};

const isMain = (): boolean => {
  const argv1 = process.argv[1];
  if (argv1 === undefined || argv1 === "") return false;
  try {
    return (
      realpathSync(resolve(argv1)) ===
      realpathSync(fileURLToPath(import.meta.url))
    );
  } catch {
    return false;
  }
};

if (isMain()) runCli();
