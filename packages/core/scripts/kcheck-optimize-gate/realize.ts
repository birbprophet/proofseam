import { existsSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { delimiter, join } from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  extractQualifiedRustFunctionNames,
  stripRustCfgTestItems,
  validateRustCrateScope,
} from "../../src/realize/index.ts";
import { type ProcResult, runProcSafe } from "../../src/realize/proc.ts";
import {
  compileLeanAsync,
  listLeanFiles,
} from "../../src/realize/rust-crate-lean.ts";
import { elanBin, isolatedTempRoot } from "../../src/realize/rust-guard.ts";
import { maskRustSource } from "../../src/realize/rust-syntax.ts";
import { findAeneasTools } from "../../src/realize/rust-toolchain.ts";

const CRATE = "proofseam_kcheck_core";
const CRATE_DIR = "rust/proofseam-kcheck-core";
const STEP_TIMEOUT_MS = 90_000;

export const PURE_MODULES = ["level", "policy", "nat"] as const;
export const SUPPORT_MODULES = ["limits", "table"] as const;
const MODULES: ReadonlyArray<string> = [...PURE_MODULES, ...SUPPORT_MODULES];

export interface RealizeContract {
  readonly translated: ReadonlyArray<string>;
  readonly extractedOnly: ReadonlyArray<string>;
  readonly externalAxioms: ReadonlyArray<string>;
}

export const KCHECK_REALIZE_CONTRACT: RealizeContract = {
  translated: [
    "level::hash_level",
    "level::impl::all_params_declared",
    "level::impl::burn",
    "level::impl::covers",
    "level::impl::exhausted",
    "level::impl::get_meta",
    "level::impl::is_always_zero",
    "level::impl::is_empty",
    "level::impl::is_nonzero",
    "level::impl::len",
    "level::impl::node_meta",
    "level::impl::refuel",
    "level::impl::struct_eq",
    "level::impl::zero",
    "nat::decimal_parse_cost",
    "nat::division_cost",
    "nat::impl::as_limbs",
    "nat::impl::bit_len",
    "nat::impl::cost",
    "nat::impl::from_u64",
    "nat::impl::is_zero",
    "nat::impl::named",
    "nat::impl::to_u64",
    "nat::quotient_limbs",
    "nat::split_u128",
    "policy::impl::standard",
    "policy::impl::strict",
  ],
  extractedOnly: [
    "level::hash_name",
    "level::impl::default",
    "level::impl::get",
    "level::impl::imax",
    "level::impl::intern",
    "level::impl::intern_name",
    "level::impl::intern_node",
    "level::impl::is_equiv",
    "level::impl::is_zero_equiv",
    "level::impl::leq",
    "level::impl::leq_normalized",
    "level::impl::leq_offset",
    "level::impl::lookup",
    "level::impl::max",
    "level::impl::mk_imax",
    "level::impl::mk_imax_normalized",
    "level::impl::mk_max",
    "level::impl::mk_max_normalized",
    "level::impl::new",
    "level::impl::normalize",
    "level::impl::normalize_node",
    "level::impl::param",
    "level::impl::rollback",
    "level::impl::subst_params",
    "level::impl::succ",
    "level::impl::with_limits",
    "level::impl::with_max_bytes",
    "nat::impl::add",
    "nat::impl::cmp",
    "nat::impl::default",
    "nat::impl::div_rem",
    "nat::impl::div_rem_u64",
    "nat::impl::fmt",
    "nat::impl::from",
    "nat::impl::from_limbs",
    "nat::impl::mul",
    "nat::impl::parse_decimal",
    "nat::impl::parse_decimal_canonical",
    "nat::impl::partial_cmp",
    "nat::impl::pred",
    "nat::impl::shl",
    "nat::impl::shl1_with_bit",
    "nat::impl::shr",
    "nat::impl::sub",
    "nat::impl::succ",
    "nat::parse_validated_digits",
    "nat::trim_leading_zeros",
    "policy::impl::allows_subset_of",
    "policy::impl::check_axiom",
    "policy::impl::custom",
    "policy::impl::fmt",
    "policy::impl::is_allowed",
    "policy::impl::with_allowed",
  ],
  externalAxioms: [
    "alloc::collections::btree::set::BTreeSet",
    "alloc::collections::btree::set::impl::insert",
    "alloc::collections::btree::set::impl::new",
    "alloc::vec::impl::as_slice",
    "alloc::vec::impl::pop",
    "core::convert::num::ptr_try_from_impls::impl::try_from",
    "core::mem::maybe_uninit::MaybeUninit",
    "core::num::impl::div_euclid",
    "core::num::impl::saturating_mul",
    "core::option::impl::branch",
    "core::option::impl::copied",
    "core::option::impl::eq",
    "core::option::impl::from_residual",
    "core::option::impl::map_or_else",
    "core::result::impl::ok",
    "core::slice::impl::last",
    "core::slice::raw::from_ref",
    "core::str::traits::impl::eq",
  ],
};

interface RealizeCheck {
  readonly name: string;
  readonly ok: boolean;
  readonly detail: string;
}

export interface RealizeReport {
  readonly ok: boolean;
  readonly checks: ReadonlyArray<RealizeCheck>;
}

const sorted = (xs: Iterable<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe(Arr.fromIterable(xs)), Order.String);
const without = (
  xs: ReadonlyArray<string>,
  ys: ReadonlyArray<string>
): ReadonlyArray<string> => {
  const drop = new Set(ys);
  return sorted(Arr.filter(xs, (x) => !drop.has(x)));
};
const emptyCheck = (
  name: string,
  bad: ReadonlyArray<string>
): RealizeCheck => ({
  name,
  ok: bad.length === 0,
  detail: bad.length === 0 ? "clean" : Arr.join(bad, ", "),
});
const reportOf = (checks: ReadonlyArray<RealizeCheck>): RealizeReport => ({
  ok: checks.length > 0 && Arr.every(checks, (c) => c.ok),
  checks,
});

const IMPURE_RE =
  /(?<!')\b(?:unsafe|extern|static|super|dyn|async|macro_rules|asm|global_asm|include|transmute|UnsafeCell|RefCell|OnceCell|Cell|Rc|Arc|Mutex|Atomic\w*)\b|\*\s*(?:const|mut)\b|\bcfg(?:_attr)?\b|\b(?:core|alloc)\s*::\s*(?:arch|cell|ffi|intrinsics|ptr|rc|sync|task)\b|\bstd\s*::/gu;
const CRATE_REF_RE = /\bcrate\s*::\s*(\{|\w+)/gu;

const crateRefs = (code: string): ReadonlyArray<string> =>
  Arr.map(
    Arr.fromIterable(Str.matchAll(CRATE_REF_RE)(code)),
    (hit) => hit[1] ?? ""
  );

interface ModuleScan {
  readonly functions: ReadonlyArray<string>;
  readonly impure: ReadonlyArray<string>;
  readonly refs: ReadonlyArray<string>;
  readonly present: boolean;
}

const scans = new Map<string, ModuleScan>();

const scanModule = (module: string, source: string): ModuleScan => {
  const key = `${module}\0${source}`;
  const known = scans.get(key);
  if (known !== undefined) return known;
  const stripped = stripRustCfgTestItems(source) ?? "";
  const code = maskRustSource({ src: stripped }) ?? "";
  const scan: ModuleScan = {
    functions: extractQualifiedRustFunctionNames({
      code: stripped,
      modulePath: [module],
    }),
    impure: sorted(
      Arr.map(Arr.fromIterable(Str.matchAll(IMPURE_RE)(code)), (hit) => hit[0])
    ),
    refs: crateRefs(code),
    present: Str.trim(code) !== "",
  };
  scans.set(key, scan);
  return scan;
};

export const checkPureModules = (input: {
  readonly sources: ReadonlyMap<string, string>;
  readonly contract?: RealizeContract | undefined;
}): RealizeReport => {
  const contract = input.contract ?? KCHECK_REALIZE_CONTRACT;
  const lib = input.sources.get("lib") ?? "";
  const scanned = Arr.map(MODULES, (module) => ({
    module,
    scan: scanModule(module, input.sources.get(module) ?? ""),
  }));
  const functions = Arr.flatMap(scanned, ({ module, scan }) =>
    Arr.contains(PURE_MODULES, module) ? [...scan.functions] : []
  );
  const claimed = [...contract.translated, ...contract.extractedOnly];
  const scopeError = validateRustCrateScope({ code: lib });
  const libCode = maskRustSource({ src: lib }) ?? "";
  return reportOf([
    {
      name: "crate-scope",
      ok: scopeError === undefined,
      detail: scopeError ?? "clean",
    },
    emptyCheck(
      "modules-present",
      Arr.map(
        Arr.filter(
          scanned,
          ({ module, scan }) =>
            !scan.present ||
            !new RegExp(`\\bmod\\s+${module}\\s*;`, "u").test(libCode)
        ),
        ({ module }) => module
      )
    ),
    emptyCheck(
      "pure-tokens",
      Arr.flatMap(scanned, ({ module, scan }) =>
        Arr.map(scan.impure, (token) => `${module}: ${token}`)
      )
    ),
    emptyCheck(
      "dependency-closure",
      Arr.flatMap(scanned, ({ module, scan }) =>
        Arr.map(
          without(scan.refs, MODULES),
          (target) => `${module} -> ${target}`
        )
      )
    ),
    emptyCheck("undisclosed-functions", without(functions, claimed)),
    emptyCheck("missing-functions", without(claimed, functions)),
    {
      name: "translated-per-module",
      ok: Arr.every(PURE_MODULES, (module) =>
        Arr.some(contract.translated, Str.startsWith(`${module}::`))
      ),
      detail: `${String(contract.translated.length)} translated, ${String(contract.extractedOnly.length)} extracted only`,
    },
    emptyCheck(
      "ambiguous-functions",
      Arr.filter(contract.translated, (name) =>
        Arr.contains(contract.extractedOnly, name)
      )
    ),
  ]);
};

const Llbc = Schema.Struct({
  has_errors: Schema.Boolean,
  translated: Schema.Struct({
    crate_name: Schema.String,
    item_names: Schema.Array(
      Schema.Struct({ key: Schema.Unknown, value: Schema.Unknown })
    ),
    fun_decls: Schema.Array(
      Schema.NullOr(
        Schema.Struct({
          def_id: Schema.Finite,
          item_meta: Schema.Struct({ has_errors: Schema.Boolean }),
          body: Schema.Unknown,
        })
      )
    ),
  }),
});
const decodeLlbc = Schema.decodeUnknownResult(Schema.fromJsonString(Llbc));
const isFunKey = Schema.is(Schema.Struct({ Fun: Schema.Finite }));
const isIdent = Schema.is(
  Schema.Struct({ Ident: Schema.Tuple([Schema.String, Schema.Finite]) })
);
const isImpl = Schema.is(Schema.Struct({ Impl: Schema.Unknown }));
const isBody = Schema.is(
  Schema.Union([
    Schema.Struct({ Structured: Schema.Unknown }),
    Schema.Struct({ Unstructured: Schema.Unknown }),
  ])
);
const isShared = Schema.is(Schema.Struct({ Deduplicated: Schema.Finite }));
const isNameNode = Schema.is(
  Schema.Struct({
    Value: Schema.Tuple([
      Schema.Finite,
      Schema.Struct({ parent: Schema.Unknown, elem: Schema.Unknown }),
    ]),
  })
);

const partName = (part: unknown): string => {
  if (isIdent(part)) return part.Ident[0];
  return isImpl(part) ? "impl" : "?";
};

const makeNameReader = () => {
  const seen = new Map<number, string>();
  const read = (name: unknown): string => {
    if (Array.isArray(name)) return Arr.join(Arr.map(name, partName), "::");
    if (name === null) return "";
    if (isShared(name)) return seen.get(name.Deduplicated) ?? "?";
    if (!isNameNode(name)) return "?";
    const [id, { elem, parent }] = name.Value;
    const prefix = read(parent);
    const path =
      prefix === "" ? partName(elem) : `${prefix}::${partName(elem)}`;
    seen.set(id, path);
    return path;
  };
  return read;
};

export const extractedFunctions = (
  rawLlbc: string
): ReadonlyArray<string> | undefined => {
  const decoded = decodeLlbc(rawLlbc);
  if (Result.isFailure(decoded)) return undefined;
  const { has_errors: hasErrors, translated } = decoded.success;
  if (hasErrors || translated.crate_name !== CRATE) return undefined;
  const read = makeNameReader();
  const names = new Map<number, string>();
  for (const { key, value } of translated.item_names) {
    const name = read(value);
    if (isFunKey(key)) names.set(key.Fun, name);
  }
  return sorted(
    Arr.flatMap(translated.fun_decls, (decl) => {
      if (decl === null || decl.item_meta.has_errors || !isBody(decl.body))
        return [];
      const name = names.get(decl.def_id) ?? "";
      return Str.startsWith(`${CRATE}::`)(name)
        ? [Str.slice(CRATE.length + 2)(name)]
        : [];
    })
  );
};

const collapseImpls = (path: string): string => {
  let depth = 0;
  let out = "";
  for (const char of path) {
    if (char === "{") {
      if (depth === 0) out += "impl";
      depth += 1;
    } else if (char === "}") depth -= 1;
    else if (depth === 0) out += char;
  }
  return out;
};

interface LeanTranslation {
  readonly definitions: ReadonlyArray<string>;
  readonly axioms: ReadonlyArray<string>;
}

const LEAN_ITEM_RE =
  /\/-- \[([^\n]+)\]:?\n(?:(?!-\/)[\s\S])*-\/\s*(?:@\[(?:"[^"]*"|[^\]"])*\]\s*)*(def|axiom)\b/gu;

const readLeanTranslation = (lean: string): LeanTranslation => {
  const items = Arr.map(
    Arr.fromIterable(Str.matchAll(LEAN_ITEM_RE)(lean)),
    (hit) => ({ path: collapseImpls(hit[1] ?? ""), kind: hit[2] ?? "" })
  );
  const named = (kind: string) =>
    Arr.map(
      Arr.filter(items, (item) => item.kind === kind),
      (item) => item.path
    );
  const documented = named("axiom");
  const total = Arr.fromIterable(Str.matchAll(/\baxiom\b/gu)(lean)).length;
  const escapes = sorted(
    Arr.map(
      Arr.fromIterable(
        Str.matchAll(/\b(?:sorry|admit|unsafe|native_decide)\b/gu)(lean)
      ),
      (hit) => hit[0]
    )
  );
  return {
    definitions: sorted(
      Arr.flatMap(named("def"), (path) =>
        Str.startsWith(`${CRATE}::`)(path)
          ? [Str.slice(CRATE.length + 2)(path)]
          : []
      )
    ),
    axioms: sorted([
      ...documented,
      ...escapes,
      ...(documented.length === total ? [] : ["unattributed axiom"]),
    ]),
  };
};

export interface RealizeEvidence {
  readonly charonCode: number;
  readonly aeneasCode: number;
  readonly leanCode: number;
  readonly llbc: string;
  readonly lean: string;
}

export const evaluateRealizeEvidence = (input: {
  readonly evidence: RealizeEvidence;
  readonly contract?: RealizeContract | undefined;
}): RealizeReport => {
  const { evidence } = input;
  const contract = input.contract ?? KCHECK_REALIZE_CONTRACT;
  const extracted = extractedFunctions(evidence.llbc);
  const lean = readLeanTranslation(evidence.lean);
  const exit = (name: string, code: number): RealizeCheck => ({
    name,
    ok: code === 0,
    detail: `exit ${String(code)}`,
  });
  return reportOf([
    exit("charon-extraction", evidence.charonCode),
    exit("aeneas-translation", evidence.aeneasCode),
    exit("lean-kernel", evidence.leanCode),
    {
      name: "llbc-complete",
      ok: extracted !== undefined && extracted.length > 0,
      detail:
        extracted === undefined
          ? "malformed or erroneous LLBC"
          : `${String(extracted.length)} function bodies`,
    },
    emptyCheck(
      "unextracted-functions",
      without(
        [...contract.translated, ...contract.extractedOnly],
        extracted ?? []
      )
    ),
    emptyCheck(
      "untranslated-functions",
      without(contract.translated, lean.definitions)
    ),
    emptyCheck(
      "undisclosed-axioms",
      without(lean.axioms, contract.externalAxioms)
    ),
    {
      name: "contract-nonempty",
      ok: contract.translated.length > 0,
      detail: `${String(contract.translated.length)} functions`,
    },
  ]);
};

export const readPureSources = (
  rootDir: string
): ReadonlyMap<string, string> => {
  const srcDir = join(rootDir, CRATE_DIR, "src");
  return new Map(
    Arr.flatMap(["lib", ...MODULES], (module) => {
      const file = join(srcDir, `${module}.rs`);
      return existsSync(file)
        ? [[module, readFileSync(file, "utf8")] as const]
        : [];
    })
  );
};

const charonPattern = (name: string): string =>
  `${CRATE}::${Str.replaceAll("::impl::", "::_::")(name)}`;

const readIf = (file: string): string =>
  existsSync(file) ? readFileSync(file, "utf8") : "";

const failure = (name: string, result: ProcResult): RealizeCheck => ({
  name,
  ok: false,
  detail: Str.takeRight(400)(Str.trim(`${result.stderr}\n${result.stdout}`)),
});

export const extractPureModules = (input: {
  readonly rootDir: string;
  readonly contract?: RealizeContract | undefined;
}): Effect.Effect<RealizeReport> => {
  const contract = input.contract ?? KCHECK_REALIZE_CONTRACT;
  const tools = findAeneasTools({ workspaceRoot: input.rootDir });
  if (tools === undefined)
    return Effect.succeed(
      reportOf([
        {
          name: "toolchain",
          ok: false,
          detail: "Charon/Aeneas toolchain unavailable",
        },
      ])
    );
  const extract = (
    stage: string,
    label: string,
    starts: ReadonlyArray<string>,
    extra: ReadonlyArray<string>
  ) => {
    const llbc = join(stage, `${label}.llbc`);
    return runProcSafe({
      cmd: tools.charon,
      args: [
        "cargo",
        "--preset=aeneas",
        `--dest-file=${llbc}`,
        ...Arr.flatMap(starts, (start) => ["--start-from", start]),
        ...extra,
        "--",
        "--locked",
        "--manifest-path",
        join(input.rootDir, CRATE_DIR, "Cargo.toml"),
        "--lib",
      ],
      cwd: stage,
      env: { CARGO_TARGET_DIR: join(stage, `target-${label}`) },
      timeoutMs: STEP_TIMEOUT_MS,
    }).pipe(Effect.map((result) => ({ llbc, result })));
  };
  return Effect.acquireUseRelease(
    Effect.sync(() =>
      mkdtempSync(join(isolatedTempRoot(), "proofseam-kcheck-realize-"))
    ),
    (stage) =>
      Effect.gen(function* () {
        const [whole, subset] = yield* Effect.all(
          [
            extract(
              stage,
              "whole",
              Arr.map(PURE_MODULES, (module) => `${CRATE}::${module}`),
              []
            ),
            extract(
              stage,
              "subset",
              Arr.map(contract.translated, charonPattern),
              Arr.flatMap(
                ["core::hash::Hash", "core::fmt::Debug", "core::fmt::Display"],
                (path) => ["--exclude", `{impl ${path} for _}`]
              )
            ),
          ],
          { concurrency: 2 }
        );
        if (whole.result.code !== 0 || subset.result.code !== 0)
          return reportOf([
            failure(
              "charon-extraction",
              whole.result.code !== 0 ? whole.result : subset.result
            ),
          ]);
        const leanDir = join(stage, "lean");
        const aeneas = yield* runProcSafe({
          cmd: tools.aeneas,
          args: ["-backend", "lean", "-dest", leanDir, subset.llbc],
          cwd: stage,
          timeoutMs: STEP_TIMEOUT_MS,
        });
        if (aeneas.code !== 0)
          return reportOf([failure("aeneas-translation", aeneas)]);
        const files = existsSync(leanDir) ? listLeanFiles(leanDir) : [];
        const [file] = files;
        if (file === undefined || files.length !== 1)
          return reportOf([
            {
              name: "aeneas-translation",
              ok: false,
              detail: `expected one Lean file, got ${String(files.length)}`,
            },
          ]);
        const lean = yield* compileLeanAsync({
          lean: elanBin("lean"),
          src: file,
          outOlean: join(stage, "kcheck.olean"),
          cwd: leanDir,
          leanPath: Arr.join(tools.leanPaths, delimiter),
        });
        if (lean.code !== 0) return reportOf([failure("lean-kernel", lean)]);
        return evaluateRealizeEvidence({
          contract,
          evidence: {
            charonCode: whole.result.code,
            aeneasCode: aeneas.code,
            leanCode: lean.code,
            llbc: readIf(whole.llbc),
            lean: readIf(file),
          },
        });
      }),
    (stage) =>
      Effect.sync(() => rmSync(stage, { recursive: true, force: true }))
  );
};
