import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import { inspectWasmInterface } from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as OptMod from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const encodeU32 = (value: number): Array<number> => {
  const out: Array<number> = [];
  let v = value >>> 0;
  do {
    let b = v & 0x7f;
    v >>>= 7;
    if (v !== 0) b |= 0x80;
    out.push(b);
  } while (v !== 0);
  return out;
};

const encodeName = (name: string): Array<number> => {
  const bytes = Array.from(new TextEncoder().encode(name));
  return [...encodeU32(bytes.length), ...bytes];
};

const encodeSection = (
  id: number,
  payload: ReadonlyArray<number>
): Array<number> => [id, ...encodeU32(payload.length), ...payload];

const valTypeByte = (t: C.WasmValueType): number => {
  if (t === "i32") return 0x7f;
  if (t === "i64") return 0x7e;
  if (t === "f32") return 0x7d;
  if (t === "f64") return 0x7c;
  if (t === "v128") return 0x7b;
  if (t === "funcref") return 0x70;
  return 0x6f;
};

const defaultConstInstr = (t: C.WasmValueType): Array<number> => {
  if (t === "i32") return [0x41, 0x00];
  if (t === "i64") return [0x42, 0x00];
  if (t === "f32") return [0x43, 0, 0, 0, 0];
  if (t === "f64") return [0x44, 0, 0, 0, 0, 0, 0, 0, 0];
  return [0x41, 0x00];
};

interface WasmFuncDef {
  readonly name: string;
  readonly params: ReadonlyArray<C.WasmValueType>;
  readonly results: ReadonlyArray<C.WasmValueType>;
}

const buildWasmBinary = (fns: ReadonlyArray<WasmFuncDef>): Uint8Array => {
  const typeSection = [
    ...encodeU32(fns.length),
    ...Arr.flatMap(fns, (f) => [
      0x60,
      ...encodeU32(f.params.length),
      ...Arr.map(f.params, valTypeByte),
      ...encodeU32(f.results.length),
      ...Arr.map(f.results, valTypeByte),
    ]),
  ];
  const funcSection = [
    ...encodeU32(fns.length),
    ...Arr.flatMap(fns, (_, idx) => encodeU32(idx)),
  ];
  const exportSection = [
    ...encodeU32(fns.length),
    ...Arr.flatMap(fns, (f, idx) => [
      ...encodeName(f.name),
      0x00,
      ...encodeU32(idx),
    ]),
  ];
  const codeSection = [
    ...encodeU32(fns.length),
    ...Arr.flatMap(fns, (f) => {
      const body = [0x00, ...Arr.flatMap(f.results, defaultConstInstr), 0x0b];
      return [...encodeU32(body.length), ...body];
    }),
  ];
  return new Uint8Array([
    0x00,
    0x61,
    0x73,
    0x6d,
    0x01,
    0x00,
    0x00,
    0x00,
    ...encodeSection(1, typeSection),
    ...encodeSection(3, funcSection),
    ...encodeSection(7, exportSection),
    ...encodeSection(10, codeSection),
  ]);
};

const toBase64 = (bytes: Uint8Array): string => {
  let s = "";
  for (const b of bytes) s += String.fromCharCode(b);
  return btoa(s);
};

interface IndepAtom {
  readonly kind:
    | "lit"
    | "cls"
    | "star"
    | "gs"
    | "gsSlash"
    | "slashGs"
    | "slashGsSlash"
    | "opt"
    | "plus";
  readonly ch?: string;
  readonly chars?: string;
  readonly inner?: IndepAtom;
}

const isAlnum = (c: string): boolean => /^[a-zA-Z0-9]$/u.test(c);

const indepParse = (
  raw: string,
  kind: "path" | "ref"
): {
  readonly neg: boolean;
  readonly matchAll: boolean;
  readonly atoms: ReadonlyArray<IndepAtom>;
} => {
  const neg = Str.startsWith("!")(raw);
  const body = neg ? Str.slice(1)(raw) : raw;
  const atoms: Array<IndepAtom> = [];
  let i = 0;
  while (i < body.length) {
    const ch = body[i] ?? "";
    if (ch === "\\" && kind === "ref") {
      atoms.push({ kind: "lit", ch: body[i + 1] ?? "" });
      i += 2;
      continue;
    }
    if (ch === "[") {
      let j = i + 1;
      let chars = "";
      while (j < body.length && body[j] !== "]") {
        const a = body[j] ?? "";
        if (
          body[j + 1] === "-" &&
          body[j + 2] !== undefined &&
          body[j + 2] !== "]"
        ) {
          const b = body[j + 2] ?? "";
          const lo = OptMod.getOrElse(Str.codePointAt(0)(a), () => 0);
          const hi = OptMod.getOrElse(Str.codePointAt(0)(b), () => 0);
          for (let code = lo; code <= hi; code += 1) {
            chars += String.fromCodePoint(code);
          }
          j += 3;
        } else if (isAlnum(a)) {
          chars += a;
          j += 1;
        } else {
          chars += a;
          j += 1;
        }
      }
      atoms.push({ kind: "cls", chars });
      i = j + 1;
      continue;
    }
    if (ch === "*" && body[i + 1] === "*") {
      const prev = atoms[atoms.length - 1];
      const prevSlash = prev?.kind === "lit" && prev.ch === "/";
      const after = body[i + 2];
      if (prevSlash && after === "/") {
        atoms.pop();
        atoms.push({ kind: "slashGsSlash" });
        i += 3;
      } else if (prevSlash && after === undefined) {
        atoms.pop();
        atoms.push({ kind: "slashGs" });
        i += 2;
      } else if ((atoms.length === 0 || prevSlash) && after === "/") {
        atoms.push({ kind: "gsSlash" });
        i += 3;
      } else {
        atoms.push({ kind: "gs" });
        i += 2;
      }
      continue;
    }
    if (ch === "*") {
      atoms.push({ kind: "star" });
      i += 1;
      continue;
    }
    if (ch === "?" || ch === "+") {
      const prev = atoms.pop();
      if (prev !== undefined) {
        atoms.push({ kind: ch === "?" ? "opt" : "plus", inner: prev });
      }
      i += 1;
      continue;
    }
    atoms.push({ kind: "lit", ch });
    i += 1;
  }
  return { neg, matchAll: !neg && body === "**", atoms };
};

const indepMatchSingleAtom = (a: IndepAtom, ch: string): boolean => {
  if (a.kind === "lit") return a.ch === ch;
  if (a.kind === "cls") return Str.includes(ch)(a.chars ?? "");
  return false;
};

const indepMatch = (
  raw: string,
  value: string,
  kind: "path" | "ref",
  dotMatchesWildcard: boolean
): boolean => {
  const parsed = indepParse(raw, kind);
  const blockDot = (idx: number): boolean =>
    !dotMatchesWildcard &&
    !parsed.matchAll &&
    (idx === 0 || value[idx - 1] === "/") &&
    value[idx] === ".";
  const memo = new Map<string, boolean>();
  const go = (ai: number, vi: number): boolean => {
    const key = `${String(ai)}:${String(vi)}`;
    const cached = memo.get(key);
    if (cached !== undefined) return cached;
    let res = false;
    if (ai === parsed.atoms.length) {
      res = vi === value.length;
    } else {
      const a = parsed.atoms[ai];
      if (a === undefined) {
        res = false;
      } else if (a.kind === "lit" || a.kind === "cls") {
        res =
          vi < value.length &&
          indepMatchSingleAtom(a, value[vi] ?? "") &&
          go(ai + 1, vi + 1);
      } else if (a.kind === "opt" && a.inner !== undefined) {
        res =
          go(ai + 1, vi) ||
          (vi < value.length &&
            indepMatchSingleAtom(a.inner, value[vi] ?? "") &&
            go(ai + 1, vi + 1));
      } else if (a.kind === "plus" && a.inner !== undefined) {
        let k = vi;
        while (
          k < value.length &&
          indepMatchSingleAtom(a.inner, value[k] ?? "")
        ) {
          k += 1;
          if (go(ai + 1, k)) {
            res = true;
            break;
          }
        }
      } else if (a.kind === "star") {
        res = go(ai + 1, vi);
        let k = vi;
        while (!res && k < value.length && value[k] !== "/" && !blockDot(k)) {
          k += 1;
          res = go(ai + 1, k);
        }
      } else if (a.kind === "gs") {
        res = go(ai + 1, vi);
        let k = vi;
        while (!res && k < value.length && !blockDot(k)) {
          k += 1;
          res = go(ai + 1, k);
        }
      } else if (a.kind === "gsSlash") {
        res = go(ai + 1, vi);
        let k = vi;
        while (!res && k < value.length && !blockDot(k)) {
          const ch = value[k] ?? "";
          k += 1;
          if (ch === "/" && k - 1 > vi) {
            res = go(ai + 1, k);
          }
        }
      } else if (a.kind === "slashGs") {
        if (vi < value.length && value[vi] === "/") {
          let k = vi + 1;
          while (k < value.length && !blockDot(k)) {
            k += 1;
            if (go(ai + 1, k)) {
              res = true;
              break;
            }
          }
        }
      } else if (a.kind === "slashGsSlash") {
        if (vi < value.length && value[vi] === "/") {
          res = go(ai + 1, vi + 1);
          let k = vi + 1;
          while (!res && k < value.length && !blockDot(k)) {
            const ch = value[k] ?? "";
            k += 1;
            if (ch === "/" && k - 1 > vi + 1) {
              res = go(ai + 1, k);
            }
          }
        }
      }
    }
    memo.set(key, res);
    return res;
  };
  return go(0, 0);
};

const indepMatchList = (
  mode: "include" | "ignore",
  patterns: ReadonlyArray<string>,
  value: string,
  kind: "path" | "ref",
  dotMatchesWildcard: boolean
): boolean => {
  if (mode === "ignore") {
    return !Arr.some(patterns, (p) =>
      indepMatch(p, value, kind, dotMatchesWildcard)
    );
  }
  let matched = false;
  for (const p of patterns) {
    if (indepMatch(p, value, kind, dotMatchesWildcard)) {
      matched = !Str.startsWith("!")(p);
    }
  }
  return matched;
};

const isValidFilePath = (p: string): boolean =>
  p.length > 0 &&
  !Str.startsWith("/")(p) &&
  !Str.endsWith("/")(p) &&
  !Str.includes("//")(p) &&
  Arr.every(Str.split("/")(p), (s) => s !== "." && s !== "..");

const compileOrFail = (
  raw: string,
  kind: "path" | "ref"
): C.CompiledGithubFilter => {
  const r = C.compileGithubFilterPattern({ pattern: raw, kind });
  assert.isTrue(Result.isSuccess(r), `expected valid pattern ${raw}`);
  if (Result.isFailure(r)) throw new Error(r.failure);
  return r.success;
};

const printTsType = (t: C.FfiTypeSpec): string => {
  if (t.kind === "void") return "void";
  if (t.kind === "bool") return "boolean";
  if (t.kind === "float") return "number";
  if (t.kind === "int") {
    return t.width === 64 || t.width === 128 || t.isSize === true
      ? "bigint"
      : "number";
  }
  if (t.kind === "pointer") {
    return t.pointer?.optional === true ? "Pointer | null" : "Pointer";
  }
  return t.opaqueName ?? "OpaqueHandle";
};

const printTsDeclaration = (
  fns: ReadonlyArray<C.FfiFunctionManifest>
): string =>
  Arr.join(
    Arr.map(
      fns,
      (f) =>
        `export declare function ${f.name}(${Arr.join(
          Arr.map(f.params, (p) => `${p.name}: ${printTsType(p.type)}`),
          ", "
        )}): ${printTsType(f.returnType)};`
    ),
    "\n"
  );

const printRustType = (t: C.FfiTypeSpec): string => {
  if (t.kind === "void") return "()";
  if (t.kind === "bool") return "bool";
  if (t.kind === "float") return `f${String(t.width ?? 64)}`;
  if (t.kind === "int") {
    if (t.isSize === true)
      return t.signedness === "unsigned" ? "usize" : "isize";
    return `${t.signedness === "unsigned" ? "u" : "i"}${String(t.width ?? 32)}`;
  }
  if (t.kind === "pointer" && t.pointer !== undefined) {
    const ptr = `*${t.pointer.mutable ? "mut" : "const"} ${t.pointer.pointee}`;
    return t.pointer.optional ? `Option<${ptr}>` : ptr;
  }
  return t.opaqueName ?? "Opaque";
};

const rustAbiLit = (cc: C.FfiCallingConvention): string => {
  if (cc === "c") return '"C"';
  if (cc === "system") return '"system"';
  if (cc === "stdcall") return '"stdcall"';
  if (cc === "fastcall") return '"fastcall"';
  return '"wasm"';
};

const printRustExtern = (fns: ReadonlyArray<C.FfiFunctionManifest>): string =>
  Arr.join(
    Arr.map(
      fns,
      (f) =>
        `extern ${rustAbiLit(f.callingConvention)} { pub fn ${f.name}(${Arr.join(
          Arr.map(f.params, (p) => `${p.name}: ${printRustType(p.type)}`),
          ", "
        )}) -> ${printRustType(f.returnType)}; }`
    ),
    "\n"
  );

const toWasmType = (t: C.FfiTypeSpec): C.WasmValueType | "void" => {
  if (t.kind === "void") return "void";
  if (t.kind === "bool" || t.kind === "pointer" || t.kind === "opaque") {
    return "i32";
  }
  if (t.kind === "float") return t.width === 32 ? "f32" : "f64";
  return t.width === 64 ? "i64" : "i32";
};

const buildWasmForManifest = (
  fns: ReadonlyArray<C.FfiFunctionManifest>
): Uint8Array =>
  buildWasmBinary(
    Arr.map(fns, (f) => {
      const ret = toWasmType(f.returnType);
      return {
        name: f.name,
        params: Arr.map(f.params, (p) => {
          const wt = toWasmType(p.type);
          return wt === "void" ? "i32" : wt;
        }),
        results: ret === "void" ? [] : [ret],
      };
    })
  );

const baseWorkflowYaml = (
  pathsBlock: string,
  jobsBlock?: string
): string => `name: CI
on:
  pull_request:
    branches:
      - main
${pathsBlock}
jobs:
${
  jobsBlock ??
  `  verify:
    runs-on: ubuntu-latest
    steps:
      - run: echo ok`
}
`;

const baseFfiFunctions = (): ReadonlyArray<C.FfiFunctionManifest> => [
  {
    name: "compute_sum",
    callingConvention: "c",
    params: [
      { name: "a", type: { kind: "int", width: 32, signedness: "signed" } },
      { name: "b", type: { kind: "int", width: 64, signedness: "unsigned" } },
    ],
    returnType: { kind: "int", width: 64, signedness: "unsigned" },
  },
  {
    name: "inspect_buf",
    callingConvention: "c",
    params: [
      {
        name: "buf",
        type: {
          kind: "pointer",
          pointer: {
            mutable: false,
            optional: true,
            ownership: "borrowed",
            pointee: "u8",
          },
        },
      },
      { name: "len", type: { kind: "int", width: 32, signedness: "unsigned" } },
    ],
    returnType: { kind: "bool" },
  },
];

const baseAssets = (): ReadonlyArray<C.AssetManifestEntry> => [
  C.describeObservedAsset({
    path: "assets/schema.bin",
    bytes: new Uint8Array([1, 2, 3, 4]),
    mediaType: "application/octet-stream",
  }),
];

const makeBaselineInput = (): C.WorkflowAssetInput => {
  const fns = baseFfiFunctions();
  const assets = baseAssets();
  const wasmBytes = buildWasmForManifest(fns);
  return {
    schemaVersion: C.WORKFLOW_ASSET_SCHEMA_VERSION,
    seamId: "generic-workflow-asset-seam",
    workflowRules: [
      {
        ruleId: "patches-ci",
        pathPattern: "patches/*",
        workflowPath: ".github/workflows/ci.yml",
        requiredJob: "verify",
        event: "pull_request",
        targetBranch: "main",
        requiredCheck: false,
        maxChangedFiles: 100,
        environment: "github-com",
      },
    ],
    workflows: [
      {
        path: ".github/workflows/ci.yml",
        content: baseWorkflowYaml("    paths:\n      - 'patches/**'"),
      },
    ],
    assets,
    observedAssets: assets,
    ffiFunctions: fns,
    tsDeclaration: {
      path: "bindings/native.d.ts",
      content: printTsDeclaration(fns),
    },
    rustExtern: {
      path: "crates/ffi/src/externs.rs",
      content: printRustExtern(fns),
    },
    wasmModule: {
      path: "dist/module.wasm",
      base64: toBase64(wasmBytes),
    },
    nativeLibraries: [
      {
        path: "dist/libnative.so",
        format: "elf",
        exportedNames: ["compute_sum", "inspect_buf"],
      },
    ],
  };
};

it.effect(
  "matches GitHub filter docs examples and agrees with independent matcher over generated filters",
  () =>
    Effect.gen(function* () {
      const pathExamples: ReadonlyArray<{
        readonly mode: "include" | "ignore";
        readonly patterns: ReadonlyArray<string>;
        readonly accept: ReadonlyArray<string>;
        readonly reject: ReadonlyArray<string>;
      }> = [
        {
          mode: "include",
          patterns: ["*"],
          accept: ["README.md", "server.rb"],
          reject: ["a/b.md"],
        },
        {
          mode: "include",
          patterns: ["*.jsx?"],
          accept: ["page.js", "page.jsx"],
          reject: ["page.jsxx", "dir/page.js"],
        },
        {
          mode: "include",
          patterns: ["**"],
          accept: ["all/the/files.md", ".github/workflows/ci.yml"],
          reject: [],
        },
        {
          mode: "include",
          patterns: ["*.js"],
          accept: ["app.js", "index.js"],
          reject: ["js/index.js"],
        },
        {
          mode: "include",
          patterns: ["**.js"],
          accept: ["index.js", "js/index.js", "src/js/app.js"],
          reject: ["src/js/app.ts"],
        },
        {
          mode: "include",
          patterns: ["docs/*"],
          accept: ["docs/README.md", "docs/file.txt"],
          reject: ["docs/a/b.txt"],
        },
        {
          mode: "include",
          patterns: ["docs/**"],
          accept: ["docs/README.md", "docs/mona/octocat.txt"],
          reject: ["src/README.md"],
        },
        {
          mode: "include",
          patterns: ["docs/**/*.md"],
          accept: [
            "docs/README.md",
            "docs/mona/hello-world.md",
            "docs/a/markdown/file.md",
          ],
          reject: ["docs/a/file.txt", "README.md"],
        },
        {
          mode: "include",
          patterns: ["**/docs/**"],
          accept: [
            "docs/hello.md",
            "dir/docs/my-file.txt",
            "space/docs/plan/space.doc",
          ],
          reject: ["src/app.ts"],
        },
        {
          mode: "include",
          patterns: ["**/README.md"],
          accept: ["README.md", "js/README.md"],
          reject: ["js/readme.md"],
        },
        {
          mode: "include",
          patterns: ["**/*src/**"],
          accept: ["a/src/app.js", "my-src/code/js/app.js"],
          reject: ["a/lib/app.js"],
        },
        {
          mode: "include",
          patterns: ["**/*-post.md"],
          accept: ["my-post.md", "path/their-post.md"],
          reject: ["path/post.md"],
        },
        {
          mode: "include",
          patterns: ["**/migrate-*.sql"],
          accept: [
            "migrate-10909.sql",
            "db/migrate-v1.0.sql",
            "db/sept/migrate-v1.sql",
          ],
          reject: ["db/seed.sql"],
        },
        {
          mode: "include",
          patterns: ["*.md", "!README.md"],
          accept: ["hello.md"],
          reject: ["README.md", "docs/hello.md"],
        },
        {
          mode: "include",
          patterns: ["*.md", "!README.md", "README*"],
          accept: ["hello.md", "README.md", "README.doc"],
          reject: ["docs/README.md"],
        },
        {
          mode: "ignore",
          patterns: ["docs/**"],
          accept: ["src/index.ts"],
          reject: ["docs/readme.md", "docs/sub/a.md"],
        },
      ];
      for (const ex of pathExamples) {
        const compiled = Arr.map(ex.patterns, (p) => compileOrFail(p, "path"));
        for (const p of ex.accept) {
          assert.isTrue(
            C.matchesGithubFilterList({
              mode: ex.mode,
              patterns: compiled,
              value: p,
              dotMatchesWildcard: true,
            }),
            `expected ${p} accepted by ${Arr.join(ex.patterns, ",")}`
          );
          assert.isTrue(
            indepMatchList(ex.mode, ex.patterns, p, "path", true),
            `independent matcher expected ${p} accepted`
          );
        }
        for (const p of ex.reject) {
          assert.isFalse(
            C.matchesGithubFilterList({
              mode: ex.mode,
              patterns: compiled,
              value: p,
              dotMatchesWildcard: true,
            }),
            `expected ${p} rejected by ${Arr.join(ex.patterns, ",")}`
          );
          assert.isFalse(
            indepMatchList(ex.mode, ex.patterns, p, "path", true),
            `independent matcher expected ${p} rejected`
          );
        }
      }

      const refExamples: ReadonlyArray<{
        readonly pattern: string;
        readonly accept: ReadonlyArray<string>;
        readonly reject: ReadonlyArray<string>;
      }> = [
        {
          pattern: "feature/*",
          accept: ["feature/my-branch"],
          reject: ["feature/a/b"],
        },
        {
          pattern: "feature/**",
          accept: ["feature/a/b", "feature/your-branch"],
          reject: ["main"],
        },
        {
          pattern: "v[12].[0-9]+.[0-9]+",
          accept: ["v1.10.1", "v2.0.0"],
          reject: ["v3.0.0", "v1..0"],
        },
        {
          pattern: "*feature",
          accept: ["my-feature", "feature"],
          reject: ["a/feature"],
        },
        {
          pattern: "releases/**-alpha",
          accept: ["releases/beta/3-alpha", "releases/10-alpha"],
          reject: ["releases/10"],
        },
      ];
      for (const ex of refExamples) {
        const c = compileOrFail(ex.pattern, "ref");
        for (const v of ex.accept) {
          assert.isTrue(
            C.matchesGithubFilterPattern({
              pattern: c,
              value: v,
              dotMatchesWildcard: true,
            })
          );
          assert.isTrue(indepMatch(ex.pattern, v, "ref", true));
        }
        for (const v of ex.reject) {
          assert.isFalse(
            C.matchesGithubFilterPattern({
              pattern: c,
              value: v,
              dotMatchesWildcard: true,
            })
          );
          assert.isFalse(indepMatch(ex.pattern, v, "ref", true));
        }
      }

      const patPool = [
        "src/*",
        "src/**",
        "src/**/*.ts",
        "patches/*",
        "patches/*.patch",
        "docs/**",
        "**/README.md",
        "*.jsx?",
        "v[12].[0-9]+.lock",
        "a/b!",
        "**",
        ".github/workflows/*.yml",
      ];
      const pathPool = [
        "src/a.ts",
        "src/sub/b.ts",
        "src/.env",
        "patches/fix.patch",
        "patches/raw",
        "patches/.keep",
        "docs/a.md",
        "docs/nested/b.md",
        "README.md",
        "pkg/README.md",
        "page.js",
        "page.jsx",
        "v1.12.lock",
        "v3.0.lock",
        "a/b!",
        ".github/workflows/ci.yml",
        ".github/README.md",
      ];
      yield* checkTape({
        seed: 66501,
        runs: 300,
        gen: (t) => ({
          pat: patPool[t.int(0, patPool.length - 1)] ?? "src/*",
          path: pathPool[t.int(0, pathPool.length - 1)] ?? "src/a.ts",
          dot: t.int(0, 1) === 1,
        }),
        prop: ({ pat, path, dot }) =>
          Effect.sync(() => {
            const c = compileOrFail(pat, "path");
            const got = C.matchesGithubFilterPattern({
              pattern: c,
              value: path,
              dotMatchesWildcard: dot,
            });
            const exp = indepMatch(pat, path, "path", dot);
            assert.strictEqual(
              got,
              exp,
              `mismatch pat=${pat} path=${path} dot=${String(dot)}`
            );
          }),
      });
    })
);

it.effect(
  "decides whole-pattern coverage with verified counterexamples and refuses undocumented dotfile wildcards",
  () =>
    Effect.gen(function* () {
      const covered = C.decidePatternCoverage({
        declared: compileOrFail("patches/*", "path"),
        mode: "include",
        patterns: [compileOrFail("patches/**", "path")],
      });
      assert.strictEqual(covered.status, "covered");

      const gap = C.decidePatternCoverage({
        declared: compileOrFail("patches/*", "path"),
        mode: "include",
        patterns: [compileOrFail("patches/*.patch", "path")],
      });
      assert.strictEqual(gap.status, "uncovered");
      if (gap.status === "uncovered") {
        assert.isTrue(isValidFilePath(gap.witness));
        assert.isTrue(indepMatch("patches/*", gap.witness, "path", true));
        assert.isFalse(
          indepMatchList(
            "include",
            ["patches/*.patch"],
            gap.witness,
            "path",
            true
          )
        );
      }

      const reinclude = C.decidePatternCoverage({
        declared: compileOrFail("patches/*.patch", "path"),
        mode: "include",
        patterns: [
          compileOrFail("patches/**", "path"),
          compileOrFail("!patches/*", "path"),
          compileOrFail("patches/*.patch", "path"),
        ],
      });
      assert.strictEqual(reinclude.status, "covered");

      const dotAmbig = C.decidePatternCoverage({
        declared: compileOrFail("patches/.keep", "path"),
        mode: "include",
        patterns: [compileOrFail("patches/*", "path")],
      });
      assert.strictEqual(dotAmbig.status, "undocumented-dotfile");
      if (dotAmbig.status === "undocumented-dotfile") {
        assert.strictEqual(dotAmbig.witness, "patches/.keep");
        assert.isTrue(
          indepMatchList(
            "include",
            ["patches/*"],
            dotAmbig.witness,
            "path",
            true
          ) !==
            indepMatchList(
              "include",
              ["patches/*"],
              dotAmbig.witness,
              "path",
              false
            )
        );
      }

      const dotExplicitAll = C.decidePatternCoverage({
        declared: compileOrFail(".github/workflows/*.yml", "path"),
        mode: "include",
        patterns: [compileOrFail("**", "path")],
      });
      assert.strictEqual(dotExplicitAll.status, "covered");

      const ignoredDotWildcard = C.decidePatternCoverage({
        declared: compileOrFail("src/**", "path"),
        mode: "ignore",
        patterns: [compileOrFail("src/.tmp/**", "path")],
      });
      assert.strictEqual(ignoredDotWildcard.status, "undocumented-dotfile");
      if (ignoredDotWildcard.status === "undocumented-dotfile") {
        assert.isTrue(Str.startsWith("src/.tmp/")(ignoredDotWildcard.witness));
      }

      const ignoredDotExplicit = C.decidePatternCoverage({
        declared: compileOrFail("src/.tmp/a", "path"),
        mode: "ignore",
        patterns: [compileOrFail("src/.tmp/a", "path")],
      });
      assert.strictEqual(ignoredDotExplicit.status, "uncovered");
      if (ignoredDotExplicit.status === "uncovered") {
        assert.strictEqual(ignoredDotExplicit.witness, "src/.tmp/a");
      }

      const declaredPool = [
        "patches/*",
        "patches/*.patch",
        "schemas/**",
        "Cargo.lock",
        ".github/workflows/*.yml",
        "patches/.keep",
      ];
      const filterPool: ReadonlyArray<{
        readonly mode: "include" | "ignore";
        readonly patterns: ReadonlyArray<string>;
      }> = [
        { mode: "include", patterns: ["**"] },
        { mode: "include", patterns: ["patches/**"] },
        { mode: "include", patterns: ["patches/*", "!patches/skip"] },
        { mode: "include", patterns: ["schemas/**/*.json"] },
        { mode: "include", patterns: ["*.lock"] },
        { mode: "ignore", patterns: ["docs/**"] },
        { mode: "ignore", patterns: ["patches/**"] },
      ];
      yield* checkTape({
        seed: 66502,
        runs: 120,
        gen: (t) => ({
          dec: declaredPool[t.int(0, declaredPool.length - 1)] ?? "patches/*",
          flt: filterPool[t.int(0, filterPool.length - 1)] ?? {
            mode: "include" as const,
            patterns: ["**"],
          },
        }),
        prop: ({ dec, flt }) =>
          Effect.sync(() => {
            const res = C.decidePatternCoverage({
              declared: compileOrFail(dec, "path"),
              mode: flt.mode,
              patterns: Arr.map(flt.patterns, (p) => compileOrFail(p, "path")),
            });
            if (res.status === "uncovered") {
              assert.isTrue(isValidFilePath(res.witness));
              assert.isTrue(indepMatch(dec, res.witness, "path", true));
              assert.isFalse(
                indepMatchList(
                  flt.mode,
                  flt.patterns,
                  res.witness,
                  "path",
                  true
                )
              );
            } else if (res.status === "undocumented-dotfile") {
              const wDot =
                indepMatch(dec, res.witness, "path", true) &&
                !indepMatchList(
                  flt.mode,
                  flt.patterns,
                  res.witness,
                  "path",
                  true
                );
              const woDot =
                indepMatch(dec, res.witness, "path", false) &&
                !indepMatchList(
                  flt.mode,
                  flt.patterns,
                  res.witness,
                  "path",
                  false
                );
              assert.notStrictEqual(wDot, woDot);
            }
          }),
      });
    })
);

it.effect(
  "enforces GitHub event, branch, limit, job condition, needs, reusable workflow, and third-party filter rules",
  () =>
    Effect.sync(() => {
      const base = makeBaselineInput();
      const firstRule = base.workflowRules[0];
      assert.isDefined(firstRule);
      const baseV = C.evaluateWorkflowAssetSeam(base);
      assert.isTrue(baseV.accepted, JSON.stringify(baseV.violations));

      const evalWithWf = (
        yaml: string,
        rulePatch?: Partial<C.WorkflowPathRule>
      ): C.WorkflowAssetVerdict =>
        C.evaluateWorkflowAssetSeam({
          ...base,
          workflowRules: [{ ...firstRule, ...rulePatch }],
          workflows: [{ path: ".github/workflows/ci.yml", content: yaml }],
        });

      const mutualV = evalWithWf(
        baseWorkflowYaml(
          "    paths:\n      - 'patches/**'\n    paths-ignore:\n      - 'docs/**'"
        )
      );
      assert.isTrue(
        Arr.some(
          mutualV.violations,
          (v) => v.code === "mutually-exclusive-filter"
        )
      );

      const negOnlyV = evalWithWf(
        baseWorkflowYaml("    paths:\n      - '!docs/**'")
      );
      assert.isTrue(
        Arr.some(
          negOnlyV.violations,
          (v) => v.code === "invalid-filter-pattern"
        )
      );

      const badEscV = evalWithWf(
        baseWorkflowYaml("    paths:\n      - 'patches\\*'")
      );
      assert.isTrue(
        Arr.some(badEscV.violations, (v) => v.code === "invalid-filter-pattern")
      );

      const mergePathsV = evalWithWf(
        `name: CI\non:\n  merge_group:\n    paths:\n      - 'patches/**'\njobs:\n  verify:\n    runs-on: ubuntu-latest\n    steps:\n      - run: echo ok\n`,
        { event: "merge_group" }
      );
      assert.isTrue(
        Arr.some(
          mergePathsV.violations,
          (v) => v.code === "unsupported-event-filter"
        )
      );

      const tagOnlyV = evalWithWf(
        `name: CI\non:\n  push:\n    tags:\n      - 'v*'\njobs:\n  verify:\n    runs-on: ubuntu-latest\n    steps:\n      - run: echo ok\n`,
        { event: "push", isTagPush: false }
      );
      assert.isTrue(
        Arr.some(tagOnlyV.violations, (v) => v.code === "event-not-triggered")
      );

      const branchSkipV = evalWithWf(
        baseWorkflowYaml("    paths:\n      - 'patches/**'"),
        { targetBranch: "feature/test" }
      );
      assert.isTrue(
        Arr.some(
          branchSkipV.violations,
          (v) => v.code === "branch-filter-skips"
        )
      );

      const limitComV = evalWithWf(
        baseWorkflowYaml("    paths:\n      - 'patches/**'"),
        { maxChangedFiles: 3001, environment: "github-com" }
      );
      assert.isTrue(
        Arr.some(
          limitComV.violations,
          (v) => v.code === "diff-file-limit-exceeded"
        )
      );

      const limitLegacyV = evalWithWf(
        baseWorkflowYaml("    paths:\n      - 'patches/**'"),
        { maxChangedFiles: 301, environment: "ghes-legacy" }
      );
      assert.isTrue(
        Arr.some(
          limitLegacyV.violations,
          (v) => v.code === "diff-file-limit-exceeded"
        )
      );

      const { maxChangedFiles: _omitted, ...ruleNoLimit } = firstRule;
      const omitLimitV = C.evaluateWorkflowAssetSeam({
        ...base,
        workflowRules: [ruleNoLimit],
        workflows: [
          {
            path: ".github/workflows/ci.yml",
            content: baseWorkflowYaml("    paths:\n      - 'patches/**'"),
          },
        ],
      });
      assert.isTrue(
        Arr.some(
          omitLimitV.whatCouldNotBeChecked,
          (n) => n.scope === "github-diff-limit"
        )
      );

      const tagPathsV = evalWithWf(
        `name: CI\non:\n  push:\n    tags:\n      - 'v*'\n    paths:\n      - 'patches/**'\njobs:\n  verify:\n    runs-on: ubuntu-latest\n    steps:\n      - run: echo ok\n`,
        { event: "push", isTagPush: true }
      );
      assert.isTrue(
        Arr.some(
          tagPathsV.whatCouldNotBeChecked,
          (n) => n.scope === "github-tag-push-paths"
        )
      );

      const reusableV = evalWithWf(
        baseWorkflowYaml(
          "    paths:\n      - 'patches/**'",
          `  verify:\n    uses: ./.github/workflows/shared.yml\n`
        ),
        { requiredCheck: true }
      );
      assert.isTrue(
        Arr.some(
          reusableV.violations,
          (v) => v.code === "reusable-workflow-unfollowed"
        )
      );
      assert.isTrue(
        Arr.some(
          reusableV.violations,
          (v) => v.code === "required-check-skipped"
        )
      );

      const thirdPartyV = evalWithWf(
        baseWorkflowYaml(
          "    paths:\n      - 'patches/**'",
          `  verify:\n    runs-on: ubuntu-latest\n    steps:\n      - id: filter\n        uses: dorny/paths-filter@v3\n      - if: steps.filter.outputs.src == 'true'\n        run: echo ok\n`
        )
      );
      assert.isTrue(
        Arr.some(
          thirdPartyV.violations,
          (v) => v.code === "third-party-path-filter"
        )
      );

      const needsSkippedV = evalWithWf(
        baseWorkflowYaml(
          "    paths:\n      - 'patches/**'",
          `  gate:\n    runs-on: ubuntu-latest\n    if: false\n    steps:\n      - run: echo skip\n  verify:\n    needs: [gate]\n    runs-on: ubuntu-latest\n    steps:\n      - run: echo ok\n`
        ),
        { requiredCheck: true }
      );
      assert.isTrue(
        Arr.some(
          needsSkippedV.violations,
          (v) => v.code === "job-condition-skips"
        )
      );
      assert.isTrue(
        Arr.some(
          needsSkippedV.violations,
          (v) => v.code === "required-check-skipped"
        )
      );

      const dynIfV = evalWithWf(
        baseWorkflowYaml(
          "    paths:\n      - 'patches/**'",
          `  verify:\n    runs-on: ubuntu-latest\n    if: github.event_name == 'pull_request'\n    steps:\n      - run: echo ok\n`
        )
      );
      assert.isTrue(
        Arr.some(
          dynIfV.violations,
          (v) => v.code === "unfollowable-job-condition"
        )
      );

      const missNeedsV = evalWithWf(
        baseWorkflowYaml(
          "    paths:\n      - 'patches/**'",
          `  verify:\n    needs: [ghost]\n    runs-on: ubuntu-latest\n    steps:\n      - run: echo ok\n`
        )
      );
      assert.isTrue(
        Arr.some(missNeedsV.violations, (v) => v.code === "job-needs-missing")
      );
    })
);

it.effect(
  "verifies printed manifests against TypeScript, Rust extern, real WebAssembly binary, assets, and native library names",
  () =>
    Effect.gen(function* () {
      const base = makeBaselineInput();
      const wasmBytes = buildWasmForManifest(base.ffiFunctions);
      const compiled = new WebAssembly.Module(wasmBytes);
      assert.strictEqual(WebAssembly.Module.exports(compiled).length, 2);
      const realizeCheck = inspectWasmInterface(wasmBytes);
      assert.isTrue(Result.isSuccess(realizeCheck));
      if (Result.isSuccess(realizeCheck)) {
        assert.strictEqual(realizeCheck.success.exports.length, 2);
      }

      const okV = C.evaluateWorkflowAssetSeamWithArtifacts({
        input: { ...base, wasmModule: { path: "dist/module.wasm" } },
        artifacts: { wasmBytes },
      });
      assert.isTrue(okV.accepted, JSON.stringify(okV.violations));
      assert.strictEqual(okV.checked.assets, 1);
      assert.strictEqual(okV.checked.ffiFunctions, 2);
      assert.strictEqual(okV.checked.wasmModules, 1);
      assert.strictEqual(okV.checked.nativeLibraries, 1);
      assert.isTrue(
        Arr.some(
          okV.whatCouldNotBeChecked,
          (n) => n.scope === "native-library-types"
        )
      );

      const fns = base.ffiFunctions;
      const cases: ReadonlyArray<{
        readonly expected: C.WorkflowAssetViolationCode;
        readonly surface: C.WorkflowAssetSurface;
        readonly mutate: () => C.WorkflowAssetInput;
      }> = [
        {
          expected: "asset-digest-mismatch",
          surface: "asset",
          mutate: () => ({
            ...base,
            observedAssets: [
              C.describeObservedAsset({
                path: "assets/schema.bin",
                bytes: new Uint8Array([1, 2, 3, 9]),
                mediaType: "application/octet-stream",
              }),
            ],
          }),
        },
        {
          expected: "asset-renamed",
          surface: "asset",
          mutate: () => ({
            ...base,
            observedAssets: [
              C.describeObservedAsset({
                path: "assets/schema-renamed.bin",
                bytes: new Uint8Array([1, 2, 3, 4]),
                mediaType: "application/octet-stream",
              }),
            ],
          }),
        },
        {
          expected: "asset-media-type-mismatch",
          surface: "asset",
          mutate: () => ({
            ...base,
            observedAssets: [
              C.describeObservedAsset({
                path: "assets/schema.bin",
                bytes: new Uint8Array([1, 2, 3, 4]),
                mediaType: "application/json",
              }),
            ],
          }),
        },
        {
          expected: "ffi-i64-as-js-number",
          surface: "ffi-ts",
          mutate: () => ({
            ...base,
            tsDeclaration: {
              path: "bindings/native.d.ts",
              content: Str.replace(
                "b: bigint",
                "b: number"
              )(printTsDeclaration(fns)),
            },
          }),
        },
        {
          expected: "ffi-optional-pointer-required",
          surface: "ffi-ts",
          mutate: () => ({
            ...base,
            tsDeclaration: {
              path: "bindings/native.d.ts",
              content: Str.replace(
                "Pointer | null",
                "Pointer"
              )(printTsDeclaration(fns)),
            },
          }),
        },
        {
          expected: "ffi-renamed",
          surface: "ffi-ts",
          mutate: () => ({
            ...base,
            tsDeclaration: {
              path: "bindings/native.d.ts",
              content: Str.replace(
                "compute_sum",
                "sum_values"
              )(printTsDeclaration(fns)),
            },
          }),
        },
        {
          expected: "ffi-width-mismatch",
          surface: "ffi-rust",
          mutate: () => ({
            ...base,
            rustExtern: {
              path: "crates/ffi/src/externs.rs",
              content: Str.replace("a: i32", "a: i64")(printRustExtern(fns)),
            },
          }),
        },
        {
          expected: "ffi-sign-mismatch",
          surface: "ffi-rust",
          mutate: () => ({
            ...base,
            rustExtern: {
              path: "crates/ffi/src/externs.rs",
              content: Str.replace("a: i32", "a: u32")(printRustExtern(fns)),
            },
          }),
        },
        {
          expected: "ffi-calling-convention-mismatch",
          surface: "ffi-rust",
          mutate: () => ({
            ...base,
            rustExtern: {
              path: "crates/ffi/src/externs.rs",
              content: Str.replace(
                'extern "C"',
                'extern "system"'
              )(printRustExtern(fns)),
            },
          }),
        },
        {
          expected: "ffi-optional-pointer-required",
          surface: "ffi-rust",
          mutate: () => ({
            ...base,
            rustExtern: {
              path: "crates/ffi/src/externs.rs",
              content: Str.replace(
                "Option<*const u8>",
                "*const u8"
              )(printRustExtern(fns)),
            },
          }),
        },
        {
          expected: "ffi-param-order-mismatch",
          surface: "ffi-rust",
          mutate: () => ({
            ...base,
            rustExtern: {
              path: "crates/ffi/src/externs.rs",
              content: Str.replace(
                "a: i32, b: u64",
                "b: u64, a: i32"
              )(printRustExtern(fns)),
            },
          }),
        },
        {
          expected: "ffi-parse-error",
          surface: "ffi-rust",
          mutate: () => ({
            ...base,
            rustExtern: {
              path: "crates/ffi/src/externs.rs",
              content: 'extern "C" { pub fn bad(x: c_int) -> (); }',
            },
          }),
        },
        {
          expected: "ffi-width-mismatch",
          surface: "ffi-wasm",
          mutate: () => ({
            ...base,
            wasmModule: {
              path: "dist/module.wasm",
              base64: toBase64(
                buildWasmBinary([
                  {
                    name: "compute_sum",
                    params: ["i64", "i64"],
                    results: ["i64"],
                  },
                  {
                    name: "inspect_buf",
                    params: ["i32", "i32"],
                    results: ["i32"],
                  },
                ])
              ),
            },
          }),
        },
        {
          expected: "ffi-renamed",
          surface: "ffi-wasm",
          mutate: () => ({
            ...base,
            wasmModule: {
              path: "dist/module.wasm",
              base64: toBase64(
                buildWasmBinary([
                  {
                    name: "compute_sum_v2",
                    params: ["i32", "i64"],
                    results: ["i64"],
                  },
                  {
                    name: "inspect_buf",
                    params: ["i32", "i32"],
                    results: ["i32"],
                  },
                ])
              ),
            },
          }),
        },
        {
          expected: "ffi-return-type-mismatch",
          surface: "ffi-wasm",
          mutate: () => ({
            ...base,
            wasmModule: {
              path: "dist/module.wasm",
              base64: toBase64(
                buildWasmBinary([
                  {
                    name: "compute_sum",
                    params: ["i32", "i64"],
                    results: ["i32"],
                  },
                  {
                    name: "inspect_buf",
                    params: ["i32", "i32"],
                    results: ["i32"],
                  },
                ])
              ),
            },
          }),
        },
        {
          expected: "native-lib-renamed-symbol",
          surface: "native-lib",
          mutate: () => ({
            ...base,
            nativeLibraries: [
              {
                path: "dist/libnative.so",
                format: "elf",
                exportedNames: ["compute_sum_alt", "inspect_buf"],
              },
            ],
          }),
        },
      ];
      for (const tc of cases) {
        const v = C.evaluateWorkflowAssetSeam(tc.mutate());
        assert.isFalse(v.accepted, `expected refusal for ${tc.expected}`);
        assert.isTrue(
          Arr.some(
            v.violations,
            (f) => f.code === tc.expected && f.surface === tc.surface
          ),
          `expected ${tc.expected} on ${tc.surface}, got ${JSON.stringify(v.violations)}`
        );
      }

      yield* checkTape({
        seed: 66503,
        runs: 40,
        gen: (t) => ({
          width: ([8, 16, 32, 64] as const)[t.int(0, 3)] ?? 32,
          signedness:
            t.int(0, 1) === 1 ? ("signed" as const) : ("unsigned" as const),
        }),
        prop: ({ width, signedness }) =>
          Effect.sync(() => {
            const fn: C.FfiFunctionManifest = {
              name: "gen_fn",
              callingConvention: "c",
              params: [{ name: "x", type: { kind: "int", width, signedness } }],
              returnType: { kind: "int", width, signedness },
            };
            const good = C.evaluateWorkflowAssetSeam({
              schemaVersion: C.WORKFLOW_ASSET_SCHEMA_VERSION,
              seamId: "gen-ffi",
              workflowRules: [],
              workflows: [],
              assets: [],
              observedAssets: [],
              ffiFunctions: [fn],
              tsDeclaration: {
                path: "bindings/gen.d.ts",
                content: printTsDeclaration([fn]),
              },
              rustExtern: {
                path: "crates/gen/src/lib.rs",
                content: printRustExtern([fn]),
              },
              wasmModule: {
                path: "dist/gen.wasm",
                base64: toBase64(buildWasmForManifest([fn])),
              },
              nativeLibraries: [],
            });
            assert.isTrue(good.accepted, JSON.stringify(good.violations));
            const flippedSign = signedness === "signed" ? "unsigned" : "signed";
            const badSign = C.evaluateWorkflowAssetSeam({
              schemaVersion: C.WORKFLOW_ASSET_SCHEMA_VERSION,
              seamId: "gen-ffi-bad",
              workflowRules: [],
              workflows: [],
              assets: [],
              observedAssets: [],
              ffiFunctions: [fn],
              rustExtern: {
                path: "crates/gen/src/lib.rs",
                content: printRustExtern([
                  {
                    ...fn,
                    params: [
                      {
                        name: "x",
                        type: { kind: "int", width, signedness: flippedSign },
                      },
                    ],
                  },
                ]),
              },
              nativeLibraries: [],
            });
            assert.isTrue(
              Arr.some(
                badSign.violations,
                (v) => v.code === "ffi-sign-mismatch"
              )
            );
          }),
      });
    })
);

it.effect(
  "refuses empty declarations, unread sources, malformed JSON, and invalid planted controls",
  () =>
    Effect.sync(() => {
      const emptyV = C.evaluateWorkflowAssetSeam({
        schemaVersion: C.WORKFLOW_ASSET_SCHEMA_VERSION,
        seamId: "empty",
        workflowRules: [],
        workflows: [],
        assets: [],
        observedAssets: [],
        ffiFunctions: [],
        nativeLibraries: [],
      });
      assert.isFalse(emptyV.accepted);
      assert.isTrue(
        Arr.some(emptyV.violations, (v) => v.code === "empty-declaration")
      );

      const protoV = C.evaluateWorkflowAssetSeamJson(
        '{"schemaVersion":"workflow-asset-seam/1","seamId":"p","__proto__":{"x":1},"workflowRules":[],"workflows":[],"assets":[],"observedAssets":[],"ffiFunctions":[],"nativeLibraries":[]}'
      );
      assert.isFalse(protoV.accepted);
      assert.isTrue(
        Arr.some(protoV.violations, (v) => v.code === "invalid-input")
      );

      const base = makeBaselineInput();
      const unreadV = C.evaluateWorkflowAssetSeam({
        ...base,
        workflows: [{ path: ".github/workflows/ci.yml", content: null }],
      });
      assert.isFalse(unreadV.accepted);
      assert.isTrue(
        Arr.some(unreadV.violations, (v) => v.code === "unread-source")
      );

      const fns = base.ffiFunctions;
      const controls: ReadonlyArray<C.WorkflowAssetControl> = [
        {
          controlId: "c-path-gap",
          ruleCode: "path-not-covered",
          targetId: "patches-ci",
          mutatedInput: {
            ...base,
            workflows: [
              {
                path: ".github/workflows/ci.yml",
                content: baseWorkflowYaml(
                  "    paths:\n      - 'patches/*.patch'"
                ),
              },
            ],
          },
        },
        {
          controlId: "c-digest",
          ruleCode: "asset-digest-mismatch",
          targetId: "assets/schema.bin",
          mutatedInput: {
            ...base,
            observedAssets: [
              C.describeObservedAsset({
                path: "assets/schema.bin",
                bytes: new Uint8Array([9, 9, 9, 9]),
                mediaType: "application/octet-stream",
              }),
            ],
          },
        },
        {
          controlId: "c-i64",
          ruleCode: "ffi-i64-as-js-number",
          targetId: "compute_sum",
          mutatedInput: {
            ...base,
            tsDeclaration: {
              path: "bindings/native.d.ts",
              content: Str.replace(
                "b: bigint",
                "b: number"
              )(printTsDeclaration(fns)),
            },
          },
        },
      ];
      const okCtrl = C.evaluateWorkflowAssetControls({
        baseline: base,
        requiredRules: [
          "path-not-covered",
          "asset-digest-mismatch",
          "ffi-i64-as-js-number",
        ],
        controls,
      });
      assert.isTrue(okCtrl.accepted, JSON.stringify(okCtrl.violations));
      assert.strictEqual(okCtrl.checked.controls, 3);

      const [ctrl0, ctrl1] = controls;
      const baseRule = base.workflowRules[0];
      assert.isDefined(ctrl0);
      assert.isDefined(ctrl1);
      assert.isDefined(baseRule);

      const missingCtrl = C.evaluateWorkflowAssetControls({
        baseline: base,
        requiredRules: ["path-not-covered", "asset-digest-mismatch"],
        controls: [ctrl0],
      });
      assert.isTrue(
        Arr.some(missingCtrl.violations, (v) => v.code === "control-missing")
      );

      const dupCtrl = C.evaluateWorkflowAssetControls({
        baseline: base,
        requiredRules: ["path-not-covered"],
        controls: [ctrl0, ctrl0],
      });
      assert.isTrue(
        Arr.some(dupCtrl.violations, (v) => v.code === "control-duplicate")
      );

      const noopCtrl = C.evaluateWorkflowAssetControls({
        baseline: base,
        requiredRules: ["path-not-covered"],
        controls: [
          {
            controlId: "c-noop",
            ruleCode: "path-not-covered",
            targetId: "patches-ci",
            mutatedInput: base,
          },
        ],
      });
      assert.isTrue(
        Arr.some(noopCtrl.violations, (v) => v.code === "control-noop")
      );

      const unnoticedCtrl = C.evaluateWorkflowAssetControls({
        baseline: base,
        requiredRules: ["path-not-covered"],
        controls: [
          {
            controlId: "c-unnoticed",
            ruleCode: "path-not-covered",
            targetId: "patches-ci",
            mutatedInput: { ...base, seamId: "renamed-only" },
          },
        ],
      });
      assert.isTrue(
        Arr.some(
          unnoticedCtrl.violations,
          (v) => v.code === "control-unnoticed"
        )
      );

      const wrongRuleCtrl = C.evaluateWorkflowAssetControls({
        baseline: base,
        requiredRules: ["path-not-covered"],
        controls: [
          {
            controlId: "c-wrong",
            ruleCode: "path-not-covered",
            targetId: "assets/schema.bin",
            mutatedInput: ctrl1.mutatedInput,
          },
        ],
      });
      assert.isTrue(
        Arr.some(
          wrongRuleCtrl.violations,
          (v) => v.code === "control-wrong-rule"
        )
      );

      const multiRuleCtrl = C.evaluateWorkflowAssetControls({
        baseline: base,
        requiredRules: ["path-not-covered"],
        controls: [
          {
            controlId: "c-multi",
            ruleCode: "path-not-covered",
            targetId: "patches-ci",
            mutatedInput: {
              ...base,
              workflowRules: [{ ...baseRule, requiredCheck: true }],
              workflows: [
                {
                  path: ".github/workflows/ci.yml",
                  content: baseWorkflowYaml(
                    "    paths:\n      - 'patches/*.patch'"
                  ),
                },
              ],
            },
          },
        ],
      });
      assert.isTrue(
        Arr.some(
          multiRuleCtrl.violations,
          (v) => v.code === "control-wrong-rule"
        )
      );
    })
);
