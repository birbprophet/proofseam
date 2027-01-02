import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { collectDiagnostics } from "../dx.ts";
import type { JsParseResult } from "../js-parse.ts";

const linesOf = (
  source: string,
  filename = "src/app.ts",
  parsed?: JsParseResult
) =>
  Arr.flatMap(
    collectDiagnostics({
      source,
      filename,
      ...(parsed === undefined ? {} : { parsed }),
    }),
    (f) => (f.code === "PROOFSEAM_NONDETERMINISM" ? [f.line ?? 0] : [])
  );

const padded = (pad: number, code: string) =>
  `${Str.repeat(pad)("const pad = 1;\n")}${code}`;

const breakLines = (code: string, breaks: ReadonlyArray<boolean>) => {
  const [head, ...rest] = Str.split(/(?<=[=({:?,|]) /u)(code);
  return Arr.reduce(
    rest,
    head,
    (done, part, i) =>
      `${done}${breaks[i % breaks.length] === true ? "\n" : " "}${part}`
  );
};

const markedLines = (code: string) =>
  Arr.flatMap(Str.split("\n")(code), (line, i) =>
    Str.includes("@")(line) ? [i + 1] : []
  );

const assertMarked = (marked: string) => {
  const code = Str.replaceAll("@", "")(marked);
  assert.deepStrictEqual(linesOf(code), markedLines(marked), code);
};

export const ndOps = {
  assertMarked,
  breakLines,
  linesOf,
  markedLines,
  padded,
};

export const SOURCES = [
  "Date.now",
  "Math.random",
  "performance.now",
  "performance.timeOrigin",
  "process.hrtime",
  "crypto.randomUUID",
  "crypto.getRandomValues",
  "crypto.randomInt",
  "crypto.randomFillSync",
  "crypto.randomFill",
  "crypto.generateKeySync",
] as const;

export const ROOTS = [
  "",
  "globalThis.",
  "window.",
  "self.",
  "global.",
  "globalThis.self.",
  "globalThis?.",
  'globalThis["window"].',
] as const;

export const WRAPS: ReadonlyArray<(base: string) => string> = [
  (b) => `(${b})`,
  (b) => `(${b} as any)`,
  (b) => `(${b} satisfies object)`,
  (b) => `(${b})!`,
  (b) => `(0, ${b})`,
  (b) => `(await ${b})`,
  (b) => `(flag ? other : ${b})`,
  (b) => `(flag ? ${b} : other)`,
  (b) => `(other ?? ${b})`,
  (b) => `(${b} || other)`,
  (b) => `(held = ${b})`,
  (b) => `(o.held ??= ${b})`,
  (b) => `(o.held ||= ${b})`,
  (b) => `(o.held &&= ${b})`,
  (b) => `(kept = ${b}, kept ??= stub)`,
  (b) => `(kept = ${b}, kept ||= stub)`,
  (b) => `(kept = ${b}, kept &&= stub)`,
  (b) => `(kept = ${b}, o.held ??= (kept ||= stub))`,
];

export const CARRY: ReadonlyArray<(name: string, base: string) => string> = [
  (n, b) => `const ${n} = ${b};`,
  (n, b) => `let ${n} = stub; ${n} = ${b};`,
  (n, b) => `let ${n}; (${n} as any) = ${b};`,
  (n, b) => `const f${n} = (${n} = ${b}) => ${n};`,
  (n, b) => `let s${n} = ${b}; const ${n} = (s${n} ??= stub);`,
  (n, b) => `let s${n} = ${b}; const ${n} = (s${n} ||= stub);`,
  (n, b) => `let s${n} = ${b}; const ${n} = (s${n} &&= stub);`,
  (n, b) => `let s${n}; const ${n} = (s${n} ??= ${b});`,
];

export const HOPS = [
  ...CARRY,
  (n: string, b: string) => `const { ...${n} } = ${b};`,
];

export const ACQUIRE: ReadonlyArray<(base: string, key: string) => string> = [
  (b, k) => `@${b}.${k}();`,
  (b, k) => `@${b}?.${k}?.();`,
  (b, k) => `@${b}["${k}"]();`,
  (b, k) => `@${b}[\`${k}\`]();`,
  (b, k) => `@${b}[("${k}" as const)]();`,
  (b, k) => `(0, @${b}.${k})();`,
  (b, k) => `xs.map(@${b}.${k});`,
  (b, k) => `const r = @${b}.${k}; r();`,
  (b, k) => `const { @${k} } = ${b}; ${k}();`,
  (b, k) => `const { ${k}: @r } = ${b}; r();`,
  (b, k) => `const { "${k}": @r } = ${b}; r();`,
  (b, k) => `const { ["${k}"]: @r } = ${b}; r();`,
  (b, k) => `const { @${k} = stub } = ${b}; ${k}();`,
  (b, k) => `const f = ({ @${k} } = ${b}) => ${k}();`,
  (b, k) => `let r; ({ ${k}: @r } = ${b});`,
  (b, k) => `const o = {}; ({ ${k}: @o.r } = ${b});`,
  (b, k) => `let r; ({ ${k}: @( r as any) } = ${b});`,
  (b, k) => `let r; r = @${b}.${k};`,
  (b, k) => `let r = stub, q = (r = @${b}.${k}); q();`,
  (b, k) => `const f = (r = @${b}.${k}) => r();`,
  (b, k) => `const { r = @${b}.${k} } = stub; r();`,
  (b, k) => `let r; ({ ${k}: @( r as any) = stub } = ${b});`,
];
