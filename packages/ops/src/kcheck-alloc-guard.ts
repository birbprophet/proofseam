import { readdirSync, readFileSync, realpathSync } from "node:fs";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Str from "effect/String";

const collectRustFiles = (dir: string): ReadonlyArray<string> => {
  const out: Array<string> = [];
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const full = join(dir, entry.name);
    if (entry.isDirectory()) {
      out.push(...collectRustFiles(full));
    } else if (
      entry.isFile() &&
      Str.endsWith(entry.name, ".rs") &&
      !Str.endsWith(entry.name, "_test.rs")
    ) {
      out.push(full);
    }
  }
  return Arr.sort(out, Order.String);
};

const skipString = (src: string, start: number): number => {
  let i = start + 1;
  while (i < src.length) {
    const ch = src[i];
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === '"') {
      return i + 1;
    }
    i += 1;
  }
  return src.length;
};

const skipRawString = (src: string, start: number): number | undefined => {
  let i = start + 1;
  let hashes = 0;
  while (src[i] === "#") {
    hashes += 1;
    i += 1;
  }
  if (src[i] !== '"') {
    return undefined;
  }
  const close = `"${Str.repeat("#", hashes)}"`;
  const end = Str.indexOf(Str.slice(src, i + 1), close);
  return Option.isNone(end) ? src.length : i + 1 + end.value + close.length;
};

const skipCharLiteral = (src: string, start: number): number | undefined => {
  if (src[start + 1] === "\\" && src[start + 3] === "'") {
    return start + 4;
  }
  if (
    src[start + 1] === "\\" &&
    src[start + 2] === "x" &&
    src[start + 5] === "'"
  ) {
    return start + 6;
  }
  if (src[start + 1] !== undefined && src[start + 2] === "'") {
    return start + 3;
  }
  return undefined;
};

const stripLiteralsAndCfgTest = (src: string): string => {
  const chars: Array<string> = Arr.makeBy(src.length, (k) => src[k] ?? "");
  const maskRange = (from: number, to: number) => {
    for (let k = from; k < to && k < chars.length; k += 1) {
      if (chars[k] !== "\n") {
        chars[k] = " ";
      }
    }
  };

  let i = 0;
  while (i < src.length) {
    const ch = src[i];
    if (ch === '"') {
      const end = skipString(src, i);
      maskRange(i, end);
      i = end;
      continue;
    }
    if (ch === "r") {
      const end = skipRawString(src, i);
      if (end !== undefined) {
        maskRange(i, end);
        i = end;
        continue;
      }
    }
    if (ch === "'") {
      const end = skipCharLiteral(src, i);
      if (end !== undefined) {
        maskRange(i, end);
        i = end;
        continue;
      }
    }
    if (Str.startsWith(src, "#[cfg(test)]", i)) {
      let j = i + "#[cfg(test)]".length;
      while (j < src.length && /\s/.test(src[j] ?? "")) {
        j += 1;
      }
      while (Str.startsWith(src, "#[", j)) {
        const attrEnd = Str.indexOf(Str.slice(src, j), "]");
        if (Option.isNone(attrEnd)) {
          break;
        }
        j += attrEnd.value + 1;
        while (j < src.length && /\s/.test(src[j] ?? "")) {
          j += 1;
        }
      }
      let brace = 0;
      let paren = 0;
      let sawBrace = false;
      while (j < src.length) {
        const c = src[j];
        if (c === '"') {
          j = skipString(src, j);
          continue;
        }
        if (c === "r") {
          const end = skipRawString(src, j);
          if (end !== undefined) {
            j = end;
            continue;
          }
        }
        if (c === "'") {
          const end = skipCharLiteral(src, j);
          if (end !== undefined) {
            j = end;
            continue;
          }
        }
        if (c === "{") {
          brace += 1;
          sawBrace = true;
        } else if (c === "}") {
          if (brace === 0) {
            break;
          }
          brace -= 1;
          if (sawBrace && brace === 0 && paren === 0) {
            j += 1;
            break;
          }
        } else if (c === "(") {
          paren += 1;
        } else if (c === ")") {
          if (paren === 0) {
            break;
          }
          paren -= 1;
        } else if (brace === 0 && paren === 0 && (c === ";" || c === ",")) {
          j += 1;
          break;
        }
        j += 1;
      }
      maskRange(i, j);
      i = j;
      continue;
    }
    i += 1;
  }

  return Arr.join(chars, "");
};

const lineAt = (src: string, index: number): number => {
  let line = 1;
  for (let i = 0; i < index; i += 1) {
    if (src[i] === "\n") {
      line += 1;
    }
  }
  return line;
};

const hasExactCapacityGuard = (
  cleaned: string,
  callIndex: number,
  receiver: string
): boolean => {
  const prefix = Str.slice(cleaned, 0, callIndex);
  const fnStart = Option.getOrElse(Str.lastIndexOf(prefix, "\nfn "), () => -1);
  const pubFnStart = Option.getOrElse(
    Str.lastIndexOf(prefix, "\npub "),
    () => -1
  );
  const indentedFnStart = Option.getOrElse(
    Str.lastIndexOf(prefix, " fn "),
    () => -1
  );
  const start = Math.max(
    0,
    fnStart,
    pubFnStart > fnStart && Str.includes(Str.slice(prefix, pubFnStart), "fn ")
      ? pubFnStart
      : 0,
    indentedFnStart
  );
  const window = Str.slice(cleaned, start, callIndex);
  const escaped = Str.replace(receiver, /[.*+?^${}()|[\]\\]/g, "\\$&");
  const neGuard = new RegExp(`\\b${escaped}\\.capacity\\(\\)\\s*!=`);
  const eqGuard = new RegExp(
    `\\b${escaped}\\.capacity\\(\\)\\s*==(?!\\s*0\\b)`
  );
  return neGuard.test(window) || eqGuard.test(window);
};

const BANNED: ReadonlyArray<Readonly<{ name: string; pattern: RegExp }>> = [
  { name: "shrink_to_fit", pattern: /\bshrink_to_fit\s*\(/g },
  { name: "shrink_to", pattern: /\bshrink_to\s*\(/g },
  { name: "Box::new", pattern: /\bBox::new\s*\(/g },
];

const checkFile = (root: string, file: string): ReadonlyArray<string> => {
  const raw = readFileSync(file, "utf8");
  const cleaned = stripLiteralsAndCfgTest(raw);
  const rel = relative(root, file);
  const errors: Array<string> = [];

  for (const rule of BANNED) {
    rule.pattern.lastIndex = 0;
    for (
      let match = rule.pattern.exec(cleaned);
      match !== null;
      match = rule.pattern.exec(cleaned)
    ) {
      errors.push(
        `${rel}:${lineAt(cleaned, match.index)}: banned ${rule.name}`
      );
    }
  }

  const boxedPattern = /([A-Za-z_][A-Za-z0-9_]*)\s*\.\s*into_boxed_slice\s*\(/g;
  for (
    let match = boxedPattern.exec(cleaned);
    match !== null;
    match = boxedPattern.exec(cleaned)
  ) {
    const receiver = match[1] ?? "";
    if (!hasExactCapacityGuard(cleaned, match.index, receiver)) {
      errors.push(
        `${rel}:${lineAt(cleaned, match.index)}: unguarded ${receiver}.into_boxed_slice()`
      );
    }
  }

  const ufcsBoxed = /(?<![.\w])into_boxed_slice\s*\(/g;
  for (
    let match = ufcsBoxed.exec(cleaned);
    match !== null;
    match = ufcsBoxed.exec(cleaned)
  ) {
    const before = Str.slice(
      cleaned,
      Math.max(0, match.index - 20),
      match.index
    );
    if (!/\.\s*$/.test(before)) {
      errors.push(
        `${rel}:${lineAt(cleaned, match.index)}: unguarded into_boxed_slice()`
      );
    }
  }

  return errors;
};

const root = realpathSync(
  process.argv[2] ?? fileURLToPath(new URL("../../../", import.meta.url))
);
const nbeDir = join(root, "rust", "proofseam-kcheck-core", "src", "nbe");
const files = collectRustFiles(nbeDir);
const violations = Arr.flatMap(files, (file) => checkFile(root, file));

if (violations.length > 0) {
  process.stdout.write(
    Arr.join(
      Arr.map(violations, (line) => `kcheck alloc guard: ${line}\n`),
      ""
    )
  );
  process.exitCode = 1;
} else {
  process.stdout.write(`kcheck alloc guard: ok (${files.length} files)\n`);
  process.exitCode = 0;
}
