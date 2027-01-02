import * as R from "effect/Result";
import * as Str from "effect/String";

export interface WireFieldSpec {
  readonly name: string;
  readonly wireType: string;
  readonly optional: boolean;
}

const normalizeRustType = (
  raw: string
): { readonly wireType: string; readonly optional: boolean } => {
  const trimmed = Str.replace(/\s+/gu, "")(raw);
  const optMatch = /^Option<(.+)>$/u.exec(trimmed);
  if (optMatch?.[1] !== undefined) {
    const inner = normalizeRustType(optMatch[1]);
    return { wireType: inner.wireType, optional: true };
  }
  const vecMatch = /^Vec<(.+)>$/u.exec(trimmed);
  if (vecMatch?.[1] !== undefined) {
    const inner = normalizeRustType(vecMatch[1]);
    return { wireType: `array<${inner.wireType}>`, optional: false };
  }
  if (
    /^(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)$/u.test(trimmed)
  )
    return { wireType: "integer", optional: false };
  if (/^(?:f32|f64)$/u.test(trimmed))
    return { wireType: "number", optional: false };
  if (trimmed === "bool") return { wireType: "boolean", optional: false };
  if (trimmed === "String" || trimmed === "&str" || trimmed === "&'staticstr")
    return { wireType: "string", optional: false };
  return { wireType: trimmed, optional: false };
};

const stripRustComments = (source: string): R.Result<string, string> => {
  let out = "";
  let i = 0;
  const len = source.length;
  while (i < len) {
    const ch = source[i] ?? "";
    if (ch === "/" && source[i + 1] === "/") {
      i += 2;
      while (i < len && source[i] !== "\n") i += 1;
      out += "\n";
      continue;
    }
    if (ch === "/" && source[i + 1] === "*") {
      i += 2;
      let depth = 1;
      while (i + 1 < len && depth > 0) {
        if (source[i] === "/" && source[i + 1] === "*") {
          depth += 1;
          i += 2;
        } else if (source[i] === "*" && source[i + 1] === "/") {
          depth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      if (depth !== 0) return R.fail("Unterminated Rust block comment");
      out += " ";
      continue;
    }
    out += ch;
    i += 1;
  }
  return R.succeed(out);
};

const extractRustWireSchema = (
  source: string,
  symbol: string
): R.Result<ReadonlyArray<WireFieldSpec>, string> => {
  const cleanRes = stripRustComments(source);
  if (R.isFailure(cleanRes)) return R.fail(cleanRes.failure);
  const clean = cleanRes.success;
  const structRe = new RegExp(
    `(?:^|[\\s;])(?:pub(?:\\([^)]*\\))?\\s+)?struct\\s+${symbol}\\s*\\{`,
    "gu"
  );
  const matches = [...clean.matchAll(structRe)];
  if (matches.length === 0) return R.fail(`Rust struct '${symbol}' not found`);
  if (matches.length > 1) return R.fail(`Ambiguous Rust struct '${symbol}'`);
  const hit = matches[0];
  if (hit === undefined) return R.fail(`Rust struct '${symbol}' not found`);
  const openIdx = hit.index + hit[0].length - 1;
  let depth = 0;
  let closeIdx = -1;
  for (let i = openIdx; i < clean.length; i += 1) {
    if (clean[i] === "{") depth += 1;
    else if (clean[i] === "}") {
      depth -= 1;
      if (depth === 0) {
        closeIdx = i;
        break;
      }
    }
  }
  if (closeIdx < 0) return R.fail(`Unterminated Rust struct '${symbol}'`);
  const body = Str.slice(openIdx + 1, closeIdx)(clean);
  if (/#\[\s*cfg(?:_attr)?\s*\(/u.test(body))
    return R.fail(
      `Rust struct '${symbol}' uses conditional compilation #[cfg]`
    );
  const fields: Array<WireFieldSpec> = [];
  const rawParts: Array<string> = [];
  let cur = "";
  let angle = 0;
  let paren = 0;
  let bracket = 0;
  for (let i = 0; i < body.length; i += 1) {
    const ch = body[i] ?? "";
    if (ch === "<") angle += 1;
    else if (ch === ">" && angle > 0) angle -= 1;
    else if (ch === "(") paren += 1;
    else if (ch === ")" && paren > 0) paren -= 1;
    else if (ch === "[") bracket += 1;
    else if (ch === "]" && bracket > 0) bracket -= 1;
    if (ch === "," && angle === 0 && paren === 0 && bracket === 0) {
      if (Str.trim(cur) !== "") rawParts.push(Str.trim(cur));
      cur = "";
    } else {
      cur += ch;
    }
  }
  if (Str.trim(cur) !== "") rawParts.push(Str.trim(cur));
  for (const part of rawParts) {
    const renameMatch =
      /#\[\s*serde\([^)]*rename\s*=\s*"([^"]+)"[^)]*\)\s*\]/u.exec(part);
    const stripped = Str.trim(Str.replace(/#\[[^\]]*\]/gu, "")(part));
    const fieldMatch =
      /^(?:pub(?:\([^)]*\))?\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)$/su.exec(
        stripped
      );
    const rawName = fieldMatch?.[1];
    const rawType = fieldMatch?.[2];
    if (rawName === undefined || rawType === undefined)
      return R.fail(
        `Unparseable Rust struct field in '${symbol}': ${stripped}`
      );
    const fieldName = renameMatch?.[1] ?? rawName;
    const norm = normalizeRustType(rawType);
    fields.push({
      name: fieldName,
      wireType: norm.wireType,
      optional: norm.optional,
    });
  }
  if (fields.length === 0)
    return R.fail(`Rust struct '${symbol}' declares no fields`);
  return R.succeed(fields);
};

export const rustWireOps = {
  extractRustWireSchema,
} as const;
