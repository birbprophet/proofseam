import { parseSpockModels } from "@milkenjoyer/formal/spock";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

export const invalidExpectations = (source: string) => {
  const models = parseSpockModels(source);
  const clean = Str.replaceAll(
    /"(?:\\.|[^"\\])*"|\/\/[^\n]*|\/\*[\s\S]*?\*\//gu,
    " "
  )(source);
  const bodies = new Map<string, string>();
  for (const [, name, body] of Str.matchAll(/\bmodel\s+(\w+)\s*\{([^{}]*)\}/gu)(
    clean
  ))
    if (name !== undefined && body !== undefined) bodies.set(name, body);
  const passing = new Set(
    Arr.map(
      Arr.filter(models, (m) => m.expect === "ok"),
      (m) => m.name
    )
  );
  return Arr.flatMap(models, ({ name, expect }) => {
    const body = bodies.get(name) ?? "";
    const own = /(?:^|;)\s*expect\s*=\s*([^;]+);/u.exec(body)?.[1];
    if (own === undefined) return [name];
    const parent = /^\s*\.\.\s*(\w+)\s*;/u.exec(body)?.[1];
    if (expect === "ok" && parent !== undefined && !passing.has(parent))
      return [name];
    return [];
  });
};
