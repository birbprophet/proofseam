import { spawnSync } from "node:child_process";
import { realpathSync } from "node:fs";
import { join } from "node:path";

import { parseSpockModels } from "@milkenjoyer/formal/spock";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

export const spock = join(
  realpathSync(
    join(import.meta.dirname, "../../../node_modules/@milkenjoyer/formal")
  ),
  "../../spock-cli/vendor",
  `${process.platform}-${process.arch}`,
  process.platform === "win32" ? "spock.exe" : "spock"
);

export const invalidExpectations = (source: string) => {
  const parsed = spawnSync(spock, ["fmt", "-"], {
    input: source,
    encoding: "utf8",
    timeout: 5000,
  });
  if (parsed.status !== 0) return [parsed.stderr || "invalid Spock source"];
  const models = parseSpockModels(source);
  const clean = Str.replaceAll(
    /"(?:\\.|[^"\\])*"|\/\/[^\n]*|\/\*[\s\S]*?\*\//gu,
    " "
  )(source);
  if (Str.trim(clean) === "") return ["empty source"];
  const bodies = new Map<string, string>();
  for (const [, name, body] of Str.matchAll(/\bmodel\s+(\w+)\s*\{([^{}]*)\}/gu)(
    clean
  ))
    if (name !== undefined && body !== undefined) bodies.set(name, body);
  if (models.length !== bodies.size) return ["unparsed model"];
  const passing = new Set(
    Arr.map(
      Arr.filter(models, (m) => m.expect === "ok"),
      (m) => m.name
    )
  );
  return Arr.flatMap(models, ({ name, expect }) => {
    const body = bodies.get(name) ?? "";
    const declarations = [
      ...Str.matchAll(/(?:^|;)\s*expect\s*=\s*([^;]+)(?=;)/gu)(body),
    ];
    const own = declarations[0]?.[1];
    if (own === undefined) return [name];
    if (declarations.length > 1) return [name];
    const parent = /^\s*\.\.\s*(\w+)\s*;/u.exec(body)?.[1];
    if (expect === "ok" && parent !== undefined && !passing.has(parent))
      return [name];
    return [];
  });
};
