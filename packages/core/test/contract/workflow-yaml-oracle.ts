import * as Yaml from "yaml";

export type Decoded =
  | { readonly ok: true; readonly value: unknown }
  | { readonly ok: false; readonly reason: string };

const refused = (reason: string): Decoded => ({ ok: false, reason });
const UNPRINTABLE =
  /[^\t\n\r\u0020-\u007e\u0085\u00a0-\ud7ff\ue000-\ufffd\u{10000}-\u{10ffff}]/u;

const convert = (node: unknown): Decoded => {
  if (node === null) return { ok: true, value: null };
  if (!Yaml.isNode(node) || Yaml.isAlias(node)) return refused("alias");
  if (node.anchor !== undefined) return refused("anchor");
  if (node.tag !== undefined) return refused("tag");
  if (Yaml.isScalar(node))
    return typeof node.value === "number" && !Number.isFinite(node.value)
      ? refused("non-finite number")
      : { ok: true, value: node.value };
  if (Yaml.isSeq(node)) {
    const items: Array<unknown> = [];
    for (const item of node.items) {
      const next = convert(item);
      if (!next.ok) return next;
      items.push(next.value);
    }
    return { ok: true, value: items };
  }
  if (!Yaml.isMap(node)) return refused("unknown node");
  const out: Record<string, unknown> = {};
  for (const { key, value } of node.items) {
    const name = convert(key);
    if (!name.ok) return name;
    if (typeof name.value !== "string") return refused("non-string key");
    if (name.value === "<<") return refused("merge key");
    const next = convert(value);
    if (!next.ok) return next;
    Object.defineProperty(out, name.value, {
      value: next.value,
      enumerable: true,
      configurable: true,
      writable: true,
    });
  }
  return { ok: true, value: out };
};

export const decodeReference = (raw: string): Decoded => {
  if (UNPRINTABLE.test(raw)) return refused("unprintable character");
  const docs = Yaml.parseAllDocuments(raw, {
    version: "1.2",
    schema: "core",
    strict: true,
    uniqueKeys: true,
    merge: false,
    logLevel: "silent",
  });
  const [doc] = docs;
  if (doc === undefined || docs.length !== 1)
    return refused(`${String(docs.length)} documents`);
  const [problem] = [...doc.errors, ...doc.warnings];
  return problem === undefined ? convert(doc.contents) : refused(problem.code);
};
