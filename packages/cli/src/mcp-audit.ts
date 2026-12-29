import * as fs from "node:fs";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier/vacuity-gate";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Layer from "effect/Layer";
import * as M from "effect/Match";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import { STRICT, readUtf8Strict, requireUnlinkedPath } from "./cli-shared.ts";

const text = C.WellFormedString.check(S.isPattern(/\S/u));
const common = { cwd: S.optionalKey(text), target: S.optionalKey(text) };
const Evidence = S.Union([
  S.Struct({ id: text, justification: text }),
  S.Struct({ id: text, vector: C.ConformanceVector }),
]);
export const AssumptionArgs = S.Struct({
  ...common,
  evidence: S.optionalKey(S.Array(Evidence)),
});
export const SpecArgs = S.Struct({
  ...common,
  auditTimeoutMs: S.optionalKey(
    S.Int.check(S.isBetween({ minimum: 1, maximum: 3_600_000 }))
  ),
});
const Kind = S.Literals(["axiom", "opaque", "ffi"]);
const location = { id: text, file: text, name: text, line: S.Int };
const Assumptions = S.Struct({
  ok: S.Boolean,
  files: S.Int,
  declarations: S.Int,
  assumptions: S.Array(
    S.Struct({ ...location, kind: Kind, evidence: S.NullOr(Evidence) })
  ),
  missingEvidence: S.Array(text),
  closure: S.Array(S.Struct({ id: text, assumptions: S.Array(text) })),
});
const Issue = S.Literals([
  "unused-hypothesis",
  "tautological-conclusion",
  "false-precondition",
  "missing-boundary-case",
  "unsupported-statement",
  "surviving-mutant",
  "vacuous-theorem",
  "gate-inconclusive",
]);
const Diagnostic = S.Struct({ code: Issue, detail: text });
const Specs = S.Struct({
  ok: S.Boolean,
  files: S.Int,
  theorems: S.Array(
    S.Struct({
      ...location,
      diagnostics: S.Array(Diagnostic),
      verdict: V.VacuityVerdict,
      required: S.Array(V.MutationSpec),
      results: S.Array(V.MutationResult),
      digest: S.NullOr(C.Sha256Digest),
    })
  ),
});
interface Decl extends S.Struct.Type<typeof location> {
  readonly source: string;
  readonly body: string;
  readonly kind: typeof Kind.Type | undefined;
  readonly theorem: boolean;
}
const skip = new Set(["node_modules", "target", "dist", "build", "vendor"]);
const filesIn = (root: string, dir = ""): string[] =>
  A.flatMap(
    fs.readdirSync(path.join(root, dir), { withFileTypes: true }),
    (entry) => {
      const file = path.join(dir, entry.name);
      if (entry.isDirectory())
        return T.startsWith(".")(entry.name) || skip.has(entry.name)
          ? []
          : filesIn(root, file);
      return entry.isFile() && /\.(?:lean|rs)$/u.test(file) ? [file] : [];
    }
  );
const blank = (s: string) => T.replace(/[^\n]/g, " ")(s);
const mask = (source: string, rust: boolean) => {
  const token = rust
    ? /\/\/[^\n]*|\/\*|r(#{0,255})"[\s\S]*?"\1|"(?:\\[\s\S]|[^"\\])*"|'(?:\\.|[^'\\])'/gu
    : /--[^\n]*|\/-|r(#{0,255})"[\s\S]*?"\1|"(?:\\[\s\S]|[^"\\])*"/gu;
  const nested = rust ? /\/\*|\*\//gu : /\/-|-\//gu;
  let out = "",
    pos = 0;
  for (let m = token.exec(source); m; m = token.exec(source)) {
    if (m[0] === "/*" || m[0] === "/-") {
      nested.lastIndex = token.lastIndex;
      let depth = 1;
      while (depth > 0) {
        const marker = nested.exec(source);
        if (!marker) throw new Error("Unterminated block comment");
        depth += marker[0] === m[0] ? 1 : -1;
      }
      token.lastIndex = nested.lastIndex;
    }
    out +=
      T.slice(pos, m.index)(source) +
      blank(T.slice(m.index, token.lastIndex)(source));
    pos = token.lastIndex;
  }
  return out + T.slice(pos)(source);
};
const declarations = (root: string, file: string) => {
  const source = readUtf8Strict(path.join(root, file));
  const rust = T.endsWith(".rs")(file);
  const code = mask(source, rust);
  const pattern = rust
    ? /\b(extern)\s*\{|\b(extern\s+)?(fn|static|const)\s+(?:mut\s+)?(?!fn\b|unsafe\b|extern\b)([\p{L}_][\p{L}\p{N}_]*)|[{}]/gu
    : /^[ \t]*((?:@\[[^\]]*\]\s*|(?:private|public|protected|noncomputable|unsafe|partial|meta)\s+)*)(namespace|section|end|axiom|opaque|theorem|lemma|def|abbrev|instance|structure|inductive|variable|example)\b(?:[ \t]+([\p{L}_][\p{L}\p{N}_'.!?]*))?/gmu;
  const matches = A.filter(
    Array.from(T.matchAll(pattern)(code)),
    (m): m is RegExpExecArray => m.index !== undefined
  );
  const scopes: string[] = [];
  const out: Decl[] = [];
  let previous = 0,
    line = 1;
  let depth = 0,
    foreign = 0;
  for (const [i, m] of matches.entries()) {
    const [, attr, tag, raw] = rust ? [m[0], m[2], m[3], m[4]] : m;
    if (rust && !tag) {
      if (m[0] === "}") {
        if (depth === foreign) foreign = 0;
        depth--;
      } else {
        depth++;
        if (m[1]) foreign = depth;
      }
      continue;
    }
    if (tag === "namespace" || tag === "section") {
      scopes.push(tag === "section" ? "" : (raw ?? ""));
      continue;
    }
    if (tag === "end") {
      scopes.pop();
      continue;
    }
    if (!raw || tag === "variable" || tag === "example") continue;
    const name = A.join(A.filter([...scopes, raw], Boolean), ".");
    line += T.split("\n")(T.slice(previous, m.index)(code)).length - 1;
    previous = m.index;
    const id = file + "#" + name + "@" + line;
    const base = S.is(Kind)(tag) ? tag : undefined;
    const kind = foreign !== 0 || /\bextern\b/u.test(attr ?? "") ? "ffi" : base;
    let end = matches[i + 1]?.index;
    if (rust) {
      const tail = T.slice(m.index + m[0].length)(code);
      let level = 0;
      for (const b of T.matchAll(/[{};]/gu)(tail)) {
        if (b[0] === "{") level++;
        else if (b[0] === "}") level--;
        if (level <= 0) {
          end = m.index + m[0].length + (b.index ?? 0);
          break;
        }
      }
    }
    out.push({
      name,
      line,
      file,
      id,
      source,
      body: T.slice(m.index + m[0].length, end)(code),
      kind,
      theorem: tag === "theorem" || tag === "lemma",
    });
  }
  return out;
};
const select = (all: readonly Decl[], target: string | undefined) => {
  if (target === undefined) return all;
  const found = A.filter(all, (d) => d.name === target || d.id === target);
  if (found.length !== 1)
    throw new Error("Expected one declaration matching " + target);
  return found;
};
const loc = ({ file, name, line, id }: Decl) => ({ file, name, line, id });
const leaf = (s: string) => T.split(".")(s).at(-1) ?? s;
const audit = (
  all: readonly Decl[],
  files: number,
  args: typeof AssumptionArgs.Type
) => {
  const callers = new Map<string, Set<Decl>>();
  const key = (d: Decl, ref: string) => path.extname(d.file) + ":" + ref;
  for (const d of all) {
    for (const ref of T.matchAll(/[\p{L}_][\p{L}\p{N}_'!?]*/gu)(d.body)) {
      const group = callers.get(key(d, ref[0])) ?? new Set<Decl>();
      group.add(d);
      callers.set(key(d, ref[0]), group);
    }
  }
  const roots = new Set(select(all, args.target));
  const closure = new Map<Decl, string[]>();
  const evidence = new Map(
    A.map(args.evidence ?? [], (item) => [item.id, item] as const)
  );
  if (evidence.size !== args.evidence?.length && args.evidence !== undefined)
    throw new Error("Duplicate evidence ID");
  for (const id of evidence.keys()) {
    if (!A.some(all, (d) => d.id === id && d.kind !== undefined))
      throw new Error("Unknown assumption ID " + id);
  }
  const assumptions = A.flatMap(all, (d) => {
    if (!d.kind) return [];
    const reached = new Set([d]);
    let used = false;
    for (const node of reached) {
      if (roots.has(node)) {
        used = true;
        const ids = closure.get(node) ?? [];
        ids.push(d.id);
        closure.set(node, ids);
      }
      for (const caller of callers.get(key(node, leaf(node.name))) ?? [])
        reached.add(caller);
    }
    return used
      ? [{ ...loc(d), kind: d.kind, evidence: evidence.get(d.id) ?? null }]
      : [];
  });
  const missingEvidence = A.map(
    A.filter(assumptions, (a) => !a.evidence),
    (a) => a.id
  );
  return S.decodeSync(Assumptions)(
    {
      ok: all.length > 0 && missingEvidence.length === 0,
      files,
      declarations: all.length,
      assumptions,
      missingEvidence,
      closure: A.map([...roots], (d) => ({
        id: d.id,
        assumptions: closure.get(d) ?? [],
      })),
    },
    STRICT
  );
};
const diagnostics = (d: Decl) => {
  const issues: Array<typeof Diagnostic.Type> = [];
  const [header, ...rest] = T.split(":=")(d.body);
  const binders = /[({]\s*([\p{L}_][\p{L}\p{N}_' \t]*)\s*:\s*([^)}]*)[)}]/gu;
  const goal = T.trim(T.replace(binders, "")(header));
  const candidates = V.boundaryRefuteCandidates(header);
  const compact = T.replace(/\s+/gu, "")(header);
  if (!T.startsWith(":")(goal) || rest.length === 0)
    issues.push({ code: "unsupported-statement", detail: d.name });
  if (
    /(?:^:|→|->|,)\s*\(*\s*True\s*\)*\s*$/u.test(goal) ||
    /:\s*(\w+)\s*=\s*\1\s*$/u.test(goal)
  )
    issues.push({ code: "tautological-conclusion", detail: goal });
  if (/(?:^:|→|->|,)\s*\(*\s*False\s*\)*\s*(?:→|->)/u.test(goal))
    issues.push({ code: "false-precondition", detail: goal });
  for (const b of T.matchAll(binders)(header)) {
    const type = T.trim(b[2] ?? "");
    if (type === "False")
      issues.push({ code: "false-precondition", detail: b[0] });
    const refs = new Set(
      A.map(
        Array.from(
          T.matchAll(/[\p{L}_][\p{L}\p{N}_']*/gu)(
            T.slice((b.index ?? 0) + b[0].length)(d.body)
          )
        ),
        (r) => r[0]
      )
    );
    for (const name of T.split(/\s+/u)(T.trim(b[1] ?? ""))) {
      if (!refs.has(name))
        issues.push({ code: "unused-hypothesis", detail: name });
      if (/^(Nat|Int|UInt\d+|Int\d+|List\b)/u.test(type)) {
        const edge = T.startsWith("List")(type) ? "[]" : "0";
        const excludes = A.some(
          [
            name + ">" + edge,
            edge + "<" + name,
            name + "≠" + edge,
            edge + "≠" + name,
          ],
          (fragment) => T.includes(fragment)(compact)
        );
        const partial = A.some([".head", ".tail", ".get"], (op) =>
          T.includes(name + op)(compact)
        );
        if ((excludes || partial) && candidates.includes(edge))
          issues.push({
            code: "missing-boundary-case",
            detail: name + " = " + edge,
          });
      }
    }
  }
  return issues;
};
const inspect = (d: Decl, run: boolean, timeoutMs?: number) =>
  E.gen(function* () {
    const input = {
      source: d.source,
      target: d.name,
      ...(timeoutMs === undefined ? {} : { timeoutMs }),
    };
    const issues = diagnostics(d);
    const checked = run
      ? yield* E.result(
          E.scoped(
            E.flatMap(Layer.build(NodeServices.layer), (services) =>
              E.provide(V.runVacuityGate(input), services)
            )
          )
        )
      : undefined;
    const gate = checked && R.isSuccess(checked) ? checked.success : undefined;
    const failure =
      checked && R.isFailure(checked) ? checked.failure : undefined;
    const verdict =
      gate?.verdict ??
      (failure && "code" in failure && failure.code === "vacuous-theorem"
        ? "vacuous"
        : "inconclusive");
    M.value(verdict).pipe(
      M.when("vacuous", () =>
        issues.push({
          code: failure ? "vacuous-theorem" : "surviving-mutant",
          detail: failure?.message ?? d.name,
        })
      ),
      M.when("inconclusive", () =>
        issues.push({
          code: "gate-inconclusive",
          detail:
            failure?.message ??
            (run
              ? "Incomplete mutation coverage"
              : "Select a target to run the gate"),
        })
      ),
      M.when("sound", () => undefined),
      M.exhaustive
    );
    return {
      ...loc(d),
      diagnostics: issues,
      verdict,
      required:
        gate?.required ?? A.map(V.generateMutations(input), (m) => m.spec),
      results: gate?.results ?? [],
      digest: gate?.digest ?? null,
    };
  });
export const runAudit = ({
  name,
  raw,
}: {
  name: "audit_assumptions" | "spec_audit";
  raw: unknown;
}) =>
  E.gen(function* () {
    const decoded = S.decodeUnknownResult(
      name === "audit_assumptions" ? AssumptionArgs : SpecArgs
    )(raw === undefined ? {} : raw, STRICT);
    if (R.isFailure(decoded))
      return {
        ok: false,
        code: "PROOFSEAM_INVALID_ARGUMENT",
        message: decoded.failure.message,
      };
    const args = decoded.success;
    const root = requireUnlinkedPath({
      targetPath: args.cwd ?? ".",
      kind: "directory",
    });
    const files = A.sort(filesIn(root), T.Order);
    const all = A.flatMap(files, (file) => declarations(root, file));
    if (name === "audit_assumptions") return audit(all, files.length, args);
    const chosen = select(
      A.filter(all, (d) => d.theorem),
      args.target
    );
    const theorems = yield* E.forEach(
      chosen,
      (d) =>
        inspect(
          d,
          args.target !== undefined,
          "auditTimeoutMs" in args ? args.auditTimeoutMs : undefined
        ),
      { concurrency: 1 }
    );
    return yield* S.decodeEffect(Specs)(
      {
        ok:
          theorems.length > 0 &&
          A.every(theorems, (t) => t.diagnostics.length === 0),
        files: files.length,
        theorems,
      },
      STRICT
    );
  }).pipe(
    E.catchCause((c) =>
      E.succeed({
        ok: false,
        code: "PROOFSEAM_AUDIT_ERROR",
        message: String(c),
      })
    )
  );
