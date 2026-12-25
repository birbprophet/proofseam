import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { encodeSeamValue } from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  sha256Digest,
  WellFormedString as NE,
  strict,
} from "./text.ts";

export const SEAM_MANIFEST_RATCHET_SCHEMA_VERSION =
  "seam-manifest-ratchet/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
const SourceFile = NE.check(
  S.makeFilter(
    (p: string) =>
      (Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part)) &&
        /\.(?:rs|[cm]?tsx?)$/u.test(p)) ||
      "path must be a normalized Rust or TypeScript repo file"
  )
);
const Label = NE.check(S.isPattern(/^[A-Za-z0-9][A-Za-z0-9_:./-]*$/u));
const Identifier = NE.check(S.isPattern(/^[A-Za-z_][A-Za-z0-9_]*$/u));
const Reason = NE.check(
  S.makeFilter((r: string) => Str.trim(r) !== "" || "reason must not be blank")
);
const Count = S.Int.check(S.isGreaterThanOrEqualTo(0));

export const SeamGuarantee = St({
  kind: Lit(["invariant", "step-property", "property", "theorem"]),
  name: NE.check(
    S.makeFilter(
      (n: string) =>
        !/#(?:statement|invariant)=/u.test(n) ||
        "guarantee name must not contain a pin suffix"
    )
  ),
  statementHash: Opt(H),
  invariantDigest: Opt(H),
});
export type SeamGuarantee = typeof SeamGuarantee.Type;

export const SeamEntrypoint = St({
  file: SourceFile,
  symbol: Identifier,
  exercisedBy: S.NonEmptyArray(SourceFile),
}).check(
  S.makeFilter(
    (e) =>
      (kit.uniqueBy(e.exercisedBy, (f) => f) &&
        !e.exercisedBy.includes(e.file)) ||
      "exercisers must be unique files other than the entrypoint"
  )
);
export type SeamEntrypoint = typeof SeamEntrypoint.Type;

export const SeamControl = S.TaggedUnion({
  mutation: {
    id: Label,
    targetFile: SourceFile,
    find: S.NonEmptyString,
    replace: S.String,
    testFile: SourceFile,
    expectedFailure: Reason,
  },
  reported: { id: Label, testFile: SourceFile },
});
export type SeamControl = typeof SeamControl.Type;

export const SeamParityStream = St({
  stream: Label,
  minVectors: S.Int.check(S.isGreaterThanOrEqualTo(1)),
  rustFile: SourceFile.check(S.isPattern(/\.rs$/u)),
  tsFile: SourceFile.check(S.isPattern(/\.[cm]?tsx?$/u)),
});
export type SeamParityStream = typeof SeamParityStream.Type;

const entrypointKey = (e: SeamEntrypoint) => `${e.file}#${e.symbol}`;
const guaranteeKey = (g: SeamGuarantee) => `${g.kind}:${g.name}`;
const pinsOf = (g: SeamGuarantee): ReadonlyArray<string> => [
  ...(g.statementHash === undefined ? [] : [`#statement=${g.statementHash}`]),
  ...(g.invariantDigest === undefined
    ? []
    : [`#invariant=${g.invariantDigest}`]),
];
const PIN_KINDS = ["#statement=", "#invariant="] as const;
const keepsPins = (from: string, to: string) =>
  Arr.every(
    PIN_KINDS,
    (kind) => !Str.includes(kind)(from) || Str.includes(kind)(to)
  );
const pinnedKey = (g: SeamGuarantee) =>
  `${guaranteeKey(g)}${Arr.join(pinsOf(g), "")}`;

export const SeamManifestEntry = St({
  id: Label,
  guarantees: S.NonEmptyArray(SeamGuarantee),
  entrypoints: S.NonEmptyArray(SeamEntrypoint),
  controls: S.NonEmptyArray(SeamControl),
  parity: A(SeamParityStream),
  openObligations: A(St({ id: Label, reason: Reason })),
}).check(
  S.makeFilter(
    (s) =>
      (kit.uniqueBy(s.guarantees, guaranteeKey) &&
        kit.uniqueBy(s.entrypoints, entrypointKey) &&
        kit.uniqueBy(s.openObligations, (o) => o.id)) ||
      "guarantees, entrypoints, and open obligations must be unique"
  )
);
export type SeamManifestEntry = typeof SeamManifestEntry.Type;

export const SeamManifest = St({
  schemaVersion: L(SEAM_MANIFEST_RATCHET_SCHEMA_VERSION),
  seams: S.NonEmptyArray(SeamManifestEntry),
}).check(
  S.makeFilter(
    (m) =>
      (kit.uniqueBy(m.seams, (s) => s.id) &&
        kit.uniqueBy(
          Arr.flatMap(m.seams, (s) => s.controls),
          (c) => c.id
        ) &&
        kit.uniqueBy(
          Arr.flatMap(m.seams, (s) => s.parity),
          (p) => p.stream
        )) ||
      "seam, control, and parity stream ids must be unique in the manifest"
  )
);
export type SeamManifest = typeof SeamManifest.Type;

export const SeamRatchetItem = Lit([
  "guarantee",
  "entrypoint",
  "exerciser",
  "control",
]);
export type SeamRatchetItem = typeof SeamRatchetItem.Type;

export const SeamReplacement = St({
  seam: Label,
  item: SeamRatchetItem,
  from: NE,
  to: NE,
  reason: Reason,
});
export type SeamReplacement = typeof SeamReplacement.Type;

export const SeamEvidence = St({
  manifestDigest: H,
  sourcesDigest: H,
  guarantees: A(
    St({
      seam: Label,
      ...SeamGuarantee.fields,
      outcome: Lit(["proved", "refuted", "inconclusive"]),
    })
  ),
  mutations: A(
    St({
      seam: Label,
      id: Label,
      outcome: Lit(["killed", "survived", "inconclusive"]),
    })
  ),
  runs: A(St({ seam: Label, exitCode: S.Int, output: S.String })),
  paired: A(
    St({
      seam: Label,
      stream: Label,
      cases: A(St({ caseId: NE, rust: Opt(S.Json), ts: Opt(S.Json) })),
    })
  ),
});
export type SeamEvidence = typeof SeamEvidence.Type;

export const SeamRatchetAnchor = S.TaggedUnion({
  baseManifest: { manifest: SeamManifest },
  bootstrap: { reason: Reason },
});
export type SeamRatchetAnchor = typeof SeamRatchetAnchor.Type;

export const SeamRatchetRequest = St({
  schemaVersion: L(SEAM_MANIFEST_RATCHET_SCHEMA_VERSION),
  manifest: SeamManifest,
  anchor: SeamRatchetAnchor,
  evidence: SeamEvidence,
  replacements: Opt(A(SeamReplacement)),
});
export type SeamRatchetRequest = typeof SeamRatchetRequest.Type;

export const SeamRatchetViolationCode = Lit([
  "invalid-input",
  "unresolved-source",
  "stale-evidence",
  "seam-dropped",
  "item-dropped",
  "parity-floor-weakened",
  "stale-replacement",
  "unwired-entrypoint",
  "unwired-control",
  "unwired-parity",
  "unregistered-control",
  "duplicate-control",
  "missing-parity",
  "guarantee-unproved",
  "control-not-killed",
  "parity-not-reported",
  "parity-mismatch",
  "parity-below-floor",
  "failed-run",
  "malformed-report",
  "duplicate-evidence",
  "undeclared-evidence",
]);
export type SeamRatchetViolationCode = typeof SeamRatchetViolationCode.Type;

export const SeamRatchetFinding = St({
  code: SeamRatchetViolationCode,
  seam: NE,
  target: NE,
  message: NE,
});
export type SeamRatchetFinding = typeof SeamRatchetFinding.Type;

export const SeamParityReport = St({
  seam: NE,
  stream: NE,
  basis: Lit(["reported", "paired"]),
  vectors: Count,
  mismatches: Count,
  minVectors: Count,
  firstMismatch: Opt(NE),
});
export type SeamParityReport = typeof SeamParityReport.Type;

const Totals = St({
  seams: Count,
  guarantees: Count,
  entrypoints: Count,
  controlsKilled: Count,
  parityVectors: Count,
});

export const SeamRatchetVerdict = St({
  schemaVersion: L(SEAM_MANIFEST_RATCHET_SCHEMA_VERSION),
  accepted: S.Boolean,
  anchor: Lit(["none", "bootstrap", "base-manifest"]),
  manifestDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  totals: Totals,
  parity: A(SeamParityReport),
  replaced: A(SeamReplacement),
  violations: A(SeamRatchetFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type SeamRatchetVerdict = typeof SeamRatchetVerdict.Type;

export interface SeamSource {
  readonly path: string;
  readonly content: string | null;
}

const manifestJson = S.encodeSync(SeamManifest);
export const computeSeamManifestDigest = (manifest: SeamManifest): H =>
  digestOf("seam-manifest/1", [canonicalJson(manifestJson(manifest))]);

export const computeSeamSourcesDigest = (
  sources: ReadonlyArray<SeamSource>
): H =>
  digestOf(
    "seam-sources/1",
    Arr.map(
      kit.sortBy(sources, (s) => s.path),
      (s) => [s.path, s.content === null ? null : sha256Digest(s.content)]
    )
  );

export const seamControlKey = (control: SeamControl): string =>
  `${control.id}@${digestOf("seam-control/1", [canonicalJson({ ...control })])}`;

export const seamSourcePaths = (
  manifest: SeamManifest
): ReadonlyArray<string> =>
  Arr.sort(
    Arr.dedupe(
      Arr.flatMap(manifest.seams, (s) => [
        ...Arr.flatMap(s.entrypoints, (e) => [e.file, ...e.exercisedBy]),
        ...Arr.flatMap(s.controls, (c) =>
          c._tag === "mutation" ? [c.targetFile, c.testFile] : [c.testFile]
        ),
        ...Arr.flatMap(s.parity, (p) => [p.rustFile, p.tsFile]),
      ])
    ),
    Order.String
  );

const EMPTY_TOTALS: typeof Totals.Type = {
  seams: 0,
  guarantees: 0,
  entrypoints: 0,
  controlsKilled: 0,
  parityVectors: 0,
};

const buildVerdict = (
  body: Omit<SeamRatchetVerdict, "schemaVersion" | "accepted" | "verdictDigest">
): SeamRatchetVerdict => {
  const violations = kit.sortBy(body.violations, (f) =>
    canonicalJson([f.code, f.seam, f.target, f.message])
  );
  const sealed = {
    schemaVersion: SEAM_MANIFEST_RATCHET_SCHEMA_VERSION,
    accepted: violations.length === 0,
    ...body,
    violations,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("seam-ratchet-verdict/1", [
      canonicalJson({
        ...sealed,
        totals: { ...sealed.totals },
        parity: Arr.map(sealed.parity, (p) => ({ ...p })),
        replaced: Arr.map(sealed.replaced, (r) => ({ ...r })),
        violations: Arr.map(violations, (f) => ({ ...f })),
      }),
    ]),
  };
};

export const refuseSeamRatchet = (message: string): SeamRatchetVerdict =>
  buildVerdict({
    anchor: "none",
    manifestDigest: null,
    sourcesDigest: null,
    totals: EMPTY_TOTALS,
    parity: [],
    replaced: [],
    violations: [
      { code: "invalid-input", seam: "<input>", target: "<input>", message },
    ],
  });

const JSON_TOKEN =
  /"(?:[^"\\]|\\[\s\S])*"|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?|[\s\S]/gu;
const NUMBER = /^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/u;
const INTEGER = /^(?:0|-?[1-9]\d*)$/u;
const INTEGER_FIELDS: ReadonlySet<string> = new Set(["minVectors", "exitCode"]);

const decimalOf = (token: string): string => {
  const [, sign = "", whole = "", part = "", power = "0"] =
    NUMBER.exec(token) ?? [];
  const digits = Str.replace(/^0+/u, "")(whole + part);
  const kept = Str.replace(/0+$/u, "")(digits);
  const scale =
    BigInt(power) - BigInt(part.length - (digits.length - kept.length));
  return kept === "" ? "0" : `${sign}${kept}e${String(scale)}`;
};

const inexactNumber = (raw: string): string | undefined => {
  let key: string | undefined;
  let text: string | undefined;
  for (const [token] of Str.matchAll(JSON_TOKEN)(raw)) {
    if (/\s/u.test(token) && token.length === 1) continue;
    if (token === ":" && text !== undefined) {
      const name = parseStrictJson(text);
      key =
        Result.isSuccess(name) && typeof name.success === "string"
          ? name.success
          : undefined;
      text = undefined;
      continue;
    }
    if (NUMBER.test(token)) {
      if (decimalOf(token) !== decimalOf(String(Number(token)))) return token;
      if (key !== undefined && INTEGER_FIELDS.has(key) && !INTEGER.test(token))
        return token;
    }
    text = Str.startsWith('"')(token) ? token : undefined;
    key = undefined;
  }
  return undefined;
};

const parseExactJson = (raw: string): Result.Result<S.Json, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed) && parsed.failure.code !== "inexact-json-number")
    return Result.fail(parsed.failure.message);
  const inexact = inexactNumber(raw);
  return inexact === undefined
    ? Result.mapError(parsed, (e) => e.message)
    : Result.fail(`JSON number is not exact: ${inexact}`);
};

export const decodeSeamManifestJson = (
  raw: string
): Result.Result<SeamManifest, string> => {
  const parsed = parseExactJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
  return Result.mapError(
    S.decodeUnknownResult(SeamManifest)(parsed.success, strict),
    (e) => `Invalid seam manifest: ${e.message}`
  );
};

export const decodeSeamRatchetRequestJson = (
  raw: string
): Result.Result<SeamRatchetRequest, string> => {
  const parsed = parseExactJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
  return Result.mapError(
    S.decodeUnknownResult(SeamRatchetRequest)(parsed.success, strict),
    (e) => `Invalid seam-manifest gate input: ${e.message}`
  );
};

interface ScannedSource {
  readonly raw: string;
  readonly text: string;
  readonly code: string;
}

const blank = (s: string) =>
  Str.replace(
    /[^\n\r\u2028\u2029]/gu,
    " "
  )(Str.replace(/[\u{10000}-\u{10ffff}]/gu, "  ")(s));
const RUST_LINE = /[^\n]*/uy;
const RUST_CHAR = /'(?:\\(?:u\{[0-9a-fA-F_]+\}|x[0-9a-fA-F]{2}|.)|[^\\'\n])'/uy;
const RUST_STRING = /b?"(?:[^"\\]|\\[\s\S])*"/uy;
const RUST_RAW = /b?r(#*)"[\s\S]*?"\1(?!#)/uy;
const PART = String.raw`[\p{ID_Continue}$]`;
const ESCAPE = String.raw`\\u\{[0-9a-fA-F]+\}`;
const STARTS = String.raw`(?<!${PART}|\\|${ESCAPE})`;
const ENDS = String.raw`(?!${PART}|\\)`;
const NAME = String.raw`(?:${PART}|${ESCAPE}|\\)+`;
const WORD_END = /[A-Za-z0-9_]$/u;

const matchAt = (re: RegExp, s: string, at: number): string | undefined => {
  re.lastIndex = at;
  return re.exec(s)?.[0];
};

const rustCommentEnd = (raw: string, at: number): number => {
  let depth = 0;
  for (let i = at; i < raw.length; i += 1) {
    const two = Str.slice(i, i + 2)(raw);
    if (two === "/*") {
      depth += 1;
      i += 1;
    } else if (two === "*/") {
      depth -= 1;
      i += 1;
      if (depth === 0) return i + 1;
    }
  }
  return -1;
};

const scanRust = (raw: string): ScannedSource | undefined => {
  let text = "";
  let code = "";
  let at = 0;
  const emit = (shown: string, executable: string) => {
    text += shown;
    code += executable;
    at += shown.length;
  };
  while (at < raw.length) {
    const two = Str.slice(at, at + 2)(raw);
    if (two === "//" || two === "/*") {
      const end =
        two === "/*"
          ? rustCommentEnd(raw, at)
          : at + (matchAt(RUST_LINE, raw, at) ?? "").length;
      if (end < 0) return undefined;
      const comment = blank(Str.slice(at, end)(raw));
      emit(comment, comment);
      continue;
    }
    const ch = raw[at] ?? "";
    const token =
      (WORD_END.test(Str.slice(-1)(code))
        ? undefined
        : (matchAt(RUST_RAW, raw, at) ?? matchAt(RUST_STRING, raw, at))) ??
      matchAt(RUST_CHAR, raw, at);
    if (token !== undefined) emit(token, blank(token));
    else if (ch === '"') return undefined;
    else emit(ch, ch);
  }
  return { raw, text, code };
};

const TS_GAP = /\s+|\/\/[^\n\r\u2028\u2029]*|\/\*[\s\S]*?\*\//uy;
const TS_HASHBANG = /(?<=^\ufeff?)#![^\n\r\u2028\u2029]*/uy;
const TS_NUMBER =
  /(?:0[xob][0-9a-f_]+|(?:\d[\d_]*(?:\.[\d_]*)?|\.\d[\d_]*)(?:e[+-]?\d[\d_]*)?)n?/iuy;
const TS_WORD = new RegExp(
  String.raw`(?:[\p{ID_Start}$_]|\\u[0-9a-fA-F]{4}|${ESCAPE})(?:${PART}|\\u[0-9a-fA-F]{4}|${ESCAPE})*`,
  "uy"
);
const TS_STRING =
  /"(?:[^"\\\n\r]|\\(?:\r\n|[\s\S]))*"|'(?:[^'\\\n\r]|\\(?:\r\n|[\s\S]))*'/uy;
const TS_REGEX =
  /\/(?:[^/\\[\n\r\u2028\u2029]|\\.|\[(?:[^\]\\\n\r\u2028\u2029]|\\.)*\])+\/[a-z]*/uy;
const TS_TEMPLATE_TEXT = /(?:[^`\\$]|\\[\s\S]|\$(?!\{))*/uy;
const TS_SIGN = /\.\.\.|=>|<<|!==?|\+\+|--|[=,;:?&|^~%*+<>!.#@-]/uy;
const HTML_COMMENT = /<!--|-->/uy;
const REGEX_WORDS: ReadonlySet<string> = new Set(
  Str.split(" ")(
    "return typeof case in instanceof do else throw delete new default"
  )
);
const UNCLEAR_WORDS: ReadonlySet<string> = new Set([
  "of",
  "await",
  "yield",
  "void",
  "extends",
]);
const CONDITION_WORDS: ReadonlySet<string> = new Set([
  "if",
  "while",
  "for",
  "with",
]);

type Before = "operator" | "value" | "member" | "unclear";

const afterSign = (sign: string, before: Before, broken: boolean): Before => {
  if (sign === "." || sign === "#") return "member";
  if (sign === ">" || sign === "@") return "unclear";
  if (sign === "++" || sign === "--")
    return before === "value" && !broken ? "value" : "unclear";
  if (sign !== "!" || broken) return "operator";
  return before === "member" ? "unclear" : before;
};

interface LastToken {
  before: Before;
  broken: boolean;
  word: string | undefined;
}

const scanTypeScript = (
  raw: string,
  mayHoldJsx: boolean
): ScannedSource | undefined => {
  let text = "";
  let code = "";
  let at = 0;
  const last: LastToken = {
    before: "operator",
    broken: true,
    word: undefined,
  };
  const open: Array<"(" | "condition" | "[" | "{" | "${"> = [];
  const emit = (shown: string, executable: string) => {
    text += shown;
    code += executable;
    at += shown.length;
  };
  const token = (shown: string, executable: string, next: Before) => {
    emit(shown, executable);
    last.before = next;
    last.broken = false;
    last.word = undefined;
  };
  const literal = (shown: string) =>
    token(shown, `"${blank(Str.slice(1, -1)(shown))}"`, "value");
  const template = (): boolean => {
    const chunk = matchAt(TS_TEMPLATE_TEXT, raw, at) ?? "";
    emit(chunk, blank(chunk));
    if (raw[at] === "`") {
      token("`", "`", "value");
      return true;
    }
    if (raw[at] !== "$") return false;
    token("${", "  ", "operator");
    open.push("${");
    return true;
  };
  const isOperand = () =>
    last.before === "value" &&
    !(last.broken && (open.length === 0 || open.at(-1) === "{"));
  while (at < raw.length) {
    const gap = matchAt(TS_GAP, raw, at) ?? matchAt(TS_HASHBANG, raw, at);
    if (gap !== undefined) {
      const shown = /\S/u.test(gap) ? blank(gap) : gap;
      emit(shown, shown);
      last.broken ||= /[\n\r\u2028\u2029]/u.test(gap);
      continue;
    }
    const number = matchAt(TS_NUMBER, raw, at);
    if (number !== undefined) {
      token(number, number, "value");
      continue;
    }
    const name = matchAt(TS_WORD, raw, at);
    if (name !== undefined) {
      const { before, word } = last;
      const awaits = word === "for" && name === "await";
      let next: Before = "value";
      if (before !== "member" && UNCLEAR_WORDS.has(name)) next = "unclear";
      else if (before !== "member" && REGEX_WORDS.has(name))
        next = word === "as" || word === "satisfies" ? "unclear" : "operator";
      token(name, name, next);
      if (before !== "member") last.word = awaits ? word : name;
      continue;
    }
    const string = matchAt(TS_STRING, raw, at);
    if (string !== undefined) {
      literal(string);
      continue;
    }
    const ch = raw[at] ?? "";
    if (ch === "`") {
      emit("`", "`");
      if (!template()) return undefined;
    } else if (ch === "/") {
      const regex = matchAt(TS_REGEX, raw, at);
      if (raw[at + 1] === "*") return undefined;
      if (last.before === "operator") {
        if (regex === undefined) return undefined;
        literal(regex);
      } else if (regex !== undefined && !isOperand()) return undefined;
      else token("/", "/", "operator");
    } else if (ch === "(") {
      open.push(CONDITION_WORDS.has(last.word ?? "") ? "condition" : "(");
      token(ch, ch, "operator");
    } else if (ch === "[" || ch === "{") {
      open.push(ch);
      token(ch, ch, "operator");
    } else if (ch === ")") {
      const opened = open.pop();
      if (opened !== "(" && opened !== "condition") return undefined;
      token(ch, ch, opened === "(" ? "value" : "operator");
    } else if (ch === "]") {
      if (open.pop() !== "[") return undefined;
      token(ch, ch, "value");
    } else if (ch === "}") {
      const opened = open.pop();
      if (opened === "{") token(ch, ch, "unclear");
      else if (opened !== "${") return undefined;
      else {
        emit(ch, " ");
        if (!template()) return undefined;
      }
    } else {
      const sign = matchAt(TS_SIGN, raw, at);
      if (
        sign === undefined ||
        matchAt(HTML_COMMENT, raw, at) !== undefined ||
        (sign === "<" && mayHoldJsx && !isOperand())
      )
        return undefined;
      token(sign, sign, afterSign(sign, last.before, last.broken));
    }
  }
  return open.length === 0 ? { raw, text, code } : undefined;
};

const scanSource = (path: string, raw: string): ScannedSource | undefined =>
  Str.endsWith(".rs")(path)
    ? scanRust(raw)
    : scanTypeScript(raw, !/\.[cm]?ts$/u.test(path));

const TEST_PATH =
  /(?:^|\/)(?:tests?|__tests__)\/|[._](?:test|spec)\.[a-z]+$|(?:^|\/)tests?\.rs$/u;
const word = (symbol: string) => `${STARTS}${symbol}${ENDS}`;

const declaresSymbol = (
  path: string,
  source: ScannedSource,
  symbol: string
): boolean => {
  const name = word(symbol);
  const patterns = Str.endsWith(".rs")(path)
    ? [
        `\\bpub(?:\\s*\\([^)]*\\))?\\s+(?:(?:const|async|unsafe|extern)\\s+)*(?:fn|struct|enum|const|static|trait|type)\\s+${name}`,
      ]
    : [
        `\\bexport\\s+(?:default\\s+)?(?:async\\s+)?(?:const|let|function\\s*\\*?|class|enum)\\s+${name}`,
        `\\bexport\\s*\\{(?:[^}]*,)?\\s*(?:${NAME}\\s+as\\s+)?${name}\\s*[,}]`,
      ];
  return Arr.some(patterns, (p) => new RegExp(p, "u").test(source.code));
};

const BRACES = String.raw`\{(?:${ESCAPE}|[^}])*\}`;
const ATTRIBUTES = String.raw`(?:\s*(?:with|assert)\s*${BRACES})?`;
const FROM = String.raw`\s*from\s*"\s*"${ATTRIBUTES}`;
const CONTINUES = String.raw`[(\[.\x60*/%<>=&|^?,]|\+(?!\+)|-(?!-)|!=|(?:in|instanceof)${ENDS}`;
const TS_LINKS = new RegExp(
  `${STARTS}(?:${Arr.join(
    [
      String.raw`import\s*(?:(?:type|defer|source)${ENDS}\s*)?(?:${NAME}\s*,?\s*)?(?:${BRACES}|\*\s*as\s+${NAME})?${FROM}`,
      String.raw`import\s+(?:type\s+)?${NAME}\s*=\s*(?:require\s*\([^)]*\)|${NAME}(?:\s*\.\s*${NAME})*)`,
      String.raw`import\s*"\s*"\s*(?:with|assert)\s*${BRACES}`,
      String.raw`export\s*(?:type\s*)?(?:${BRACES}|\*(?:\s*as${ENDS}\s*(?:"\s*"|${NAME}))?)(?:${FROM})?`,
      String.raw`export\s*(?:default\s+|=\s*)${NAME}(?=\s*(?:[;}]|$)|[^\S\n]*\n\s*(?!\s|${CONTINUES}))`,
      String.raw`export\s+as\s+namespace\s+${NAME}`,
    ],
    "|"
  )})`,
  "gu"
);
const RUST_LINKS = /\b(?:pub(?:\s*\([^)]*\))?\s+)?use\s[^;]*;/gu;

const squeezed = (code: string) =>
  Str.replace(
    / ?\n[ \n]*/gu,
    "\n"
  )(
    Str.replace(
      /[^\S\n]+/gu,
      " "
    )(Str.replace(/[\r\u2028\u2029]/gu, "\n")(code))
  );

const usesSymbol = (
  path: string,
  source: ScannedSource,
  symbol: string
): boolean =>
  new RegExp(word(symbol), "u").test(
    Str.replace(
      Str.endsWith(".rs")(path) ? RUST_LINKS : TS_LINKS,
      " "
    )(squeezed(source.code))
  );

const CONTROL_MARKER = /proofseam-control ([^\s"'`{}]+) killed/gu;

const OUTPUT_CALL = new RegExp(
  String.raw`${STARTS}(?:(?:e?println|e?print)!|(?:console|Console)\.(?:log|info|warn|error)|process\.std(?:out|err)\.write)\s*$`,
  "u"
);
const TYPE_ARGUMENTS =
  /(?:::)?<(?:[\p{ID_Continue}$\s.,:"[\]]|<[\p{ID_Continue}$\s.,:"[\]]*>)*>$/u;
const CALL_NAME = new RegExp(
  String.raw`${STARTS}([\p{ID_Start}_$]${PART}*)!?$`,
  "u"
);
const MEMBER = /(?<!\.)\.\s*$/u;
const DECLARES = /\b(?:function\s*\*?|fn)\s*$/u;
const KEYWORDS: ReadonlySet<string> = new Set(
  Str.split(" ")(
    "as assert asserts async await break case catch const continue debugger default delete do else export extends finally for function fn if implements import in infer instanceof is keyof let loop match move mut new of readonly ref return satisfies static switch throw typeof unique unsafe var void where while with yield"
  )
);

const BUILT_IN_TYPES: ReadonlySet<string> = new Set(
  Str.split(" ")(
    "any bigint boolean false intrinsic never null number object string symbol this true undefined unknown"
  )
);
const STARTS_EXPRESSION = new RegExp(
  String.raw`(?:^|[;{}(]|${STARTS}(?<!(?<!\.)\.\s*)(?:return|await|new))\s*$`,
  "u"
);
const ENDS_VALUE = new RegExp(
  String.raw`(?:[)\]"\x60]|${STARTS}(${PART}+))$`,
  "u"
);
const LINE_BREAK = /[\n\r\u2028\u2029]/u;

const openerBefore = (code: string, end: number): number => {
  let depth = 0;
  let open = end - 1;
  for (; open >= 0; open -= 1) {
    const ch = code[open] ?? "";
    if (/[)\]}]/u.test(ch)) depth += 1;
    else if (/[([{]/u.test(ch)) {
      if (depth === 0) break;
      depth -= 1;
    }
  }
  return open;
};

interface Callee {
  readonly name: string;
  readonly lead: string;
  readonly broken: boolean;
  readonly generic: boolean;
}

const calleeBefore = (before: string): Callee | undefined => {
  let code = Str.trimEnd(before);
  let broken = LINE_BREAK.test(Str.slice(code.length)(before));
  const cut = (end: number) => {
    const left = Str.slice(0, Math.max(0, end))(code);
    code = Str.trimEnd(left);
    broken ||= LINE_BREAK.test(Str.slice(code.length)(left));
  };
  while (/[)\]]$/u.test(code)) cut(openerBefore(code, code.length - 1));
  const types = TYPE_ARGUMENTS.exec(code);
  if (types !== null) cut(types.index);
  const name = CALL_NAME.exec(code);
  return name?.[1] === undefined
    ? undefined
    : {
        name: name[1],
        lead: Str.slice(0, name.index)(code),
        broken,
        generic: types !== null,
      };
};

const startsExpression = (lead: string): boolean => {
  if (STARTS_EXPRESSION.test(lead)) return true;
  const code = Str.trimEnd(lead);
  const value = ENDS_VALUE.exec(code);
  return (
    LINE_BREAK.test(Str.slice(code.length)(lead)) &&
    value !== null &&
    !KEYWORDS.has(value[1] ?? "")
  );
};

const isCallTarget = (before: string): boolean => {
  let callee = calleeBefore(before);
  if (callee === undefined) return false;
  const { name, lead, broken, generic } = callee;
  if (
    !MEMBER.test(lead) &&
    (KEYWORDS.has(name) ||
      DECLARES.test(lead) ||
      (generic && BUILT_IN_TYPES.has(name)))
  )
    return false;
  if (!broken) return true;
  while (callee !== undefined && MEMBER.test(callee.lead))
    callee = calleeBefore(Str.replace(/\??\.\s*$/u, "")(callee.lead));
  return callee !== undefined && startsExpression(callee.lead);
};

const calleesOf = (
  { text, code }: ScannedSource,
  wanted: string
): ReadonlyArray<string> => {
  const callees: Array<string> = [];
  const spots = Str.split(wanted)(text);
  let at = 0;
  for (const spot of spots.slice(0, -1)) {
    at += spot.length;
    const open = openerBefore(code, at);
    const before = Str.slice(0, open)(code);
    if (code[open] === "(" && isCallTarget(before)) callees.push(before);
    at += wanted.length;
  }
  return callees;
};

const isLiveText = (source: ScannedSource, wanted: string): boolean =>
  Str.includes(wanted)(source.code) || calleesOf(source, wanted).length > 0;

const mutationProblem = (
  control: Extract<SeamControl, { readonly _tag: "mutation" }>,
  target: ScannedSource,
  test: ScannedSource
): string | undefined => {
  if (TEST_PATH.test(control.targetFile))
    return `mutates ${control.targetFile}, which is not production code`;
  const found = Str.indexOf(control.find)(target.raw);
  if (found._tag === "None")
    return `find text does not occur in ${control.targetFile}`;
  const first = found.value;
  if (Str.includes(control.find, first + 1)(target.raw))
    return `find text is not unique in ${control.targetFile}`;
  const mutated = scanSource(
    control.targetFile,
    Str.slice(0, first)(target.raw) +
      control.replace +
      Str.slice(first + control.find.length)(target.raw)
  );
  const visible = (s: string) => Str.replace(/\s+/gu, " ")(s);
  if (mutated === undefined) return `leaves ${control.targetFile} unreadable`;
  if (visible(mutated.text) === visible(target.text))
    return `changes no code in ${control.targetFile}`;
  if (!TEST_PATH.test(control.testFile))
    return `test ${control.testFile} is not a test file`;
  return isLiveText(test, control.expectedFailure)
    ? undefined
    : `${control.testFile} does not use the expected failure`;
};

type Push = (
  code: SeamRatchetViolationCode,
  seam: string,
  target: string,
  message: string
) => void;

const checkWiring = (
  manifest: SeamManifest,
  sources: ReadonlyMap<string, ScannedSource>,
  push: Push
): void => {
  const registered = new Set<string>();
  const edits = new Map<string, string>();
  for (const seam of manifest.seams) {
    for (const entry of seam.entrypoints) {
      const key = entrypointKey(entry);
      const unwired = (message: string) =>
        push("unwired-entrypoint", seam.id, key, message);
      const source = sources.get(entry.file);
      if (TEST_PATH.test(entry.file))
        unwired(`${entry.file} is not production code`);
      else if (
        source !== undefined &&
        !declaresSymbol(entry.file, source, entry.symbol)
      )
        unwired(`${entry.file} does not export ${entry.symbol}`);
      if (Arr.every(entry.exercisedBy, (path) => TEST_PATH.test(path)))
        unwired("No production file exercises this entrypoint");
      for (const path of entry.exercisedBy) {
        const user = sources.get(path);
        if (user !== undefined && !usesSymbol(path, user, entry.symbol))
          unwired(`${path} does not use ${entry.symbol}`);
      }
    }
    for (const control of seam.controls) {
      const test = sources.get(control.testFile);
      if (control._tag === "reported") {
        registered.add(control.id);
        if (
          test !== undefined &&
          !Arr.some(
            calleesOf(test, `proofseam-control ${control.id} killed`),
            (callee) => OUTPUT_CALL.test(callee)
          )
        )
          push(
            "unwired-control",
            seam.id,
            control.id,
            `${control.testFile} never reports this control`
          );
        continue;
      }
      const target = sources.get(control.targetFile);
      if (test !== undefined && target !== undefined) {
        const problem = mutationProblem(control, target, test);
        if (problem !== undefined)
          push("unwired-control", seam.id, control.id, problem);
      }
      const edit = canonicalJson([
        control.targetFile,
        control.find,
        control.replace,
      ]);
      const twin = edits.get(edit);
      if (twin === undefined) edits.set(edit, control.id);
      else
        push(
          "duplicate-control",
          seam.id,
          control.id,
          `Control repeats the mutation of ${twin}`
        );
    }
    for (const p of seam.parity)
      for (const path of [p.rustFile, p.tsFile]) {
        const source = sources.get(path);
        if (
          source !== undefined &&
          !new RegExp(
            `(?<![\\p{ID_Continue}:./-])${Str.replaceAll(".", "\\.")(p.stream)}(?![\\p{ID_Continue}:./-])`,
            "u"
          ).test(source.text)
        )
          push(
            "unwired-parity",
            seam.id,
            p.stream,
            `${path} never names this stream`
          );
      }
    const languages = new Set(
      Arr.map(seam.entrypoints, (e) => Str.endsWith(".rs")(e.file))
    );
    if (
      languages.size === 2 &&
      seam.parity.length === 0 &&
      seam.openObligations.length === 0
    )
      push(
        "missing-parity",
        seam.id,
        seam.id,
        "Seam has Rust and TypeScript entrypoints but no parity stream or open obligation"
      );
  }
  for (const [path, source] of sources)
    for (const [, id = ""] of Str.matchAll(CONTROL_MARKER)(source.text))
      if (!registered.has(id))
        push(
          "unregistered-control",
          path,
          id,
          "Source reports a control that the manifest does not register"
        );
};

const itemsOf = (
  seam: SeamManifestEntry
): Readonly<
  Record<SeamRatchetItem, ReadonlyArray<readonly [string, ...Array<string>]>>
> => ({
  guarantee: Arr.map(seam.guarantees, (g) => {
    const [first = "", second = ""] = pinsOf(g);
    const name = guaranteeKey(g);
    return [pinnedKey(g), name, `${name}${first}`, `${name}${second}`] as const;
  }),
  entrypoint: Arr.map(seam.entrypoints, (e) => [entrypointKey(e)] as const),
  exerciser: Arr.flatMap(seam.entrypoints, (e) =>
    Arr.map(e.exercisedBy, (path) => [`${entrypointKey(e)}<-${path}`] as const)
  ),
  control: Arr.map(seam.controls, (c) => [seamControlKey(c)] as const),
});

const checkRatchet = (
  base: SeamManifest,
  head: SeamManifest,
  replacements: ReadonlyArray<SeamReplacement>,
  push: Push
): ReadonlyArray<SeamReplacement> => {
  const heads = new Map(Arr.map(head.seams, (s) => [s.id, s] as const));
  const streams = new Map(
    Arr.flatMap(head.seams, (s) =>
      Arr.map(s.parity, (p) => [`${s.id} ${p.stream}`, p] as const)
    )
  );
  const used = new Set<SeamReplacement>();
  const spent = new Set<string>();
  for (const was of base.seams) {
    const now = heads.get(was.id);
    if (now === undefined) {
      push(
        "seam-dropped",
        was.id,
        was.id,
        "Seam of the base manifest is missing"
      );
      continue;
    }
    const [before, after] = [itemsOf(was), itemsOf(now)];
    for (const item of SeamRatchetItem.literals) {
      const had = new Set(Arr.map(before[item], ([key]) => key));
      const has = new Set(after[item].flat());
      const fresh = new Set(
        Arr.flatMap(after[item], ([key, ...weaker]) =>
          Arr.some([key, ...weaker], (k) => had.has(k)) ? [] : [key]
        )
      );
      for (const key of had) {
        if (has.has(key)) continue;
        const swap = Arr.findFirst(
          replacements,
          (r) =>
            r.seam === was.id &&
            r.item === item &&
            r.from === key &&
            fresh.has(r.to) &&
            (item !== "guarantee" || keepsPins(key, r.to)) &&
            !spent.has(canonicalJson([was.id, item, r.to]))
        );
        if (swap._tag === "Some") {
          used.add(swap.value);
          spent.add(canonicalJson([was.id, item, swap.value.to]));
        } else
          push(
            "item-dropped",
            was.id,
            key,
            `Base ${item} was removed or changed without a one-to-one replacement`
          );
      }
    }
    for (const p of was.parity) {
      const kept = streams.get(`${was.id} ${p.stream}`);
      if (kept === undefined || kept.minVectors < p.minVectors)
        push(
          "parity-floor-weakened",
          was.id,
          p.stream,
          kept === undefined
            ? "Parity stream of the base manifest is missing"
            : `Vector floor fell from ${String(p.minVectors)} to ${String(kept.minVectors)}`
        );
    }
  }
  return Arr.filter(replacements, (r) => used.has(r));
};

const checkGuarantees = (
  { manifest, evidence }: SeamRatchetRequest,
  push: Push
): void => {
  const declared = new Set(
    Arr.flatMap(manifest.seams, (s) =>
      Arr.map(s.guarantees, (g) => canonicalJson([s.id, guaranteeKey(g)]))
    )
  );
  const seen = new Map<string, SeamEvidence["guarantees"][number]>();
  for (const g of evidence.guarantees) {
    const key = canonicalJson([g.seam, guaranteeKey(g)]);
    if (!declared.has(key))
      push(
        "undeclared-evidence",
        g.seam,
        guaranteeKey(g),
        "Evidence names a guarantee that the manifest does not declare"
      );
    else if (seen.has(key))
      push(
        "duplicate-evidence",
        g.seam,
        guaranteeKey(g),
        "Guarantee has more than one outcome"
      );
    seen.set(key, g);
  }
  for (const seam of manifest.seams)
    for (const g of seam.guarantees) {
      const got = seen.get(canonicalJson([seam.id, guaranteeKey(g)]));
      if (
        got !== undefined &&
        Arr.some(pinsOf(g), (pin) => !pinsOf(got).includes(pin))
      )
        push(
          "guarantee-unproved",
          seam.id,
          guaranteeKey(g),
          "Evidence proves a statement other than the pinned one"
        );
      const outcome = got?.outcome;
      if (outcome !== "proved")
        push(
          "guarantee-unproved",
          seam.id,
          guaranteeKey(g),
          `Guarantee outcome is ${outcome ?? "missing"}`
        );
    }
};

const REPORT = /proofseam-(?:control|parity)/gu;
const LINE_CONTROL = /(?:^|\s)proofseam-control (\S+) killed\s*$/u;
const LINE_PARITY =
  /(?:^|\s)proofseam-parity (\S+) (\d{1,15}) vectors (\d{1,15}) mismatches\s*$/u;

const checkExecution = (
  { manifest, evidence }: SeamRatchetRequest,
  push: Push
): {
  readonly killed: number;
  readonly parity: ReadonlyArray<SeamParityReport>;
} => {
  const controls = new Map<string, SeamControl["_tag"]>();
  const streams = new Map<string, SeamParityStream>();
  for (const s of manifest.seams) {
    for (const c of s.controls) controls.set(`${s.id} ${c.id}`, c._tag);
    for (const p of s.parity) streams.set(`${s.id} ${p.stream}`, p);
  }
  const outcomes = new Map<string, string>();
  const record = (
    seam: string,
    id: string,
    kind: SeamControl["_tag"],
    outcome: string
  ) => {
    const key = `${seam} ${id}`;
    if (controls.get(key) !== kind)
      push(
        "undeclared-evidence",
        seam,
        id,
        `Seam declares no ${kind} control with this id`
      );
    else if (outcomes.has(key))
      push("duplicate-evidence", seam, id, "Control has more than one outcome");
    else outcomes.set(key, outcome);
  };
  const reports = new Map<string, SeamParityReport>();
  const report = (
    seam: string,
    stream: string,
    body: Pick<
      SeamParityReport,
      "basis" | "vectors" | "mismatches" | "firstMismatch"
    >
  ) => {
    const key = `${seam} ${stream}`;
    const declared = streams.get(key);
    if (declared === undefined)
      push(
        "undeclared-evidence",
        seam,
        stream,
        "Seam declares no parity stream with this name"
      );
    else if (reports.has(key))
      push(
        "duplicate-evidence",
        seam,
        stream,
        "Parity stream was reported more than once"
      );
    else
      reports.set(key, {
        seam,
        stream,
        minVectors: declared.minVectors,
        ...body,
      });
  };

  for (const m of evidence.mutations)
    record(m.seam, m.id, "mutation", m.outcome);
  const seams = new Set(Arr.map(manifest.seams, (s) => s.id));
  for (const [index, run] of evidence.runs.entries()) {
    if (!seams.has(run.seam)) {
      push(
        "undeclared-evidence",
        run.seam,
        `runs[${String(index)}]`,
        "Manifest declares no seam with this id"
      );
      continue;
    }
    if (run.exitCode !== 0) {
      push(
        "failed-run",
        run.seam,
        `runs[${String(index)}]`,
        `Test run exited ${String(run.exitCode)}, so its reports do not count`
      );
      continue;
    }
    for (const line of Str.split(/\r?\n/u)(run.output)) {
      const reported = Arr.fromIterable(Str.matchAll(REPORT)(line)).length;
      if (reported === 0) continue;
      const control = reported === 1 ? LINE_CONTROL.exec(line) : null;
      const parity = reported === 1 ? LINE_PARITY.exec(line) : null;
      if (control?.[1] !== undefined)
        record(run.seam, control[1], "reported", "killed");
      else if (parity?.[1] !== undefined)
        report(run.seam, parity[1], {
          basis: "reported",
          vectors: Number(parity[2]),
          mismatches: Number(parity[3]),
        });
      else
        push(
          "malformed-report",
          run.seam,
          `runs[${String(index)}]`,
          `Unreadable report line: ${canonicalJson(line)}`
        );
    }
  }
  for (const { seam, stream, cases } of evidence.paired) {
    if (!kit.uniqueBy(cases, (c) => c.caseId))
      push(
        "duplicate-evidence",
        seam,
        stream,
        "Parity case ids must be unique in a stream"
      );
    const wrong = Arr.filter(
      cases,
      (c) =>
        c.rust === undefined ||
        c.ts === undefined ||
        encodeSeamValue(c.rust) !== encodeSeamValue(c.ts)
    );
    report(seam, stream, {
      basis: "paired",
      vectors: cases.length,
      mismatches: wrong.length,
      ...(wrong[0] === undefined ? {} : { firstMismatch: wrong[0].caseId }),
    });
  }

  let killed = 0;
  for (const seam of manifest.seams) {
    for (const { id } of seam.controls) {
      const outcome = outcomes.get(`${seam.id} ${id}`);
      if (outcome === "killed") killed += 1;
      else
        push(
          "control-not-killed",
          seam.id,
          id,
          `Control outcome is ${outcome ?? "missing"}`
        );
    }
    for (const { stream, minVectors } of seam.parity) {
      const got = reports.get(`${seam.id} ${stream}`);
      if (got === undefined) {
        push(
          "parity-not-reported",
          seam.id,
          stream,
          "No run or paired vectors cover this stream"
        );
        continue;
      }
      if (got.mismatches > 0)
        push(
          "parity-mismatch",
          seam.id,
          stream,
          `${String(got.mismatches)} of ${String(got.vectors)} vectors differ${got.firstMismatch === undefined ? "" : `, first ${got.firstMismatch}`}`
        );
      if (got.vectors < minVectors)
        push(
          "parity-below-floor",
          seam.id,
          stream,
          `${String(got.vectors)} vectors are below the floor of ${String(minVectors)}`
        );
    }
  }
  return {
    killed,
    parity: kit.sortBy([...reports.values()], (r) => `${r.seam} ${r.stream}`),
  };
};

export const evaluateSeamRatchet = (input: {
  readonly request: SeamRatchetRequest;
  readonly sources: ReadonlyArray<SeamSource>;
}): SeamRatchetVerdict => {
  const decoded = S.decodeResult(SeamRatchetRequest)(input.request, strict);
  if (Result.isFailure(decoded))
    return refuseSeamRatchet(decoded.failure.message);
  const request = decoded.success;
  const { manifest, anchor, evidence } = request;
  if (!kit.uniqueBy(input.sources, (s) => s.path))
    return refuseSeamRatchet("Source paths must be unique");

  const violations: Array<SeamRatchetFinding> = [];
  const push: Push = (code, seam, target, message) => {
    violations.push({ code, seam, target, message });
  };
  const contents = new Map(Arr.map(input.sources, (s) => [s.path, s.content]));
  const paths = seamSourcePaths(manifest);
  const sources = new Map<string, ScannedSource>();
  for (const path of paths) {
    const content = contents.get(path) ?? null;
    const scanned = content === null ? undefined : scanSource(path, content);
    if (scanned === undefined)
      push(
        "unresolved-source",
        path,
        path,
        content === null ? "Source is missing" : "Source could not be read"
      );
    else sources.set(path, scanned);
  }
  checkWiring(manifest, sources, push);

  const manifestDigest = computeSeamManifestDigest(manifest);
  const sourcesDigest = computeSeamSourcesDigest(
    Arr.map(paths, (path) => ({ path, content: contents.get(path) ?? null }))
  );
  for (const [target, was, now] of [
    ["manifest", evidence.manifestDigest, manifestDigest],
    ["sources", evidence.sourcesDigest, sourcesDigest],
  ] as const)
    if (was !== now)
      push(
        "stale-evidence",
        "<evidence>",
        target,
        `Evidence was recorded for ${target} ${was}, not ${now}`
      );

  const replacements = request.replacements ?? [];
  const replaced =
    anchor._tag === "baseManifest"
      ? checkRatchet(anchor.manifest, manifest, replacements, push)
      : [];
  for (const r of replacements)
    if (!replaced.includes(r))
      push(
        "stale-replacement",
        r.seam,
        r.from,
        "Replacement matches no dropped base item with an unused new counterpart"
      );
  checkGuarantees(request, push);
  const { killed, parity } = checkExecution(request, push);
  const sum = (count: (s: SeamManifestEntry) => number) =>
    Arr.reduce(manifest.seams, 0, (n, s) => n + count(s));
  return buildVerdict({
    anchor: anchor._tag === "baseManifest" ? "base-manifest" : "bootstrap",
    manifestDigest,
    sourcesDigest,
    totals: {
      seams: manifest.seams.length,
      guarantees: sum((s) => s.guarantees.length),
      entrypoints: sum((s) => s.entrypoints.length),
      controlsKilled: killed,
      parityVectors: Arr.reduce(parity, 0, (n, p) => n + p.vectors),
    },
    parity,
    replaced,
    violations,
  });
};
