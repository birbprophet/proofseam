import type { SpawnSyncReturns } from "node:child_process";
import { createHash } from "node:crypto";
import {
  closeSync,
  lstatSync,
  openSync,
  readSync,
  realpathSync,
} from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { isDeepStrictEqual } from "node:util";

import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

export const SIDES = { soundness: "reject", completeness: "accept" } as const;
type Side = keyof typeof SIDES;
const GroupCounts = Schema.Record(Schema.String, Schema.Finite);
export const ArenaPin = Schema.Struct({
  revision: Schema.String,
  corpusSha256: Schema.String,
  groups: Schema.Struct({ soundness: GroupCounts, completeness: GroupCounts }),
  axioms: Schema.Array(Schema.String),
  axiomExceptions: Schema.Record(Schema.String, Schema.Array(Schema.String)),
});
export type ArenaPin = typeof ArenaPin.Type;
const Index = Schema.Struct({
  meta: Schema.Struct({ git_revision: Schema.String }),
  tests: Schema.Array(
    Schema.Struct({
      name: Schema.String,
      outcome: Schema.String,
      sha256: Schema.String,
    })
  ),
});
const Samples = Schema.Struct({ samples: Schema.Array(Schema.Finite) });
const decodeIndex = Schema.decodeUnknownResult(Schema.fromJsonString(Index));

export interface ArenaCase {
  readonly name: string;
  readonly side: Side;
  readonly sha256: string;
}
export type Run = Pick<
  SpawnSyncReturns<string>,
  "status" | "signal" | "stdout" | "stderr" | "error"
>;

const REJECTION =
  /^error: line \d+: (?:type mismatch: expected expr #\d+, got expr #\d+|loose bound variable #\d+|unknown constant: \S+|expected (?:Sort|function type) for expression #\d+|universe level argument count mismatch for \S+: expected \d+, got \d+|universe level parameter count mismatch|undeclared universe parameter in declaration \S+|duplicate declaration: \S+|duplicate universe parameter \S+ in declaration \S+|open expression with loose bound variables in \S+|expression '\w+' contains loose bound variables|theorem \S+ must have type in Prop \(Sort 0\)|unsafe or non-safe declaration rejected: \S+|non-safe definition rejected|unsafe (?:axiom|opaque|inductive|constructor|recursor) rejected|invalid projection \S+\.\d+|invalid quotient declaration: \S+|standard axiom does not have its canonical type: \S+|invalid inductive block: (?:constructor metadata mismatch|constructor missing parameter|constructor parameter type mismatch|duplicate declaration|empty family|expected inductive application|extra constructor|field universe exceeds inductive universe|forbidden large elimination or wrong elimination level|inconsistent mutual family|inconsistent result universes|incorrect K-like flag|incorrect eta flag|incorrect impredicativity flag|incorrect large-elimination flag|incorrect nested impredicativity flag|incorrect nested large-elimination flag|incorrect nested K-like flag|incorrect nested projections flag|incorrect projections flag|incorrect recursion flags|incorrect recursive flag|incorrect recursor name|invalid index telescope|invalid primitive constructors|invalid primitive family|missing constructor|missing or extra recursor|missing parameters|missing recursors|nested family count mismatch|nested family parameter mismatch|nested member missing|nested member not inductive|nested parameter captures a local field|nested universe mismatch|non-positive occurrence in domain or index|non-positive occurrence under unknown type former|nonuniform recursive application|recursive index count mismatch|recursor metadata mismatch|recursor rule mismatch|recursor signature mismatch|rule constructor or arity mismatch|truncated telescope|unexpected nested inductive|universe may specialize to Prop|unsafe or unrelated declaration|wrong constructor result or nonuniform parameters))\n$/u;
const MALFORMED = [
  {
    message: "(?:missing|invalid|unpaired) low surrogate in JSON string",
    reason: "the case itself is a lone or misordered surrogate escape",
    cases: [
      "other/name-lone-surrogate",
      "other/str-lone-low-surrogates",
      "other/str-lone-surrogate",
      "other/str-lone-surrogates",
      "other/str-reversed-surrogate-pair",
    ],
  },
  {
    message: "expected lowercase hex bytes for 'byteArrayVal'",
    reason: "the case itself is a byte array literal the format forbids",
    cases: [
      "renovation/165_byteArrayHexUpper",
      "renovation/166_byteArrayHexOdd",
      "renovation/167_byteArrayHexNonHex",
      "renovation/168_byteArrayHexPrefix",
      "renovation/169_byteArrayNotString",
    ],
  },
  {
    message: "stream did not contain valid UTF-8",
    reason: "the case itself is a byte sequence that is not valid UTF-8",
    cases: [
      "other/name-invalid-byte",
      "other/name-utf8-surrogate",
      "other/str-cesu8-surrogate-pair",
      "other/str-invalid-bytes",
      "other/str-overlong",
      "other/str-utf8-surrogates",
    ],
  },
];
const REVIEWED = {
  revision: "e1b0de229177a1bc8dedca2280c250e3c287d2e8",
  corpusSha256:
    "5eca6b4e7719738fede9e3eda9c0479590155eb3e459a4de7ecf0a3856799fc0",
  totals: { soundness: 226, completeness: 264 },
  axioms: ["propext", "Classical.choice", "Quot.sound"],
  axiomExceptions: { sorryAx: ["init", "init-prelude", "std", "mathlib"] },
};
const PINNED = fileURLToPath(new URL("manifest.json", import.meta.url));

export const classify = (r: Run & { readonly name?: string }) => {
  if (r.error !== undefined || r.signal !== null) return "decline";
  if (r.status === 0) return "accept";
  const judged =
    REJECTION.test(r.stderr) ||
    MALFORMED.some(
      ({ message, cases }) =>
        cases.includes(r.name ?? "") &&
        new RegExp(`^error: line \\d+: ${message}\\n$`, "u").test(r.stderr)
    );
  return r.status === 1 && r.stdout === "" && judged ? "reject" : "decline";
};

const groupOf = ({ name }: { readonly name: string }) =>
  name.includes("/") ? name.slice(0, name.indexOf("/")) : "top";
const pathOf = (c: ArenaCase) => join(c.side, `${c.name}.ndjson`);

export const corpusDigest = (cases: ReadonlyArray<ArenaCase>) => {
  const lines = cases.map((c) => `${SIDES[c.side]} ${c.sha256} ${c.name}\n`);
  return createHash("sha256").update(lines.sort().join("")).digest("hex");
};

export const loadCorpus = (input: {
  readonly index: string;
  readonly manifest: string;
  readonly pin: ArenaPin;
}) => {
  const { groups, ...rest } = input.pin;
  const total = (side: Side) => Num.sumAll(Object.values(groups[side]));
  const totals = {
    soundness: total("soundness"),
    completeness: total("completeness"),
  };
  if (
    lstatSync(input.manifest).isSymbolicLink() ||
    realpathSync(input.manifest) !== realpathSync(PINNED) ||
    !isDeepStrictEqual({ ...rest, totals }, REVIEWED)
  )
    return Result.fail(`${input.manifest} is not the reviewed arena pin`);
  return loadIndex(input);
};

export const loadIndex = (input: {
  readonly index: string;
  readonly pin: ArenaPin;
}): Result.Result<ReadonlyArray<ArenaCase>, string> => {
  const { index, pin } = input;
  const decoded = decodeIndex(index);
  if (Result.isFailure(decoded)) return Result.fail(String(decoded.failure));
  const { meta, tests } = decoded.success;
  if (meta.git_revision !== pin.revision)
    return Result.fail(`arena revision ${meta.git_revision} is not pinned`);
  const cases = tests.flatMap((t): Array<ArenaCase> => {
    const base = { name: t.name, sha256: t.sha256 };
    if (t.outcome === "reject") return [{ ...base, side: "soundness" }];
    return t.outcome === "accept" ? [{ ...base, side: "completeness" }] : [];
  });
  if (corpusDigest(cases) !== pin.corpusSha256)
    return Result.fail("arena corpus sha256 mismatch");
  for (const side of ["soundness", "completeness"] as const) {
    const mine = cases.filter((c) => c.side === side);
    const got = Rec.map(Arr.groupBy(mine, groupOf), (cs) => cs.length);
    const want = pin.groups[side];
    for (const g of Object.keys({ ...got, ...want }))
      if (got[g] !== want[g])
        return Result.fail(`arena group count mismatch: ${side}/${g}`);
  }
  return Result.succeed(cases);
};

const hashFile = (path: string) => {
  const hash = createHash("sha256");
  const buf = Buffer.alloc(1 << 22);
  const fd = openSync(path, "r");
  for (let n = readSync(fd, buf); n > 0; n = readSync(fd, buf))
    hash.update(buf.subarray(0, n));
  closeSync(fd);
  return hash.digest("hex");
};

const unusable = (dir: string, c: ArenaCase): string | undefined => {
  const path = join(dir, pathOf(c));
  const probed = Result.try(() => {
    const stat = lstatSync(path, { throwIfNoEntry: false });
    if (stat === undefined) return "missing";
    if (realpathSync(path) !== join(realpathSync(dir), pathOf(c)))
      return "symlink";
    if (stat.size === 0) return "empty";
    return hashFile(path) === c.sha256 ? undefined : "altered";
  });
  return Result.isSuccess(probed) ? probed.success : "unreadable";
};

export const scoreArena = (input: {
  readonly dir: string;
  readonly pin: ArenaPin;
  readonly cases: ReadonlyArray<ArenaCase>;
  readonly run: (path: string, axioms: ReadonlyArray<string>) => Run;
  readonly summaryOk: (out: string, axioms: ReadonlyArray<string>) => boolean;
}) => {
  const { dir, pin } = input;
  const results = input.cases.map((c) => {
    const reason = unusable(dir, c);
    if (reason !== undefined)
      return { ...c, verdict: "notRun", reason, pass: false };
    const axioms = [
      ...pin.axioms,
      ...Object.keys(pin.axiomExceptions).filter((a) =>
        pin.axiomExceptions[a]?.includes(c.name)
      ),
    ];
    const r = input.run(join(dir, pathOf(c)), axioms);
    const verdict = classify({ ...r, name: c.name });
    const why = r.error?.message ?? r.signal ?? `${r.stdout}${r.stderr}`;
    const pass =
      verdict === SIDES[c.side] &&
      (verdict === "reject" || input.summaryOk(r.stdout, axioms));
    return { ...c, verdict, reason: why.trim().slice(0, 200), pass };
  });
  const count = (rs: typeof results) => ({
    passed: `${String(rs.filter((r) => r.pass).length)}/${String(rs.length)}`,
    verdicts: Rec.map(
      Arr.groupBy(rs, (r) => r.verdict),
      (v) => v.length
    ),
  });
  const tally = (side: Side) => {
    const mine = results.filter((r) => r.side === side);
    return {
      ...count(mine),
      groups: Rec.map(Arr.groupBy(mine, groupOf), count),
    };
  };
  const total = (side: Side) => results.filter((r) => r.side === side).length;
  const totals = {
    soundness: total("soundness"),
    completeness: total("completeness"),
  };
  const failed = results.filter((r) => !r.pass);
  return {
    revision: pin.revision,
    corpusSha256: pin.corpusSha256,
    totals,
    malformed: MALFORMED,
    ok: totals.soundness > 0 && totals.completeness > 0 && failed.length === 0,
    soundness: tally("soundness"),
    completeness: tally("completeness"),
    notRun: failed.filter((r) => r.verdict === "notRun"),
    failures: failed.filter((r) => r.verdict !== "notRun"),
  };
};

export const speedOf = (input: {
  readonly workloads: ReadonlyArray<Record<string, unknown>>;
  readonly runs: number;
}) => {
  const metric = "instructionsRetired";
  const measured = input.workloads.every(
    (w) =>
      Schema.is(Samples)(w[metric]) && w[metric].samples.length === input.runs
  );
  return { metric, status: measured ? "measured" : "unavailable" };
};
