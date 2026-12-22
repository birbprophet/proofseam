import { createHash } from "node:crypto";
import {
  closeSync,
  lstatSync,
  openSync,
  readSync,
  realpathSync,
} from "node:fs";
import { join } from "node:path";

import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const SIDES = { soundness: "reject", completeness: "accept" } as const;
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
export interface Run {
  readonly status: number | null;
  readonly signal: string | null;
  readonly error?: Error | undefined;
  readonly stdout: string;
  readonly stderr: string;
}

const REJECTION =
  /^error: line \d+: (?:type mismatch: |loose bound variable #|unknown (?:constant: |free variable #)|expected (?:Sort|function type) for expression #|universe level (?:argument|parameter) count mismatch|undeclared universe parameter |duplicate (?:declaration: |universe parameter |key in JSON object)|open expression with loose |expression '\w+' contains loose |theorem .* must have type in Prop|(?:unsafe or )?non-safe (?:declaration|definition) rejected|unsafe \w+ rejected|invalid (?:projection |inductive block: |quotient declaration: )|standard axiom does not have |(?:missing|invalid|unpaired) low surrogate |(?:name|name prefix|level|expr) id out of bounds)/u;

export const classify = (r: Run) => {
  if (r.error !== undefined || r.signal !== null) return "decline";
  if (r.status === 0) return "accept";
  return r.status === 1 && REJECTION.test(r.stderr) ? "reject" : "decline";
};

const groupOf = ({ name }: { readonly name: string }) =>
  name.includes("/") ? name.slice(0, name.indexOf("/")) : "top";
const pathOf = (c: ArenaCase) => join(c.side, `${c.name}.ndjson`);

export const corpusDigest = (cases: ReadonlyArray<ArenaCase>) =>
  createHash("sha256")
    .update(
      Arr.sort(
        cases.map((c) => `${SIDES[c.side]} ${c.sha256} ${c.name}\n`),
        Str.Order
      ).join("")
    )
    .digest("hex");

export const loadIndex = ({
  index,
  pin,
}: {
  readonly index: string;
  readonly pin: ArenaPin;
}): Result.Result<ReadonlyArray<ArenaCase>, string> => {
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
  const stray = Object.values(pin.axiomExceptions)
    .flat()
    .find((n) => !cases.some((c) => c.side === "completeness" && c.name === n));
  return stray === undefined
    ? Result.succeed(cases)
    : Result.fail(`axiom exception is not a must-accept case: ${stray}`);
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
    if (!stat.isFile()) return "not a regular file";
    if (stat.size === 0) return "empty";
    return hashFile(path) === c.sha256 ? undefined : "sha256 mismatch";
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
    const verdict = classify(r);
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
  const failed = results.filter((r) => !r.pass);
  return {
    revision: pin.revision,
    ok: failed.length === 0,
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
