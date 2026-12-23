import { existsSync, realpathSync } from "node:fs";
import { dirname, join, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Context from "effect/Context";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Layer from "effect/Layer";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { nodeProbeHost, probeMemGuard, spawnOk } from "../mem.ts";
import {
  AntiTheaterGateReport,
  AssayReport,
  assayGatePassed,
  type DifferentialAssumptionWitness,
  evaluateAntiTheaterGate,
  ModuleAssayReport,
  parseAssayOutput,
  runModuleDefinitionHoleGate,
  selectModuleEmitterTargets,
  synthesizeAntiTheaterReceipt,
  type VacuityGateOutcome,
} from "./anti-theater-gate.ts";
import {
  type Lean4VerifierConfig,
  type LeanAuditReport,
  type LeanDriverCache,
  makeLean4VerifierLayer,
  runStrictLeanAudit,
  scanStatementSource,
  type SandboxMode,
  VerifierBackend,
  VerifierError,
  type VerifyRequest,
} from "./index.ts";
import { sealGateEvidence } from "./kernel-replay.ts";
import { prepareLeanEnv, scanClosure } from "./lean-audit.ts";
import {
  buildSandboxInvocation,
  execRaw,
  pickEnv,
  resolveBins,
  resolveSb,
  wrapErr,
} from "./sandbox.ts";
import {
  canon,
  CONST_RE,
  DEFAULT_MEMORY_MAX_MIB,
  leanJ,
  toErr,
} from "./types.ts";
import type { VerdictAxiomApproval } from "./verdict-axioms.ts";

export const MutationOutcome = S.Literals([
  "killed",
  "survived",
  "timeout",
  "error",
]);
export type MutationOutcome = typeof MutationOutcome.Type;
export const MutationClass = S.Literals([
  "negateConclusion",
  "dropHypothesis",
  "flipComparison",
  "swapConstant",
]);
export type MutationClass = typeof MutationClass.Type;
export const MutationSpec = S.Struct({
  target: C.WellFormedString,
  kind: MutationClass,
  sourceHash: C.Sha256Digest,
  mutantHash: C.Sha256Digest,
});
export type MutationSpec = typeof MutationSpec.Type;
export const MutationResult = S.Struct({
  spec: MutationSpec,
  outcome: MutationOutcome,
});
export type MutationResult = typeof MutationResult.Type;
export const VacuityVerdict = S.Literals(["sound", "vacuous", "inconclusive"]);
export type VacuityVerdict = typeof VacuityVerdict.Type;
export const MutationLedger = S.Struct({
  required: S.Array(MutationSpec),
  results: S.Array(MutationResult),
});
export type MutationLedger = typeof MutationLedger.Type;

const key = S.encodeSync(S.fromJsonString(MutationSpec));
export const computeMutationLedgerDigest = ({
  required,
  results,
}: MutationLedger) =>
  C.sha256Digest(
    C.canonicalJson([
      "vacuity-gate/1",
      Arr.sort(
        Arr.map(required, (m) => key(m)),
        Str.Order
      ),
      Arr.sort(
        Arr.map(results, ({ spec, outcome }) => key(spec) + outcome),
        Str.Order
      ),
    ])
  );

export const certifyMutationOutcome = ({
  claims,
  name,
  verdict,
}: {
  readonly claims: ReadonlyArray<C.SurfaceClaim>;
  readonly name: string;
  readonly verdict: MutationOutcome;
}): MutationOutcome => {
  if (verdict !== "killed" && verdict !== "survived") return "error";
  const claim = Arr.findFirst(claims, (c) => c.name === name);
  if (claim._tag === "None") return "error";
  const status = claim.value.status;
  return status === "proven" || status === "inconclusive" ? verdict : "error";
};

export const evaluateVacuityGate = (
  ledger: MutationLedger & {
    readonly digest: C.Sha256Digest | undefined;
    readonly expectedDigest?: C.Sha256Digest;
  }
): VacuityVerdict => {
  if (!S.is(MutationLedger)(ledger)) return "inconclusive";
  const digest = computeMutationLedgerDigest(ledger);
  if (ledger.digest !== digest || (ledger.expectedDigest ?? digest) !== digest)
    return "inconclusive";
  const { required, results } = ledger;
  if (Arr.some(results, (r) => r.outcome === "survived")) return "vacuous";
  if (
    !Arr.some(required, (m) => m.kind !== "negateConclusion") ||
    Arr.some(results, (r) => r.outcome !== "killed")
  )
    return "inconclusive";
  const killed = new Set(Arr.map(results, (r) => key(r.spec)));
  return Arr.every(required, (m) => killed.has(key(m)))
    ? "sound"
    : "inconclusive";
};

interface Token {
  text: string;
  start: number;
  end: number;
  depth: number;
}

const tokenize = (source: string) => {
  const tokens: Token[] = [];
  const lex =
    /\s+|--[^\n]*|\/-|r(#*)"|"(?:\\[\s\S]|[^"\\])*"|'(?:\\.|[^'\\])'|[\p{L}_][\p{L}\p{N}_'!?.]*|[0-9][\w.]*|:=|->|=>|<=|>=|!=|==|↔|./gu;
  let depth = 0;
  for (let m = lex.exec(source); m; m = lex.exec(source)) {
    let text = m[0];
    if (/^(?:\s|--)/u.test(text)) continue;
    if (text === "/-") {
      const comment = /\/-|-\//g;
      comment.lastIndex = lex.lastIndex;
      let level = 1;
      while (level > 0) {
        const marker = comment.exec(source);
        if (!marker) return [];
        level += marker[0] === "/-" ? 1 : -1;
      }
      lex.lastIndex = comment.lastIndex;
      continue;
    }
    if (m[1] !== undefined) {
      const closer = '"' + m[1];
      const stop = Option.getOrElse(
        Str.indexOf(closer)(Str.slice(lex.lastIndex)(source)),
        () => -1
      );
      if (stop < 0) return [];
      lex.lastIndex += stop + closer.length;
      text = '""';
    }
    if (/^[)\]}]$/.test(text)) depth--;
    tokens.push({ text, start: m.index, end: lex.lastIndex, depth });
    if (/^[([{]$/.test(text)) depth++;
  }
  return tokens;
};

const flips = new Map([
  ["<", "≥"],
  ["≤", ">"],
  ["<=", ">"],
  [">", "≤"],
  ["≥", "<"],
  [">=", "<"],
  ["=", "≠"],
  ["≠", "="],
]);

const index = (tokens: Token[], predicate: (t: Token, i: number) => boolean) =>
  Option.getOrElse(Arr.findFirstIndex(tokens, predicate), () => -1);
const find = (tokens: Token[], predicate: (t: Token) => boolean) =>
  Option.getOrUndefined(Arr.findFirst(tokens, predicate));

const locate = (source: string, target: string) => {
  const tokens = tokenize(source);
  const scopes: string[] = [];
  const hits: number[] = [];
  for (const [i, t] of tokens.entries()) {
    if (t.depth !== 0) continue;
    const name = tokens[i + 1]?.text ?? "";
    if (t.text === "namespace") scopes.push(name);
    if (t.text === "section") scopes.push("");
    if (t.text === "end") scopes.pop();
    if (
      (t.text === "theorem" || t.text === "lemma") &&
      Arr.join(Arr.filter([...scopes, name], Boolean), ".") === target
    )
      hits.push(i + 2);
  }
  const [start] = hits;
  if (start === undefined || hits.length !== 1) return;
  const header: Token[] = [];
  for (const token of tokens.slice(start)) {
    if (token.depth === 0 && token.text === ":=") {
      const proof = tokens[start + header.length + 1];
      if (!proof) return;
      const end = find(
        tokens.slice(start + header.length + 2),
        (t) =>
          t.depth === 0 &&
          /^(theorem|lemma|def|example|end|namespace|section|abbrev|instance|variable|structure|inductive)$/.test(
            t.text
          )
      );
      return { header, proof: proof.start, end: end?.start ?? source.length };
    }
    if (
      token.depth === 0 &&
      /^(let|where|theorem|lemma|def|example|end|match|by)$/.test(token.text)
    )
      return;
    header.push(token);
  }
  return;
};

interface Edit {
  readonly start: number;
  readonly end: number;
  readonly text: string;
}
interface Mutant {
  readonly spec: MutationSpec;
  readonly statement: string;
  readonly replay: string;
}

const binders = (
  region: Token[],
  later: Token[],
  hyps: Edit[],
  anon: Edit[]
) => {
  const base = region[0]?.depth ?? 0;
  for (let i = 0; i < region.length; i++) {
    const open = region[i];
    if (!open || open.text === ":") return;
    if (flips.has(open.text)) {
      const end = region.at(-1)?.end ?? open.end;
      hyps.push({ start: open.start, end, text: "" });
      return;
    }
    if (!/^[([{]$/.test(open.text)) continue;
    const j = index(region, (t, k) => k > i && t.depth === base);
    const close = region[j];
    if (!close) return;
    const group = region.slice(i + 1, j);
    const names = group.slice(
      0,
      Math.max(
        index(group, (t) => t.text === ":"),
        0
      )
    );
    const rest = [...region.slice(j + 1), ...later];
    const used = Arr.some(names, (n) =>
      Arr.some(
        rest,
        (t) => t.text === n.text || Str.startsWith(n.text + ".")(t.text)
      )
    );
    if (!used) {
      hyps.push({ start: open.start, end: close.end, text: "" });
      for (const n of names) anon.push({ ...n, text: "_" });
    }
    i = j;
  }
};

const plan = (source: string, target: string) => {
  if (!S.is(C.WellFormedString)(source) || source.length > 1_048_576) return;
  const site = locate(source, target);
  if (!site) return;
  const { header } = site;
  const colon = index(header, (t) => t.depth === 0 && t.text === ":");
  const sep = header[colon],
    tail = header.at(-1);
  if (!sep || !tail) return;
  const hyps: Edit[] = [];
  const anon: Edit[] = [];
  binders(header.slice(0, colon), header.slice(colon + 1), hyps, anon);
  let goal = header.slice(colon + 1);
  while (goal.length > 0) {
    const first = goal[0],
      last = goal.at(-1);
    if (!first || !last) return;
    if (
      first.text === "(" &&
      last.text === ")" &&
      Arr.every(goal.slice(1, -1), (t) => t.depth > first.depth)
    ) {
      goal = goal.slice(1, -1);
      continue;
    }
    const universal = first.text === "∀";
    const split = index(
      goal,
      (t) =>
        t.depth === first.depth &&
        (universal ? t.text === "," : /^(→|->)$/.test(t.text))
    );
    const arrow = goal[split];
    if (split < 0 || !arrow) break;
    if (universal)
      binders(goal.slice(1, split), goal.slice(split + 1), hyps, anon);
    else hyps.push({ start: first.start, end: arrow.end, text: "" });
    goal = goal.slice(split + 1);
  }
  const first = goal[0],
    last = goal.at(-1);
  if (!first || !last) return;
  const apply = (edits: Edit[], from: number, to: number) => {
    let out = "";
    let at = from;
    for (const e of Arr.sortWith(edits, (e) => e.start, Num.Order))
      if (e.start >= at && e.end <= to) {
        out += Str.slice(at, e.start)(source) + e.text;
        at = e.end;
      }
    return Str.trim(out + Str.slice(at, to)(source));
  };
  const statement = (edits: Edit[]) => {
    const all = [
      ...edits,
      ...Arr.filter(
        anon,
        (a) => !Arr.some(edits, (e) => e.start <= a.start && a.end <= e.end)
      ),
    ];
    const head =
      header[0] === sep ? "" : apply(all, header[0]?.start ?? 0, sep.start);
    const body = apply(all, sep.end, tail.end);
    return head ? `∀ ${head}, ${body}` : body;
  };
  const mutants: Mutant[] = [];
  const sourceHash = C.sha256Digest(source);
  const add = (kind: MutationClass, edit: Edit) => {
    const text = statement([edit]);
    const spec = { target, kind, sourceHash, mutantHash: C.sha256Digest(text) };
    mutants.push({
      spec,
      statement: text,
      replay: apply([edit], 0, source.length) + "\n",
    });
  };
  const conclusion = Str.slice(first.start, last.end)(source);
  const wrap = (text: string) => ({ ...first, end: last.end, text });
  for (const h of hyps) add("dropHypothesis", h);
  const n = find(goal, (t) => /^[1-9]\d*$/.test(t.text));
  if (n) {
    const v = BigInt(n.text);
    const to = (k: bigint) =>
      `(${Str.slice(first.start, n.start)(source)}${String(k)}${Str.slice(n.end, last.end)(source)})`;
    add("swapConstant", wrap(`${to(v + 1n)} ∧ ${to(v - 1n)}`));
  }
  const isCmp = (t: Token) => flips.has(t.text);
  const cmp = find(goal, isCmp) ?? find(header, isCmp);
  if (cmp) add("flipComparison", { ...cmp, text: flips.get(cmp.text) ?? "" });
  add("negateConclusion", wrap(`¬ (${conclusion})`));
  if (mutants.length > 64) return;
  const trivial =
    conclusion === "True" ||
    (goal.length === 3 && goal[1]?.text === "=" && first.text === last.text);
  return { mutants, trivial, site };
};

interface Target {
  readonly source: string;
  readonly target: string;
}
export const generateMutations = ({
  source,
  target,
}: Target): ReadonlyArray<Mutant> => plan(source, target)?.mutants ?? [];

const leaf = "first | decide | omega | (simp_all; done) | grind";
const TYPE_BOUNDS = new Map<string, readonly [string, string]>([
  ["UInt8", ["0", "255"]],
  ["UInt16", ["0", "65535"]],
  ["UInt32", ["0", "4294967295"]],
  ["UInt64", ["0", "18446744073709551615"]],
  ["USize", ["0", "65535"]],
  ["Int8", ["-128", "127"]],
  ["Int16", ["-32768", "32767"]],
  ["Int32", ["-2147483648", "2147483647"]],
  ["Int64", ["-9223372036854775808", "9223372036854775807"]],
]);
export const boundaryRefuteCandidates = (
  statement: string
): ReadonlyArray<string> => {
  const tokens = tokenize(statement);
  const texts = new Set(Arr.map(tokens, (t) => t.text));
  const hasNat = Arr.some(
    [...texts],
    (t) => t === "Nat" || /^(?:UInt\d*|USize|Fin)$/.test(t)
  );
  const hasInt = Arr.some([...texts], (t) => t === "Int" || /^Int\d+$/.test(t));
  const hasNum = Arr.some(tokens, (t) => /^\d+$/.test(t.text));
  const hasBool = texts.has("Bool");
  const hasProp = texts.has("Prop");
  const hasList = texts.has("List");
  const known = hasNat || hasInt || hasBool || hasProp || hasList;
  const out: Array<string> = [];
  const add = (term: string, cap = 12) => {
    if (!out.includes(term) && out.length < cap) out.push(term);
  };
  if (hasNat || hasInt || hasNum || !known) {
    add("0");
    add("1");
    add("-1");
    add("2");
    add("3");
  }
  for (const t of texts) {
    const bounds = TYPE_BOUNDS.get(t);
    if (bounds !== undefined) {
      add(bounds[0]);
      add(bounds[1]);
    }
  }
  if (hasList || !known) {
    add("[]");
    add("[0]");
    add("[1]");
    if (hasInt) add("[-1]");
    if (hasBool) {
      add("[false]");
      add("[true]");
    }
  }
  if (hasBool || !known) {
    add("false");
    add("true");
  }
  if (hasProp || !known) {
    add("True");
    add("False");
  }
  return out.length > 0 ? out : ["0", "1", "True", "False"];
};
const refuteWith = (candidates: ReadonlyArray<string>, depth: number): string =>
  depth === 0
    ? leaf
    : `first | ${Arr.join(
        Arr.map(
          candidates,
          (c) =>
            `(refine Classical.not_forall.2 ⟨${c}, ?_⟩; ${refuteWith(candidates, depth - 1)})`
        ),
        " | "
      )} | ${leaf}`;
const refute = (statement: string) =>
  refuteWith(boundaryRefuteCandidates(statement), 2);
const prove = `first | ${leaf} | (intros; ${leaf})`;

const moduleName = "Gate";
const sourcePath = moduleName + ".lean";
const failure = (code: VerifierError["code"], message: string) =>
  VerifierError.make({ backend: "lean4", moduleName, code, message });

export const runVacuityGate = Effect.fn("runVacuityGate")(function* ({
  source,
  target,
  sandboxMode = "strict",
  timeoutMs,
  driverCache,
  extraFiles = [],
}: Target & {
  readonly sandboxMode?: SandboxMode;
  readonly timeoutMs?: number;
  readonly driverCache?: LeanDriverCache;
  readonly extraFiles?: ReadonlyArray<readonly [string, string]>;
}) {
  if (sandboxMode !== "strict" && sandboxMode !== "auto")
    return yield* failure("sandbox-unavailable", "OS sandbox required");
  const scan = scanStatementSource({ raw: source, path: sourcePath });
  if (Result.isFailure(scan))
    return yield* failure(scan.failure.code, scan.failure.message);
  const fs = yield* FS.FileSystem;
  return yield* Effect.scoped(
    Effect.gen(function* () {
      const dir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-gate-" });
      yield* Effect.forEach(
        extraFiles,
        ([m, text]) => {
          const dst = join(dir, `${Str.replaceAll(".", sep)(m)}.lean`);
          return Effect.andThen(
            fs.makeDirectory(dirname(dst), { recursive: true }),
            fs.writeFileString(dst, text)
          );
        },
        { concurrency: 1 }
      );
      const layer = makeLean4VerifierLayer({
        projectDir: dir,
        workspaceDir: dir,
        sandboxMode: "strict",
        timeoutMs,
        driverCache,
      });
      const services = yield* Layer.build(layer);
      const backend = Context.get(services, VerifierBackend);
      const request = { moduleName, sourcePath, specHash: "unpinned" as const };
      const claims = (code: string) =>
        fs.writeFileString(join(dir, sourcePath), code).pipe(
          Effect.andThen(backend.auditModule(request)),
          Effect.map((r): ReadonlyArray<C.SurfaceClaim> => r.receipt.claims),
          Effect.catch((e) =>
            Effect.succeed<MutationOutcome>(
              S.is(VerifierError)(e) && e.code === "timeout"
                ? "timeout"
                : "error"
            )
          )
        );
      const judge = (
        got: ReadonlyArray<C.SurfaceClaim> | MutationOutcome,
        name: string,
        verdict: MutationOutcome
      ): MutationOutcome =>
        typeof got === "string"
          ? got
          : certifyMutationOutcome({ claims: got, name, verdict });
      yield* fs.writeFileString(join(dir, sourcePath), source);
      const original = yield* backend.verifyModule(request);
      const p = plan(source, target);
      if (
        !p ||
        !Arr.some(
          original.claims,
          (c) => c.name === target && c.status === "proven"
        )
      )
        return yield* failure("missing-theorem", target);
      if (p.trivial) return yield* failure("vacuous-theorem", target);
      const scope = Str.slice(
        0,
        Str.lastIndexOf(".")(target).pipe(Option.getOrElse(() => -1)) + 1
      )(target);
      const probe = (lines: ReadonlyArray<string>) =>
        Str.slice(0, p.site.end)(source) +
        "\n" +
        Arr.join(lines, "") +
        Str.slice(p.site.end)(source);
      const kill = (i: number, m: Mutant) =>
        `theorem vacuity_k${i} : ¬ (${m.statement}) := by ${refute(m.statement)}\n`;
      const batch = yield* claims(
        probe(Arr.map(p.mutants, (m, i) => kill(i, m)))
      );
      const results = yield* Effect.reduce(
        p.mutants,
        (): ReadonlyArray<MutationResult> => [],
        (acc, m, i) => {
          if (Arr.some(acc, (r) => r.outcome === "survived"))
            return Effect.succeed(acc);
          const killName = `${scope}vacuity_k${i}`;
          const steps: Array<readonly [string, string, MutationOutcome]> = [
            [
              probe([
                `theorem vacuity_s${i} : ${m.statement} := by ${prove}\n`,
              ]),
              `${scope}vacuity_s${i}`,
              "survived",
            ],
            [probe([kill(i, m)]), killName, "killed"],
            [m.replay, target, "survived"],
          ];
          const batched = judge(batch, killName, "killed") === "killed";
          const settled = Arr.some(acc, (r) => r.outcome !== "killed");
          const todo = settled ? steps.slice(0, 1) : steps;
          return Effect.reduce(
            batched ? [] : todo,
            (): MutationOutcome => (batched ? "killed" : "error"),
            (o, [code, name, verdict]) =>
              o === "killed" || o === "survived"
                ? Effect.succeed(o)
                : Effect.map(claims(code), (got) => {
                    const next = judge(got, name, verdict);
                    return next === "error" ? o : next;
                  })
          ).pipe(Effect.map((outcome) => [...acc, { spec: m.spec, outcome }]));
        }
      );
      const ledger = {
        required: Arr.map(p.mutants, (m) => m.spec),
        results,
      };
      const digest = computeMutationLedgerDigest(ledger);
      return {
        ...ledger,
        verdict: evaluateVacuityGate({ ...ledger, digest }),
        digest,
      };
    })
  );
});

export {
  AntiTheaterGateReport,
  AssayReport,
  assayGatePassed,
  evaluateAntiTheaterGate,
  ModuleAssayReport,
  parseAssayOutput,
  runModuleDefinitionHoleGate,
  selectModuleEmitterTargets,
  synthesizeAntiTheaterReceipt,
};

const DEFAULT_LEAN_DIR = fileURLToPath(
  new URL("../../../../lean", import.meta.url)
);
const ASSAY_LIB_REL = join(
  ".lake",
  "packages",
  "assay",
  ".lake",
  "build",
  "lib",
  "lean"
);
const PLAUSIBLE_LIB_REL = join(
  ".lake",
  "packages",
  "plausible",
  ".lake",
  "build",
  "lib",
  "lean"
);

const assayOpt = (name: string, value: number | undefined) =>
  value === undefined ? [] : [`set_option ${name} ${String(value)} in`];

const isValidOpt = (value: number | undefined, min: number) =>
  value === undefined || (Number.isSafeInteger(value) && value >= min);

export const runDefinitionHoleGate = Effect.fn("runDefinitionHoleGate")(
  function* ({
    source,
    target,
    sandboxMode = "strict",
    timeoutMs = 60_000,
    memoryMaxMiB = DEFAULT_MEMORY_MAX_MIB,
    samples,
    maxSize,
    seed,
    leanDir = DEFAULT_LEAN_DIR,
  }: Target & {
    readonly sandboxMode?: SandboxMode;
    readonly timeoutMs?: number;
    readonly memoryMaxMiB?: number;
    readonly samples?: number;
    readonly maxSize?: number;
    readonly seed?: number;
    readonly leanDir?: string;
  }) {
    if (sandboxMode !== "strict" && sandboxMode !== "auto")
      return yield* failure("sandbox-unavailable", "OS sandbox required");
    if (!CONST_RE.test(target))
      return yield* failure("invalid-input", `Invalid def target: ${target}`);
    if (
      !Number.isFinite(timeoutMs) ||
      timeoutMs <= 0 ||
      !Number.isSafeInteger(memoryMaxMiB) ||
      memoryMaxMiB < 64 ||
      !isValidOpt(samples, 1) ||
      !isValidOpt(maxSize, 0) ||
      !isValidOpt(seed, 0)
    )
      return yield* failure("invalid-input", "Invalid assay gate options");
    const scan = scanStatementSource({ raw: source, path: "Target.lean" });
    if (Result.isFailure(scan))
      return yield* failure(scan.failure.code, scan.failure.message);
    const assayLib = join(leanDir, ASSAY_LIB_REL);
    const plausibleLib = join(leanDir, PLAUSIBLE_LIB_REL);
    if (
      !existsSync(join(assayLib, "Assay.olean")) ||
      !existsSync(join(plausibleLib, "Plausible.olean"))
    )
      return yield* failure(
        "process-failed",
        "Assay not built; run lake build Assay --wfail in lean/"
      );
    const fs = yield* FS.FileSystem;
    const spawner = yield* CPS.ChildProcessSpawner;
    const [env, eh] = pickEnv(process.env);
    const cfg = {
      projectDir: leanDir,
      workspaceDir: leanDir,
      sandboxMode: "strict" as const,
    };
    const s0 = yield* resolveSb({ s: spawner, c: cfg, ep: env.PATH });
    const [lean] = yield* Effect.try({
      try: () => resolveBins({ c: {}, eh, ep: env.PATH }),
      catch: (e) =>
        VerifierError.make({
          backend: "lean4",
          moduleName: "AssayProbe",
          code: "process-failed",
          message: e instanceof Error ? e.message : String(e),
        }),
    });
    const mg = yield* probeMemGuard({
      run: spawnOk(spawner),
      host: nodeProbeHost(process.env),
      maxMiB: memoryMaxMiB,
    });
    const e1 = prepareLeanEnv({ lean, env, eh });
    const extraLeanPaths = [canon(assayLib), canon(plausibleLib)];
    return yield* Effect.scoped(
      Effect.gen(function* () {
        const dir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-assay-" });
        const tmpDir = yield* fs.makeTempDirectoryScoped({
          prefix: "ps-assay-tmp-",
        });
        yield* fs.writeFileString(join(dir, "Target.lean"), source);
        const probeSource = Arr.join(
          [
            "import Assay",
            "import Target",
            "",
            "set_option assay.failOnHole true in",
            ...assayOpt("assay.samples", samples),
            ...assayOpt("assay.maxSize", maxSize),
            ...assayOpt("assay.seed", seed),
            `#assay ${target}`,
            "",
          ],
          "\n"
        );
        yield* fs.writeFileString(join(dir, "AssayProbe.lean"), probeSource);
        const [rS, rT] = [realpathSync(dir), realpathSync(tmpDir)];
        const sEnv = { ...e1, LEAN_SRC_PATH: rS };
        const runLean = (lbl: string, args: ReadonlyArray<string>) =>
          Effect.gen(function* () {
            if (!s0[0])
              return yield* failure(
                "sandbox-unavailable",
                "OS sandbox required"
              );
            const inv = buildSandboxInvocation({
              platform: s0[2],
              sandboxBin: s0[1],
              stageDir: rS,
              tmpDir: rT,
              writableStage: true,
              extraLeanPaths,
              elanHome: eh,
              env: sEnv,
              command: lean,
              args,
            });
            const { out, err, status } = yield* execRaw({
              s: spawner,
              c0: inv.command,
              a0: inv.args,
              o: { cwd: rS, env: inv.env },
              g: mg,
            });
            return {
              out,
              err,
              code: status._tag === "Exited" ? Number(status.code) : -1,
            };
          }).pipe(
            Effect.timeout(Duration.millis(timeoutMs)),
            Effect.mapError(wrapErr({ mod: "AssayProbe", lbl, ms: timeoutMs }))
          );
        const compiled = yield* runLean("assay compile", [
          ...leanJ,
          "-DautoImplicit=false",
          "-DwarningAsError=true",
          "-o",
          join(rS, "Target.olean"),
          join(rS, "Target.lean"),
        ]);
        const compileDiag = Arr.join(
          Arr.filter(
            [Str.trim(compiled.out), Str.trim(compiled.err)],
            (s) => s !== ""
          ),
          "\n"
        );
        if (compiled.code !== 0 || compileDiag !== "")
          return yield* failure(
            "process-failed",
            compileDiag || `Target compile exited ${String(compiled.code)}`
          );
        const probed = yield* runLean("assay probe", [
          ...leanJ,
          join(rS, "AssayProbe.lean"),
        ]);
        const combined = `${probed.out}\n${probed.err}`;
        const report = parseAssayOutput({ target, output: combined });
        if (
          probed.code !== 0 &&
          report.total === 0 &&
          report.holeMessages.length === 0
        )
          return yield* failure(
            "process-failed",
            Str.trim(combined) || `Assay probe exited ${String(probed.code)}`
          );
        if (probed.code !== 0 && report.verdict === "sound")
          return { ...report, verdict: "inconclusive" as const };
        return report;
      })
    );
  }
);

export interface VerifyModuleWithGatesInput {
  readonly config: Lean4VerifierConfig;
  readonly request: VerifyRequest;
  readonly assayTargets?: ReadonlyArray<string> | undefined;
  readonly checkEmitters?: boolean | undefined;
  readonly runVacuity?: boolean | undefined;
  readonly minMutantKillPct?: number | undefined;
  readonly samples?: number | undefined;
  readonly maxSize?: number | undefined;
  readonly seed?: number | undefined;
  readonly leanDir?: string | undefined;
  readonly approvedAssumptions?:
    | ReadonlyArray<VerdictAxiomApproval>
    | undefined;
  readonly differentialWitnessAssumptions?:
    | ReadonlyArray<DifferentialAssumptionWitness>
    | undefined;
  readonly differentialWitnessHmac?: C.HmacSha256Tag | undefined;
  readonly replayAuthKey?: string | Uint8Array | undefined;
}

export interface VerifyModuleWithGatesResult {
  readonly ok: boolean;
  readonly audit: LeanAuditReport;
  readonly gateReport: AntiTheaterGateReport;
}

export const verifyModuleWithAntiTheaterGate = Effect.fn(
  "verifyModuleWithAntiTheaterGate"
)(function* (
  input: VerifyModuleWithGatesInput
): Effect.fn.Return<
  VerifyModuleWithGatesResult,
  VerifierError,
  CPS.ChildProcessSpawner | FS.FileSystem
> {
  const mod = input.request.moduleName;
  const projectDir = resolve(input.config.projectDir);
  const sc = yield* Effect.try({
    try: () =>
      scanClosure({ c: input.config, dir: projectDir, req: input.request }),
    catch: toErr(mod),
  });
  const baseSpecHash: C.Sha256Digest =
    input.request.specHash === "unpinned"
      ? sc.specHash
      : input.request.specHash;
  if (
    input.request.specHash !== "unpinned" &&
    input.request.specHash !== sc.specHash
  )
    return yield* VerifierError.make({
      backend: "lean4",
      moduleName: mod,
      code: "invalid-input",
      message: `spec hash ${sc.specHash} != pinned ${input.request.specHash}`,
    });
  const audit = yield* runStrictLeanAudit({
    config: input.config,
    request: input.request,
  });
  const theoremNames = Arr.map(audit.vacuity, (v) => v.name);

  const explicitTargets = Arr.dedupe(input.assayTargets ?? []);
  const emitterTargets =
    input.checkEmitters === true
      ? selectModuleEmitterTargets({ audit, moduleName: mod })
      : [];
  const resolvedTargets = Arr.dedupe([...explicitTargets, ...emitterTargets]);
  const assayRequested =
    explicitTargets.length > 0 || input.checkEmitters === true;

  let assaySpecHash: C.Sha256Digest | undefined = undefined;
  let assayReports: ReadonlyArray<AssayReport> = [];
  if (resolvedTargets.length > 0) {
    const assayRes = yield* runModuleDefinitionHoleGate({
      config: input.config,
      request: input.request,
      targets: resolvedTargets,
      samples: input.samples,
      maxSize: input.maxSize,
      seed: input.seed,
      leanDir: input.leanDir,
    });
    assaySpecHash = assayRes.specHash;
    assayReports = assayRes.reports;
  }

  const defByName = new Map(
    Arr.map(audit.compiledDefs, (d) => [d.name, d] as const)
  );
  const unwitnessedSet = new Set(
    Arr.map(
      Arr.filter(audit.vacuity, (v) => v.status === "unwitnessed"),
      (v) => v.name
    )
  );
  const scopedUnwitnessed =
    resolvedTargets.length > 0
      ? Arr.dedupe(
          Arr.filter(
            Arr.flatMap(
              resolvedTargets,
              (t) => defByName.get(t)?.referencedByTheorems ?? []
            ),
            (thm) => unwitnessedSet.has(thm)
          )
        )
      : [];
  const runAllVacuity =
    input.runVacuity === true ||
    (!assayRequested && input.runVacuity !== false);
  let vacuityTheoremTargets: ReadonlyArray<string> = [];
  if (runAllVacuity) vacuityTheoremTargets = theoremNames;
  else if (input.runVacuity !== false)
    vacuityTheoremTargets = scopedUnwitnessed;

  let vacuityGates: ReadonlyArray<VacuityGateOutcome> = [];
  if (vacuityTheoremTargets.length > 0) {
    const targetEntry = Arr.findFirst(sc.files, ([m]) => m === mod);
    const extraFiles = Arr.filter(sc.files, ([m]) => m !== mod);
    if (targetEntry._tag === "Some") {
      const [, modSource] = targetEntry.value;
      const sourceHash = C.sha256Digest(modSource);
      const rootTheorems = new Set(
        Arr.map(
          Arr.filter(
            audit.elaboratedTheorems ?? [],
            (t) => t.moduleName === mod && t.isAuxiliary !== true
          ),
          (t) => t.name
        )
      );
      const targetsToCheck = Arr.filter(vacuityTheoremTargets, (thm) =>
        rootTheorems.has(thm)
      );
      const seal = (outcome: VacuityGateOutcome) =>
        sealGateEvidence({
          scope: { moduleName: mod, specHash: sc.specHash },
          evidence: outcome,
        });
      vacuityGates = yield* Effect.forEach(
        targetsToCheck,
        (thm) =>
          Effect.gen(function* () {
            const ran = yield* Effect.result(
              runVacuityGate({
                source: modSource,
                target: thm,
                sandboxMode: input.config.sandboxMode ?? "strict",
                ...(input.config.timeoutMs === undefined
                  ? {}
                  : { timeoutMs: input.config.timeoutMs }),
                ...(input.config.driverCache === undefined
                  ? {}
                  : { driverCache: input.config.driverCache }),
                extraFiles,
              }).pipe(Effect.mapError(toErr(mod)))
            );
            if (Result.isSuccess(ran)) {
              return seal({
                moduleName: mod,
                target: thm,
                sourceHash,
                required: ran.success.required,
                results: ran.success.results,
                verdict: ran.success.verdict,
                digest: ran.success.digest,
              });
            }
            if (ran.failure.code === "sandbox-unavailable")
              return yield* ran.failure;
            const spec: MutationSpec = {
              target: thm,
              kind: "negateConclusion",
              sourceHash,
              mutantHash: C.sha256Digest(`${thm}:${ran.failure.code}`),
            };
            let outcome: MutationOutcome = "error";
            if (ran.failure.code === "vacuous-theorem") outcome = "survived";
            else if (ran.failure.code === "timeout") outcome = "timeout";
            const ledger: MutationLedger = {
              required: [spec],
              results: [{ spec, outcome }],
            };
            return seal({
              moduleName: mod,
              target: thm,
              sourceHash,
              required: ledger.required,
              results: ledger.results,
              verdict: outcome === "survived" ? "vacuous" : "inconclusive",
              digest: computeMutationLedgerDigest(ledger),
            });
          }),
        { concurrency: 1 }
      );
    }
  }

  const headSpecHash: C.Sha256Digest = S.is(C.Sha256Digest)(
    audit.receipt.specHash
  )
    ? audit.receipt.specHash
    : C.sha256Digest(audit.receipt.specHash);
  const gateReport = evaluateAntiTheaterGate({
    audit,
    baseSpecHash,
    headSpecHash,
    assaySpecHash,
    vacuityGates,
    assayReports,
    assayTargets: resolvedTargets.length > 0 ? resolvedTargets : undefined,
    minMutantKillPct: input.minMutantKillPct,
    nonVacuityMode: input.config.nonVacuityMode,
    approvedAssumptions: input.approvedAssumptions,
    differentialWitnessAssumptions: input.differentialWitnessAssumptions,
    differentialWitnessHmac: input.differentialWitnessHmac,
    replayAuthKey: input.replayAuthKey,
  });

  const ok =
    gateReport.verdict.accepted &&
    (!assayRequested || assayGatePassed(gateReport.assayReports));

  return { ok, audit, gateReport };
});
