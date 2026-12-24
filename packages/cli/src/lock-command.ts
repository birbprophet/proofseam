import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as Sh from "./cli-shared.ts";
import {
  evaluateLockOnDisk,
  loadLocalFiles,
  readConfinedFile,
  readObserved,
  readRegularFile,
} from "./contract-gates.ts";

const WORKFLOWS = ".github/workflows";
const DEFAULT_LOCK = ".github/contract-lock.json";

export const LockReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("lock"),
  action: S.Literals(["create", "update", "check"]),
  ok: S.Boolean,
  manifest: S.String,
  manifestDigest: S.NullOr(C.Sha256Digest),
  workflows: S.Array(S.String),
  invariants: S.Array(S.String),
  notes: S.Array(S.String),
  refusals: S.Array(S.String),
});
export type LockReport = typeof LockReport.Type;
const encLock = S.encodeSync(
  S.fromJsonString(C.ContractLockManifest, { space: 2 })
);
const encReport = S.encodeEffect(S.fromJsonString(LockReport));

export interface LockCliInput {
  readonly workflows: ReadonlyArray<string>;
  readonly check: boolean;
  readonly update: boolean;
  readonly manifest: O.Option<string>;
  readonly baseManifest: O.Option<string>;
  readonly observed: O.Option<string>;
  readonly cwd: O.Option<string>;
  readonly script: ReadonlyArray<string>;
  readonly replace: ReadonlyArray<string>;
  readonly allowContinueOnError: boolean;
  readonly json: boolean;
}

const usage = (message: string) => Sh.fail({ code: "usage", message });
const orFail =
  (code: Sh.ProofseamCliError["code"]) =>
  <A>(result: R.Result<A, string>) =>
    R.isFailure(result)
      ? E.fail(Sh.fail({ code, message: result.failure }))
      : E.succeed(result.success);

const readManifest = (file: string) =>
  R.mapError(
    R.flatMap(readRegularFile(file), C.decodeContractLockManifestJson),
    (message) => `${file}: ${message}`
  );

const repoPath = (cwd: string, file: string) =>
  Str.replaceAll(path.sep, "/")(path.relative(cwd, path.resolve(cwd, file)));
const workflowId = (file: string) =>
  Str.replace(/\.ya?ml$/u, "")(path.basename(file));

const discover = (cwd: string): R.Result<ReadonlyArray<string>, string> =>
  R.mapBoth(
    R.try(() => fs.readdirSync(path.join(cwd, WORKFLOWS))),
    {
      onFailure: () => `cannot list ${WORKFLOWS} in ${cwd}`,
      onSuccess: (names) =>
        Arr.map(
          Arr.filter(names, (name) => /\.ya?ml$/u.test(name)).sort(),
          (name) => `${WORKFLOWS}/${name}`
        ),
    }
  );

const writeManifest = (file: string, text: string): R.Result<void, string> => {
  const temporary = `${file}.${String(process.pid)}.tmp`;
  return R.try({
    try: () => {
      fs.mkdirSync(path.dirname(file), { recursive: true });
      const existing = fs.lstatSync(file, { throwIfNoEntry: false });
      if (existing !== undefined && !existing.isFile())
        throw new Error("not a regular file");
      const fd = fs.openSync(temporary, "wx", 0o644);
      const bytes = Buffer.from(text, "utf8");
      for (let done = 0; done < bytes.length;)
        done += fs.writeSync(fd, bytes, done);
      fs.closeSync(fd);
      fs.renameSync(temporary, file);
    },
    catch: (cause) => {
      fs.rmSync(temporary, { force: true });
      return `cannot write ${file}: ${Sh.causeMsg(cause)}`;
    },
  });
};

const scriptName = (invariant: C.LockedInvariantEntry): string | undefined =>
  invariant.sourcePath === "package.json" &&
  Str.startsWith("script:")(invariant.id)
    ? Str.slice("script:".length)(invariant.id)
    : undefined;

const observeAll = (
  cwd: string,
  manifest: C.ContractLockManifest,
  given: ReadonlyArray<C.ObservedInvariant>
): ReadonlyArray<C.ObservedInvariant> => {
  const packageJson = R.getOrElse(
    readConfinedFile({ cwd, file: "package.json" }),
    () => ""
  );
  const observed = Arr.flatMap(manifest.invariants, (invariant) => {
    const name = scriptName(invariant);
    if (name === undefined) return [];
    const locked = C.lockPackageScript({ name, packageJson });
    return R.isSuccess(locked) ? [locked.success.observed] : [];
  });
  const own = new Set(
    Arr.flatMap(manifest.invariants, (i) =>
      scriptName(i) === undefined ? [] : [i.id]
    )
  );
  return [...observed, ...Arr.filter(given, (o) => !own.has(o.id))];
};

const describe = (violations: C.ContractLockVerdict["violations"]) =>
  Arr.map(violations, (v) => `[${v.code}] ${v.message}`);

const finish = (cfg: LockCliInput, report: LockReport) =>
  E.gen(function* () {
    const exitCode = report.ok ? 0 : 2;
    if (cfg.json) {
      const output = yield* encReport(report).pipe(
        E.mapError((e) => Sh.fail({ code: "encode", message: String(e) }))
      );
      return { output, exitCode };
    }
    const verb = {
      create: ["wrote", "did not write"],
      update: ["updated", "did not update"],
      check: ["holds:", "is violated:"],
    }[report.action][report.ok ? 0 : 1];
    const counts = `${String(report.workflows.length)} workflows, ${String(report.invariants.length)} invariants`;
    return {
      output: Arr.join(
        [
          `lock: ${verb ?? ""} ${report.manifest} (${counts})`,
          ...Arr.map(report.notes, (note) => `  note: ${note}`),
          ...Arr.map(report.refusals, (refusal) => `  refused: ${refusal}`),
        ],
        "\n"
      ),
      exitCode,
    };
  });

const reportOf = (
  action: LockReport["action"],
  file: string,
  manifest: C.ContractLockManifest | undefined,
  notes: ReadonlyArray<string>,
  refusals: ReadonlyArray<string>
): LockReport => ({
  tool: "proofseam",
  command: "lock",
  action,
  ok: refusals.length === 0,
  manifest: file,
  manifestDigest: manifest?.manifestDigest ?? null,
  workflows: Arr.map(manifest?.workflows ?? [], (w) => w.id),
  invariants: Arr.map(manifest?.invariants ?? [], (i) => i.id),
  notes,
  refusals,
});

const checkLock = (cfg: LockCliInput, cwd: string, file: string) =>
  E.gen(function* () {
    if (
      cfg.workflows.length + cfg.script.length + cfg.replace.length > 0 ||
      cfg.allowContinueOnError
    )
      return yield* usage(
        "--check takes only --manifest, --base-manifest, --observed, and --cwd"
      );
    const refuse = (message: string) =>
      finish(cfg, reportOf("check", file, undefined, [], [message]));
    const manifest = readManifest(file);
    if (R.isFailure(manifest)) return yield* refuse(manifest.failure);
    const base = O.map(cfg.baseManifest, readManifest);
    if (O.isSome(base) && R.isFailure(base.value))
      return yield* refuse(base.value.failure);
    const observed = O.map(cfg.observed, readObserved);
    if (O.isSome(observed) && R.isFailure(observed.value))
      return yield* refuse(observed.value.failure[1]);
    const verdict = evaluateLockOnDisk({
      cwd,
      input: {
        manifest: manifest.success,
        ...(O.isSome(base) && R.isSuccess(base.value)
          ? { baseManifest: base.value.success }
          : {}),
        observedInvariants: observeAll(
          cwd,
          manifest.success,
          O.isSome(observed) && R.isSuccess(observed.value)
            ? observed.value.success
            : []
        ),
      },
    });
    return yield* finish(
      cfg,
      reportOf(
        "check",
        file,
        manifest.success,
        [],
        describe(verdict.violations)
      )
    );
  });

const buildLock = (
  cfg: LockCliInput,
  cwd: string,
  before: C.ContractLockManifest | undefined,
  requested: ReadonlyArray<string>
): R.Result<
  {
    readonly manifest: C.ContractLockManifest;
    readonly notes: ReadonlyArray<string>;
  },
  string
> =>
  R.gen(function* () {
    const notes: Array<string> = [];
    const sourceOf = (file: string) =>
      R.map(readConfinedFile({ cwd, file }), (yaml): C.WorkflowSource => ({
        path: file,
        yaml,
        localFiles: loadLocalFiles({ cwd, workflows: [yaml] }),
        allowContinueOnError: cfg.allowContinueOnError,
      }));
    const workflows: Array<C.WorkflowContractRule> = [];
    for (const rule of before?.workflows ?? []) {
      const replaced = Arr.contains(cfg.replace, rule.id);
      if (rule.pins !== undefined && !replaced) {
        workflows.push(rule);
        continue;
      }
      const source = yield* sourceOf(rule.path);
      const next = yield* replaced
        ? C.lockWorkflow({ ...source, id: rule.id })
        : C.pinWorkflow({ source, rule });
      workflows.push(next);
      notes.push(...C.lockNotes({ source, rule: next }));
    }
    const known = new Set(Arr.map(workflows, (w) => w.path));
    for (const file of requested) {
      if (known.has(file)) continue;
      known.add(file);
      const source = yield* sourceOf(file);
      const next = yield* C.lockWorkflow({ ...source, id: workflowId(file) });
      workflows.push(next);
      notes.push(...C.lockNotes({ source, rule: next }));
    }
    const invariants = Arr.filter(
      before?.invariants ?? [],
      (i) => !Arr.contains(cfg.replace, i.id)
    );
    const kept = new Set(Arr.map(invariants, (i) => i.id));
    const scripts = Arr.filter(
      Arr.dedupe([
        ...Arr.flatMap(before?.invariants ?? [], (i) => {
          const name = scriptName(i);
          return name === undefined ? [] : [name];
        }),
        ...cfg.script,
      ]),
      (name) => !kept.has(`script:${name}`)
    );
    for (const name of scripts) {
      const packageJson = yield* readConfinedFile({
        cwd,
        file: "package.json",
      });
      const locked = yield* C.lockPackageScript({ name, packageJson });
      invariants.push(locked.entry);
    }
    const manifest = yield* R.mapError(
      C.makeContractLockManifest({ workflows, invariants }),
      (e) => e.message
    );
    return { manifest, notes };
  });

export const executeLock = (cfg: LockCliInput) =>
  E.gen(function* () {
    if (cfg.check && cfg.update)
      return yield* usage("Use either --check or --update, not both");
    const cwd = path.resolve(O.getOrElse(cfg.cwd, () => "."));
    const file = O.match(cfg.manifest, {
      onNone: () => path.join(cwd, DEFAULT_LOCK),
      onSome: (given) => path.resolve(given),
    });
    if (cfg.check) return yield* checkLock(cfg, cwd, file);
    if (O.isSome(cfg.baseManifest))
      return yield* usage("--base-manifest requires --check");
    if (!cfg.update && (cfg.replace.length > 0 || O.isSome(cfg.observed)))
      return yield* usage("--replace and --observed require --update");
    const exists = fs.lstatSync(file, { throwIfNoEntry: false }) !== undefined;
    if (!cfg.update && exists)
      return yield* usage(`${file} already exists; use --update or --check`);
    const before = cfg.update
      ? yield* orFail("io")(readManifest(file))
      : undefined;
    const ids = new Set([
      ...Arr.map(before?.workflows ?? [], (w) => w.id),
      ...Arr.flatMap(before?.invariants ?? [], (i) =>
        scriptName(i) === undefined ? [] : [i.id]
      ),
    ]);
    const unknown = Arr.filter(cfg.replace, (id) => !ids.has(id));
    if (unknown.length > 0)
      return yield* usage(
        `--replace names no locked workflow or script: ${Arr.join(unknown, ", ")}`
      );
    const requested =
      cfg.workflows.length > 0 || cfg.update
        ? Arr.map(cfg.workflows, (given) => repoPath(cwd, given))
        : yield* orFail("io")(discover(cwd));
    const given = O.isSome(cfg.observed)
      ? yield* orFail("io")(
          R.mapError(readObserved(cfg.observed.value), ([, message]) => message)
        )
      : [];
    const action = cfg.update ? "update" : "create";
    const built = buildLock(cfg, cwd, before, requested);
    if (R.isFailure(built))
      return yield* finish(
        cfg,
        reportOf(action, file, undefined, [], [built.failure])
      );
    const { manifest, notes } = built.success;
    const observedInvariants = observeAll(cwd, manifest, given);
    const seen = new Set(Arr.map(observedInvariants, (o) => o.id));
    const unseen = Arr.filter(
      manifest.invariants,
      (i) => !seen.has(i.id) && scriptName(i) === undefined
    );
    const { violations } = evaluateLockOnDisk({
      cwd,
      input: {
        manifest,
        observedInvariants,
      },
    });
    const refusals = describe(
      Arr.filter(
        violations,
        (v) =>
          v.code !== "locked-invariant-missing" ||
          !Arr.some(unseen, (i) => i.id === v.target)
      )
    );
    if (refusals.length === 0)
      yield* orFail("io")(writeManifest(file, `${encLock(manifest)}\n`));
    return yield* finish(
      cfg,
      reportOf(
        action,
        file,
        manifest,
        [
          ...notes,
          ...(unseen.length === 0
            ? []
            : [
                `${String(unseen.length)} existing invariants kept without checking them; pass --observed to check them`,
              ]),
        ],
        refusals
      )
    );
  });
