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
  readGovernanceFileStatus,
  readObserved,
  readUnlinkedFile,
} from "./contract-gates.ts";

const WORKFLOWS = ".github/workflows";
const DEFAULT_LOCK = ".github/contract-lock.json";
const GOVERNANCE_PREFIX = "governance:";

export const LockReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("lock"),
  action: S.Literals(["create", "update", "check"]),
  ok: S.Boolean,
  manifest: S.String,
  manifestDigest: S.NullOr(C.Sha256Digest),
  workflows: S.Array(S.String),
  invariants: S.Array(S.String),
  governanceFiles: S.optionalKey(S.Array(S.String)),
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
  readonly governance: ReadonlyArray<string>;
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
    R.flatMap(readUnlinkedFile(file), C.decodeContractLockManifestJson),
    (message) => `${file}: ${message}`
  );

const repoPath = (cwd: string, file: string) =>
  Str.replaceAll(path.sep, "/")(path.relative(cwd, path.resolve(cwd, file)));
const workflowId = (file: string) =>
  Str.replace(/\.ya?ml$/u, "")(path.basename(file));

const workflowsDirAbsent = (cwd: string): boolean => {
  const checked = R.try(() => {
    const githubStat = fs.lstatSync(path.join(cwd, ".github"), {
      throwIfNoEntry: false,
    });
    if (githubStat === undefined) return true;
    if (githubStat.isSymbolicLink() || !githubStat.isDirectory()) return false;
    return (
      fs.lstatSync(path.join(cwd, WORKFLOWS), { throwIfNoEntry: false }) ===
      undefined
    );
  });
  return R.isSuccess(checked) && checked.success;
};

const findDuplicates = (
  items: ReadonlyArray<string>
): ReadonlyArray<string> => {
  const seen = new Set<string>();
  const duplicates = new Set<string>();
  for (const item of items) {
    if (seen.has(item)) duplicates.add(item);
    else seen.add(item);
  }
  return [...duplicates].sort();
};

const normalizeGovKey = (raw: string): string =>
  path.posix.normalize(Str.replaceAll(path.sep, "/")(raw));

const discover = (cwd: string): R.Result<ReadonlyArray<string>, string> =>
  R.mapBoth(
    R.try(() =>
      fs.readdirSync(
        Sh.requireUnlinkedPath({
          targetPath: path.join(cwd, WORKFLOWS),
          kind: "directory",
        })
      )
    ),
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
      Sh.requireUnlinkedPath({
        targetPath: path.dirname(file),
        kind: "directory",
      });
      R.getOrThrowWith(
        Sh.inspectUnlinkedPath({
          targetPath: file,
          kind: "file",
          label: "Manifest",
        }),
        (message) => new Error(message)
      );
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
    const name = C.lockedScriptName(invariant);
    if (name === undefined) return [];
    const locked = C.lockPackageScript({ name, packageJson });
    return R.isSuccess(locked) ? [locked.success.observed] : [];
  });
  const own = new Set(
    Arr.flatMap(manifest.invariants, (i) =>
      C.lockedScriptName(i) === undefined ? [] : [i.id]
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
): LockReport => {
  const governanceFiles =
    manifest?.governanceFiles === undefined ||
    manifest.governanceFiles.length === 0
      ? undefined
      : Arr.map(manifest.governanceFiles, (g) => g.path);
  return {
    tool: "proofseam",
    command: "lock",
    action,
    ok: refusals.length === 0,
    manifest: file,
    manifestDigest: manifest?.manifestDigest ?? null,
    workflows: Arr.map(manifest?.workflows ?? [], (w) => w.id),
    invariants: Arr.map(manifest?.invariants ?? [], (i) => i.id),
    ...(governanceFiles === undefined ? {} : { governanceFiles }),
    notes,
    refusals,
  };
};

const checkLock = (cfg: LockCliInput, cwd: string, file: string) =>
  E.gen(function* () {
    if (
      cfg.workflows.length +
        cfg.script.length +
        cfg.governance.length +
        cfg.replace.length >
        0 ||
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

const lockGovernanceFile = (
  cwd: string,
  file: string
): R.Result<C.GovernanceFileLock, string> => {
  const pathCheck = S.decodeResult(C.GovernanceFilePath)(file);
  if (R.isFailure(pathCheck))
    return R.fail(
      `Invalid governance file path '${file}': ${pathCheck.failure.message}`
    );
  const status = readGovernanceFileStatus({ cwd, file: pathCheck.success });
  if (status.status === "present")
    return R.succeed({ path: pathCheck.success, sha256: status.sha256 });
  if (status.status === "missing")
    return R.fail(`Locked governance file missing: ${file}`);
  if (status.status === "symlink-escape")
    return R.fail(
      status.message ??
        `Locked governance file traverses symlink or escapes root: ${file}`
    );
  if (status.status === "oversized")
    return R.fail(
      status.message ?? `Locked governance file exceeds size cap: ${file}`
    );
  return R.fail(status.message ?? `Locked governance file unreadable: ${file}`);
};

const buildLock = (
  cfg: LockCliInput,
  cwd: string,
  destinationFile: string,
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
    const governanceEdit =
      cfg.governance.length > 0 ||
      Arr.some(before?.governanceFiles ?? [], (entry) =>
        Arr.contains(cfg.replace, `${GOVERNANCE_PREFIX}${entry.path}`)
      );
    const workflows: Array<C.WorkflowContractRule> = [];
    for (const rule of before?.workflows ?? []) {
      const replaced = Arr.contains(cfg.replace, rule.id);
      if (rule.pins !== undefined && !replaced) {
        workflows.push(rule);
        continue;
      }
      if (governanceEdit && !replaced && !Arr.contains(requested, rule.path)) {
        notes.push(
          `Skipped unpinned workflow ${rule.id}. Pass ${rule.path} to --update to add its first pins.`
        );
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
      (i) =>
        C.lockedScriptName(i) === undefined || !Arr.contains(cfg.replace, i.id)
    );
    const kept = new Set(Arr.map(invariants, (i) => i.id));
    const taken = Arr.filter(cfg.script, (name) =>
      Arr.some(
        invariants,
        (i) => i.id === `script:${name}` && C.lockedScriptName(i) === undefined
      )
    );
    if (taken.length > 0)
      return yield* R.fail(
        `another invariant already uses the id of script ${Arr.join(taken, ", ")}`
      );
    const scripts = Arr.filter(
      Arr.dedupe([
        ...Arr.flatMap(before?.invariants ?? [], (i) => {
          const name = C.lockedScriptName(i);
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
    const rejectSelfLock = (entryPath: string): R.Result<void, string> => {
      if (path.resolve(cwd, entryPath) === destinationFile) {
        return R.fail(
          `Cannot lock destination manifest as a governance file: ${entryPath}`
        );
      }
      return R.succeed(undefined);
    };
    const governanceEntries: Array<C.GovernanceFileLock> = [];
    const seenGov = new Set<string>();
    for (const entry of before?.governanceFiles ?? []) {
      yield* rejectSelfLock(entry.path);
      const replaced = Arr.contains(
        cfg.replace,
        `${GOVERNANCE_PREFIX}${entry.path}`
      );
      seenGov.add(entry.path);
      if (replaced) {
        governanceEntries.push(yield* lockGovernanceFile(cwd, entry.path));
      } else {
        governanceEntries.push(entry);
      }
    }
    for (const file of cfg.governance) {
      yield* rejectSelfLock(file);
      if (seenGov.has(file)) continue;
      seenGov.add(file);
      governanceEntries.push(yield* lockGovernanceFile(cwd, file));
    }
    const governanceFiles =
      before?.governanceFiles === undefined && governanceEntries.length === 0
        ? undefined
        : governanceEntries;
    const manifest = yield* R.mapError(
      C.makeContractLockManifest({
        workflows,
        invariants,
        ...(governanceFiles === undefined ? {} : { governanceFiles }),
      }),
      (e) => e.message
    );
    return { manifest, notes };
  });

export const executeLock = (cfg: LockCliInput) =>
  E.gen(function* () {
    if (cfg.check && cfg.update)
      return yield* usage("Use either --check or --update, not both");
    const cwd = path.resolve(O.getOrElse(cfg.cwd, () => "."));
    yield* orFail("io")(
      Sh.verifyUnlinkedPath({
        targetPath: cwd,
        kind: "directory",
        label: "Working directory",
      })
    );
    const file = O.match(cfg.manifest, {
      onNone: () => path.join(cwd, DEFAULT_LOCK),
      onSome: (given) => path.resolve(given),
    });
    if (cfg.check) return yield* checkLock(cfg, cwd, file);
    if (O.isSome(cfg.baseManifest))
      return yield* usage("--base-manifest requires --check");
    if (!cfg.update && (cfg.replace.length > 0 || O.isSome(cfg.observed)))
      return yield* usage("--replace and --observed require --update");
    const duplicateGovernance = findDuplicates(
      Arr.map(cfg.governance, normalizeGovKey)
    );
    const overlap = Arr.filter(cfg.governance, (file) =>
      Arr.contains(cfg.replace, `${GOVERNANCE_PREFIX}${file}`)
    );
    if (overlap.length > 0)
      return yield* usage(
        `Duplicate governance path: ${Arr.join(overlap, ", ")}`
      );
    if (duplicateGovernance.length > 0)
      return yield* usage(
        `Duplicate --governance path: ${Arr.join(duplicateGovernance, ", ")}`
      );
    const duplicateReplace = findDuplicates(cfg.replace);
    if (duplicateReplace.length > 0)
      return yield* usage(
        `Duplicate --replace id: ${Arr.join(duplicateReplace, ", ")}`
      );
    yield* orFail("io")(
      Sh.inspectUnlinkedPath({
        targetPath: path.dirname(file),
        kind: "directory",
        label: "Manifest parent",
      })
    );
    const exists = fs.lstatSync(file, { throwIfNoEntry: false }) !== undefined;
    if (!cfg.update && exists)
      return yield* usage(`${file} already exists; use --update or --check`);
    const before = cfg.update
      ? yield* orFail("io")(readManifest(file))
      : undefined;
    const workflowIds = Arr.map(before?.workflows ?? [], (w) => w.id);
    const scriptIds = Arr.flatMap(before?.invariants ?? [], (i) =>
      C.lockedScriptName(i) === undefined ? [] : [i.id]
    );
    const governanceIds = Arr.map(
      before?.governanceFiles ?? [],
      (g) => `${GOVERNANCE_PREFIX}${g.path}`
    );
    const ids = new Set([...workflowIds, ...scriptIds, ...governanceIds]);
    const ambiguous = Arr.dedupe([
      ...Arr.intersection(
        cfg.replace,
        Arr.intersection(workflowIds, scriptIds)
      ),
      ...Arr.intersection(
        cfg.replace,
        Arr.intersection(workflowIds, governanceIds)
      ),
      ...Arr.intersection(
        cfg.replace,
        Arr.intersection(scriptIds, governanceIds)
      ),
    ]);
    if (ambiguous.length > 0)
      return yield* usage(
        `--replace is ambiguous across locked entries: ${Arr.join(ambiguous, ", ")}`
      );
    const unknown = Arr.filter(cfg.replace, (id) => !ids.has(id));
    if (unknown.length > 0)
      return yield* usage(
        `--replace names no locked workflow, script, or governance file: ${Arr.join(unknown, ", ")}`
      );
    let requested: ReadonlyArray<string>;
    if (cfg.workflows.length > 0 || cfg.update) {
      requested = Arr.map(cfg.workflows, (given) => repoPath(cwd, given));
    } else if (cfg.governance.length > 0 && workflowsDirAbsent(cwd)) {
      requested = [];
    } else {
      requested = yield* orFail("io")(discover(cwd));
    }
    const given = O.isSome(cfg.observed)
      ? yield* orFail("io")(
          R.mapError(readObserved(cfg.observed.value), ([, message]) => message)
        )
      : [];
    const action = cfg.update ? "update" : "create";
    const built = buildLock(cfg, cwd, file, before, requested);
    if (R.isFailure(built))
      return yield* finish(
        cfg,
        reportOf(action, file, undefined, [], [built.failure])
      );
    const { manifest, notes } = built.success;
    const observedInvariants = observeAll(cwd, manifest, given);
    const { violations } = evaluateLockOnDisk({
      cwd,
      input: {
        manifest,
        observedInvariants,
      },
    });
    const serialized = `${encLock(manifest)}\n`;
    if (
      Buffer.byteLength(serialized, "utf8") > C.MAX_CONTRACT_LOCK_MANIFEST_BYTES
    )
      return yield* finish(
        cfg,
        reportOf(action, file, manifest, notes, [
          ...describe(violations),
          `ContractLockManifest exceeds maximum size of ${String(C.MAX_CONTRACT_LOCK_MANIFEST_BYTES)} bytes`,
        ])
      );
    const refusals = describe(violations);
    if (refusals.length === 0)
      yield* orFail("io")(writeManifest(file, serialized));
    return yield* finish(
      cfg,
      reportOf(action, file, manifest, notes, refusals)
    );
  });
