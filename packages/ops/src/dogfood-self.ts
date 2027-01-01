import {
  appendFileSync,
  lstatSync,
  readdirSync,
  readFileSync,
  realpathSync,
} from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { loadConfig } from "../../cli/src/cli-check.ts";
import { VerifyStepLimit } from "../../cli/src/cli-shared.ts";
import { MINT_BINDINGS } from "../../cli/src/mint-binding.ts";
import { parseSourceSync } from "../../core/src/witness/js-parse.ts";
import { nondeterminismOffsets } from "../../core/src/witness/nondeterminism.ts";
import * as Lake from "./dogfood-lake.ts";
import { attributeReceipt, axiomsOf } from "./dogfood-receipt.ts";
import * as Seal from "./dogfood-seal.ts";
import {
  type DogfoodArgs,
  DogfoodError,
  DogfoodOptions,
  dogfoodStageOps,
  KERNEL_CLEAN,
  KERNEL_GAPS,
  KERNEL_SLOWEST,
  lakeStage,
  parseDogfoodArgs,
  profileStage,
  Receipts,
  ROOT,
  statementStage,
  tempDir,
} from "./dogfood-self-stages.ts";
import { baseFile, git } from "./merge-base.ts";
import { enforceLock } from "./workflow-lock.ts";
import { LOCK_PATH } from "./workflow-observer.ts";

export { type DogfoodArgs, parseDogfoodArgs };

const {
  attributeMints,
  cli,
  closureBytes,
  ensure,
  fail,
  leanBinaryDigest,
  leanModules,
  measureMints,
  orFail,
  runCommand,
} = dogfoodStageOps;

const KERNEL_STEP_LIMIT_MS = 180_000;

const seamScan = (root: string, args: ReadonlyArray<string>) =>
  runCommand({
    command: "bun",
    args: [
      join(ROOT, "packages/cli/src/witness-cli.ts"),
      "analyze",
      "--cwd",
      root,
      ...args,
    ],
    cwd: root,
  });

const seamControl = (root: string, risky: string) =>
  Effect.gen(function* () {
    const source = readFileSync(join(root, risky), "utf8");
    const parsed = parseSourceSync({ filename: risky, source });
    const offsets = nondeterminismOffsets(parsed.program);
    yield* ensure(
      parsed.errors.length === 0 &&
        offsets.length === 1 &&
        Str.startsWith(source, "Date.now()", offsets[0]),
      "quickstart must contain exactly one Date.now() source"
    );
    const control = yield* seamScan(root, ["--include", risky, "--json"]);
    const { scannedFiles, findings } = yield* Schema.decodeEffect(
      Schema.fromJsonString(W.AnalysisReport)
    )(control.stdout);
    yield* ensure(
      control.exitCode === 2 &&
        scannedFiles === 1 &&
        findings.length === 1 &&
        findings[0]?.file === risky &&
        findings[0].code === "PROOFSEAM_NONDETERMINISM",
      `quickstart seam control failed:\n${control.stdout}`
    );
  });

export const seamStage = (root: string) =>
  Effect.gen(function* () {
    const loaded = yield* loadConfig(root, undefined).pipe(
      Effect.mapError((e) =>
        DogfoodError.make({ message: e.message, cause: e })
      )
    );
    if (loaded === undefined) return yield* fail("proofseam.json missing");
    const baseline = "proofseam-baseline.json";
    const witness = loaded.config.witness;
    yield* ensure(
      witness?.baseline === undefined &&
        lstatSync(join(root, baseline), { throwIfNoEntry: false }) ===
          undefined &&
        !Arr.some(
          readdirSync(root),
          (name) => Str.toLowerCase(name) === baseline
        ),
      "repository seam scan must remain baseline-free"
    );
    const risky = "examples/quickstart/src/risky.ts";
    const exclude = witness?.exclude;
    if (
      witness?.include !== undefined ||
      exclude?.length !== 1 ||
      exclude[0] !== risky
    )
      return yield* fail(`repository seam scan must exclude only ${risky}`);
    yield* seamControl(root, risky);
    const { exitCode, stdout } = yield* seamScan(root, [
      "--exclude",
      exclude[0],
    ]);
    const output = Str.trimEnd(stdout);
    yield* ensure(exitCode === 0, `seam scan regressed:\n${output}`);
    yield* ensure(output !== "", "seam scan reported nothing");
    return { mode: loaded.config.mode, output };
  });

const kernelStage = (
  gitSha: C.GitSha,
  gitDirty: boolean,
  lean: C.Sha256Digest | undefined,
  secret: string
) =>
  Effect.gen(function* () {
    const opts = yield* DogfoodOptions;
    const found = Arr.sort(
      leanModules(join(ROOT, "lean", "proofseam")),
      Order.String
    );
    const classified = [...KERNEL_CLEAN, ...KERNEL_GAPS.keys()];
    const drift = [
      ...Arr.filter(found, (m) => !Arr.contains(classified, m)),
      ...Arr.filter(classified, (m) => !Arr.contains(found, m)),
    ];
    yield* ensure(
      drift.length === 0,
      `Lean modules not matching the kernel classification: ${Arr.join(drift, ", ")}`
    );
    const unknown =
      opts.modules === undefined
        ? []
        : Arr.filter(opts.modules, (m) => !Arr.contains(KERNEL_CLEAN, m));
    yield* ensure(
      unknown.length === 0,
      `Unknown Lean modules requested: ${Arr.join(unknown, ", ")}`
    );
    const targets =
      opts.modules === undefined
        ? [...KERNEL_CLEAN]
        : Arr.filter(KERNEL_CLEAN, (m) => Arr.contains(opts.modules ?? [], m));
    const verified = yield* Effect.forEach(
      Arr.sort(
        targets,
        Order.combine(
          Order.mapInput(Order.flip(Order.Boolean), (name: string) =>
            KERNEL_SLOWEST.includes(name)
          ),
          Order.mapInput(Order.flip(Order.Number), closureBytes)
        )
      ),
      (moduleName) =>
        Effect.gen(function* () {
          const cliFlags = ["verify", moduleName, "--json"];
          const [elapsed, r] = yield* cli(cliFlags).pipe(
            Effect.provideService(VerifyStepLimit, KERNEL_STEP_LIMIT_MS),
            Effect.timed
          );
          process.stderr.write(
            `dogfood: verified ${moduleName} in ${Duration.toSeconds(elapsed).toFixed(1)}s with exit ${String(r.exitCode)}\n`
          );
          yield* ensure(r.exitCode === 0, `${moduleName}: ${r.output}`);
          const decoded = yield* Schema.decodeEffect(
            Schema.fromJsonString(Receipts)
          )(r.output);
          const attributed = attributeReceipt({
            moduleName,
            receipts: decoded,
          });
          if (Result.isFailure(attributed))
            return yield* fail(attributed.failure);
          const receipt = attributed.success;
          const unitDigest = yield* Schema.decodeEffect(C.Sha256Digest)(
            receipt.specHash
          );
          const derived = Seal.sealDerived({
            receipt,
            secret,
            patch: {
              provenance: {
                gitSha,
                gitDirty,
                cliFlags,
                unitDigest,
                toolBinaryDigests: lean === undefined ? {} : { lean },
              },
            },
          });
          if (Result.isFailure(derived))
            return yield* fail(`${moduleName}: ${derived.failure}`);
          return {
            receipt: derived.success,
            mints: yield* measureMints(derived.success),
          };
        }),
      { concurrency: 4 }
    );
    const dir = yield* tempDir;
    const receipts = yield* Seal.roundTripReceipts({
      receipts: Arr.sortWith(
        Arr.map(verified, ({ receipt }) => receipt),
        (r) => r.moduleName,
        Order.String
      ),
      secret,
      dir,
    }).pipe(
      Effect.mapError((message) =>
        DogfoodError.make({ message, cause: message })
      )
    );
    return { receipts, measured: Arr.flatMap(verified, ({ mints }) => mints) };
  }).pipe(Effect.scoped);

const program = Effect.gen(function* () {
  const opts = yield* DogfoodOptions;
  const gitSha = Schema.decodeUnknownOption(C.GitSha)(
    git({ root: ROOT, args: ["rev-parse", "HEAD"] })
  );
  if (Option.isNone(gitSha)) return yield* fail("git HEAD unavailable");
  const gitDirty =
    (git({ root: ROOT, args: ["status", "--porcelain"] }) ?? "") !== "";
  const baseLockResult = yield* baseFile({ root: ROOT, file: LOCK_PATH });
  const lockBase = yield* orFail(baseLockResult);
  const lock = yield* enforceLock({
    root: ROOT,
    base: lockBase,
  });
  const lean = leanBinaryDigest();
  const secret = Seal.newReceiptKey();
  const [outside, { receipts, measured }, seam] = yield* Effect.all(
    [
      opts.skipExtras ? Effect.succeed([]) : profileStage,
      kernelStage(gitSha.value, gitDirty, lean, secret),
      opts.skipExtras
        ? Effect.succeed({
            mode: "scoped",
            output: "skipped (scoped shard).",
          })
        : seamStage(ROOT),
    ],
    { concurrency: 3 }
  );
  const statementsFiber = yield* Effect.forkChild(statementStage);
  const mintStage = attributeMints(measured);
  const mints = yield* Lake.mintThenLake({
    mint: mintStage(receipts),
    lake: lakeStage,
  });
  const statements = yield* Fiber.join(statementsFiber);
  const expectedMints =
    opts.modules === undefined
      ? MINT_BINDINGS.length
      : Arr.filter(MINT_BINDINGS, (b) =>
          Arr.contains(opts.modules ?? [], b.moduleName)
        ).length;
  yield* ensure(
    mints.length === expectedMints &&
      (opts.modules !== undefined || mints.length > 0),
    "anti-theater mint coverage is incomplete"
  );
  const theorems = Arr.reduce(receipts, 0, (n, r) => n + r.theoremCount);
  const ledger = W.buildAssuranceLedger({
    status: "assumed",
    obligations: Arr.map(receipts, (r) => {
      const axioms = Arr.dedupe(
        Arr.flatMap(r.claims, (c) => axiomsOf(c.evidence))
      );
      return {
        name: `${r.moduleName} (${String(r.theoremCount)} theorems, receipt ${Str.slice(7, 19)(C.receiptDigest(r))})`,
        provenance: "kernel-certified" as const,
        verdict: Arr.isArrayNonEmpty(axioms)
          ? { kind: "proven-modulo" as const, assumptions: axioms }
          : { kind: "proven-certified" as const },
      };
    }),
    notApplicable: Arr.map(
      outside,
      (d) => `${d.construct} at ${d.file}:${String(d.line)} [${d.profileRow}]`
    ),
  });
  const markdown = Arr.join(
    [
      "### Proofseam Self-Check",
      `Commit: \`${Str.slice(0, 12)(gitSha.value)}\`${gitDirty ? " (dirty)" : ""} | Mode: \`${seam.mode}\` | Lean: \`${lean === undefined ? "unpinned" : Str.slice(0, 19)(lean)}\` | Kernel: ${String(receipts.length)}/${String(receipts.length + KERNEL_GAPS.size)} modules, ${String(theorems)} theorems, axioms within ${Arr.join(C.STANDARD_KERNEL_AXIOMS, ", ")}`,
      `Seam scan: ${seam.output}`,
      `Anti-theater receipts: ${Arr.join(
        Arr.map(
          mints,
          ({ minted: m, ungated }) =>
            `\`${m.target}\` pinned by \`${m.theorem}\` and live in \`${m.entry} ${String(m.seed)}\` (${String(m.receipt.ratio.mutantsKilled)}/${String(m.receipt.ratio.mutantsTotal)} mutants killed, ${String(ungated.length)} other emitters in the module ungated)`
        ),
        "; "
      )}. The remaining ${String(receipts.length - mints.length)} modules have kernel receipts only.`,
      `Statement immutability: ${
        statements.comparedModules === 0
          ? "no changed Lean modules since merge-base"
          : `${String(statements.checkedTheorems)} theorems checked across ${String(statements.comparedModules)} changed Lean modules against merge-base \`${Str.slice(0, 12)(statements.base)}\``
      }${
        statements.retiredModules.length > 0
          ? ` (${String(statements.retiredModules.length)} retired)`
          : ""
      }. Workflow lock: ${String(lock.checkedInvariants.length)} invariants hold.`,
      `Receipts: ${String(receipts.length)} signed with a per-run HMAC key, stored, and read back through \`proofseam cache\`; a foreign key was refused for each. Lake fixture: ${opts.skipExtras ? "skipped (scoped shard)." : `${Arr.join(Lake.LAKE_CASES, ", ")} cases behaved as required.`}`,
      `Kernel gaps (unverified): ${
        KERNEL_GAPS.size === 0
          ? "none"
          : Arr.join(
              Arr.map([...KERNEL_GAPS], ([m, why]) => `\`${m}\` ${why}`),
              "; "
            )
      }`,
      W.renderAssuranceLedger(ledger),
      "",
    ],
    "\n\n"
  );
  process.stdout.write(markdown);
  const summary = yield* Config.option(Config.String("GITHUB_STEP_SUMMARY"));
  if (Option.isSome(summary) && summary.value !== "")
    appendFileSync(summary.value, markdown, "utf8");
});

const isMain = (): boolean => {
  const argv1 = process.argv[1];
  if (argv1 === undefined || argv1 === "") return false;
  try {
    return realpathSync(argv1) === realpathSync(fileURLToPath(import.meta.url));
  } catch {
    return false;
  }
};

if (isMain()) {
  const parsed = parseDogfoodArgs(process.argv.slice(2));
  if (Result.isFailure(parsed)) {
    process.stderr.write(`${parsed.failure}\n`);
    process.exit(1);
  }
  const opts = parsed.success;
  await Effect.runPromise(
    program.pipe(
      Effect.provideService(DogfoodOptions, opts),
      Effect.provide(NodeServices.layer)
    )
  );
}
