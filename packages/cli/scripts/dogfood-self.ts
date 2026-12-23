import { spawnSync } from "node:child_process";
import {
  appendFileSync,
  readdirSync,
  readFileSync,
  realpathSync,
} from "node:fs";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { loadConfig } from "../src/cli-check.ts";
import { VerifyGateReport } from "../src/cli-shared.ts";
import { runCli } from "../src/index.ts";

const ROOT = realpathSync(fileURLToPath(new URL("../../../", import.meta.url)));
const PROFILE_ROOTS = [
  "packages/core/src",
  "packages/cli/src",
  "rust/proofseam-core/src",
  "rust/proofseam-kcheck/src",
  "rust/proofseam-kcheck-core/src",
] as const;
const ALLOWED_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);
const KERNEL_CLEAN = [
  "proofseam.arith",
  "proofseam.compare",
  "proofseam.ir",
  "proofseam.kcheck.arena",
  "proofseam.kcheck.defeq",
  "proofseam.kcheck.inductive",
  "proofseam.kcheck.level",
  "proofseam.kcheck.subst",
  "proofseam.kcheck.whnf",
  "proofseam.kcheck.whnfconformance",
  "proofseam.merkle",
  "proofseam.quorumkcheck",
  "proofseam.ratchet",
  "proofseam.rustemit",
  "proofseam.sdf",
  "proofseam.specaudit",
  "proofseam.vacuitygate",
  "proofseam.zygotepool",
] as const;
const ANTI_THEATER_GATES: ReadonlyMap<string, ReadonlyArray<string>> = new Map([
  [
    "proofseam.ir",
    ["--check-emitters", "--anti-theater", "--assay-samples", "10"],
  ],
  [
    "proofseam.arith",
    [
      "--assay",
      "Proofseam.Arith.checkedSub,Proofseam.Arith.checkedMul,Proofseam.Arith.checkedDiv",
      "--anti-theater",
      "--assay-samples",
      "10",
    ],
  ],
]);
const HEAVY_MODULES: ReadonlySet<string> = new Set([
  "proofseam.kcheck.arena",
  ...ANTI_THEATER_GATES.keys(),
]);
const VACUITY = "impossibility theorems rejected by the vacuity gate";
const OLEAN = "olean extension outside the driver model";
const BUILD = "staged build fails in the verifier sandbox";
const KERNEL_GAPS: ReadonlyMap<string, string> = new Map([
  ["proofseam.anchor", VACUITY],
  ["proofseam.antitheater", OLEAN],
  ["proofseam.binding", OLEAN],
  ["proofseam.bindingcomp", OLEAN],
  ["proofseam.cegis", VACUITY],
  ["proofseam.cligate", VACUITY],
  ["proofseam.controlmatrix", OLEAN],
  ["proofseam.kcheck.conformance", BUILD],
  ["proofseam.kcheck.policy", VACUITY],
  ["proofseam.morphism", OLEAN],
  ["proofseam.quorum", OLEAN],
  ["proofseam.replay", VACUITY],
  ["proofseam.scope", OLEAN],
  ["proofseam.strengthening", OLEAN],
  ["proofseam.transcript", BUILD],
  ["proofseam.tsconformance", BUILD],
  ["proofseam.verdictlattice", VACUITY],
  ["proofseam.witnesssound", OLEAN],
]);

class DogfoodError extends Schema.TaggedError<
  DogfoodError,
  { readonly brand: unique symbol }
>()("DogfoodError", {
  message: Schema.String,
  cause: Schema.optionalKey(Schema.Unknown),
}) {}

const fail = (message: string) => Effect.fail(DogfoodError.make({ message }));
const ensure = (ok: boolean, message: string) =>
  ok ? Effect.void : fail(message);

const git = (args: ReadonlyArray<string>) => {
  const r = spawnSync("git", args, { cwd: ROOT, encoding: "utf8" });
  return r.status === 0 ? Str.trim(r.stdout) : undefined;
};

const leanModules = (dir: string): Array<string> =>
  Arr.flatMap(readdirSync(dir, { withFileTypes: true }), (entry) => {
    const full = join(dir, entry.name);
    if (entry.isDirectory()) return leanModules(full);
    if (!entry.isFile() || !Str.endsWith(".lean")(entry.name)) return [];
    return [
      Str.replaceAll(
        "/",
        "."
      )(Str.slice(0, -5)(relative(join(ROOT, "lean"), full))),
    ];
  });

const leanBinaryDigest = () => {
  const r = spawnSync("lean", ["--print-prefix"], {
    cwd: join(ROOT, "lean"),
    encoding: "utf8",
  });
  if (r.status !== 0) return undefined;
  return C.sha256Digest(readFileSync(join(Str.trim(r.stdout), "bin", "lean")));
};

const ProfileScan = Schema.Struct({
  diagnostics: Schema.Array(C.OutsideProfileDiagnostic),
});
const Receipts = Schema.Array(C.VerificationReceipt);

const cli = (args: ReadonlyArray<string>) =>
  runCli(args).pipe(
    Effect.mapError((e) =>
      DogfoodError.make({
        message: `proofseam ${Arr.join(args, " ")}: ${e.message}`,
        cause: e,
      })
    )
  );

const profileStage = Effect.gen(function* () {
  const all: Array<C.OutsideProfileDiagnostic> = [];
  for (const target of PROFILE_ROOTS) {
    const r = yield* cli(["profile", join(ROOT, target), "--json"]);
    yield* ensure(r.exitCode === 0, `profile ${target} exited ${r.exitCode}`);
    const scan = yield* Schema.decodeEffect(Schema.fromJsonString(ProfileScan))(
      r.output
    );
    all.push(...scan.diagnostics);
  }
  const unparsed = Arr.filter(all, (d) =>
    Str.endsWith(".syntax")(d.profileRow)
  );
  yield* ensure(
    unparsed.length === 0,
    `profile parse failures: ${Arr.join(
      Arr.map(unparsed, (d) => `${d.file}:${d.line}`),
      ", "
    )}`
  );
  return Arr.map(all, (d) => ({ ...d, file: relative(ROOT, d.file) }));
});

const seamStage = Effect.gen(function* () {
  const loaded = yield* loadConfig(ROOT, undefined).pipe(
    Effect.mapError((e) => DogfoodError.make({ message: e.message, cause: e }))
  );
  if (loaded === undefined) return yield* fail("proofseam.json missing");
  const baseline = loaded.config.witness?.baseline;
  if (baseline === undefined)
    return yield* fail("proofseam.json declares no witness.baseline");
  const r = yield* W.runCli(["analyze", "--cwd", ROOT]).pipe(
    Effect.mapError((e) => DogfoodError.make({ message: e.message, cause: e }))
  );
  yield* ensure(r.exitCode === 0, `seam scan regressed:\n${r.output}`);
  const manifest = yield* Schema.decodeEffect(
    Schema.fromJsonString(C.BaselineManifest)
  )(readFileSync(join(ROOT, baseline), "utf8"));
  return { mode: loaded.config.mode, manifest, output: r.output };
});

const axiomsOf = (evidence: string) => {
  const m = /axioms: ([^;]+)/u.exec(evidence);
  return m?.[1] === undefined ? [] : Str.split(",")(m[1]);
};

const kernelStage = (
  gitSha: C.GitSha,
  gitDirty: boolean,
  lean: C.Sha256Digest | undefined
) =>
  Effect.gen(function* () {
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
    const unknownGated = Arr.filter(
      [...ANTI_THEATER_GATES.keys()],
      (m) => !Arr.contains(KERNEL_CLEAN, m)
    );
    yield* ensure(
      unknownGated.length === 0 && ANTI_THEATER_GATES.size > 0,
      `Invalid anti-theater gate targets: ${Arr.join(unknownGated, ", ")}`
    );
    const verifyOne = (moduleName: string) =>
      Effect.gen(function* () {
        const gateFlags = ANTI_THEATER_GATES.get(moduleName);
        if (gateFlags !== undefined) {
          const cliFlags = ["verify", moduleName, ...gateFlags, "--json"];
          const r = yield* cli(cliFlags);
          yield* ensure(r.exitCode === 0, `${moduleName}: ${r.output}`);
          const gateReport = yield* Schema.decodeEffect(
            Schema.fromJsonString(VerifyGateReport)
          )(r.output);
          const rechecked = C.acceptAntiTheaterReceipt(gateReport.antiTheater);
          yield* ensure(
            gateReport.ok &&
              gateReport.verdict.accepted &&
              gateReport.verdict.refusals.length === 0 &&
              rechecked.accepted &&
              V.assayGatePassed(gateReport.assay),
            `${moduleName}: anti-theater/Assay gate refused`
          );
          const receipt = yield* Schema.decodeEffect(C.VerificationReceipt)({
            ...gateReport.receipt,
            provenance: {
              gitSha,
              gitDirty,
              cliFlags,
              unitDigest: gateReport.receipt.specHash,
              toolBinaryDigests: lean === undefined ? {} : { lean },
            },
          });
          return { receipt, gateReport };
        }
        const cliFlags = ["verify", moduleName, "--json"];
        const r = yield* cli(cliFlags);
        yield* ensure(r.exitCode === 0, `${moduleName}: ${r.output}`);
        const [receipt] = yield* Schema.decodeEffect(
          Schema.fromJsonString(Receipts)
        )(r.output);
        if (receipt === undefined)
          return yield* fail(`${moduleName}: no receipt`);
        const stamped = yield* Schema.decodeEffect(C.VerificationReceipt)({
          ...receipt,
          provenance: {
            gitSha,
            gitDirty,
            cliFlags,
            unitDigest: receipt.specHash,
            toolBinaryDigests: lean === undefined ? {} : { lean },
          },
        });
        return { receipt: stamped, gateReport: undefined };
      });
    const [light, heavy] = Arr.partition(KERNEL_CLEAN, (m) =>
      HEAVY_MODULES.has(m) ? Result.succeed(m) : Result.fail(m)
    );
    const lightVerified = yield* Effect.forEach(light, verifyOne, {
      concurrency: 2,
    });
    const heavyVerified = yield* Effect.forEach(heavy, verifyOne, {
      concurrency: 1,
    });
    const verified = Arr.sortWith(
      [...heavyVerified, ...lightVerified],
      (v) => v.receipt.moduleName,
      Order.String
    );
    yield* ensure(
      Arr.join(
        Arr.map(verified, (v) => v.receipt.moduleName),
        ","
      ) === Arr.join(Arr.sort(KERNEL_CLEAN, Order.String), ","),
      "Verified modules do not match the kernel-clean set"
    );
    const receipts = Arr.map(verified, (v) => v.receipt);
    const gatedReports = Arr.flatMap(verified, (v) =>
      v.gateReport === undefined ? [] : [v.gateReport]
    );
    yield* ensure(
      gatedReports.length === ANTI_THEATER_GATES.size &&
        gatedReports.length > 0,
      `Expected ${String(ANTI_THEATER_GATES.size)} anti-theater gated modules, got ${String(gatedReports.length)}`
    );
    for (const r of receipts) {
      const open = Arr.filter(r.claims, (c) => c.status !== "proven");
      yield* ensure(
        open.length === 0,
        `${r.moduleName}: unproven claims ${Arr.join(
          Arr.map(open, (c) => c.name),
          ", "
        )}`
      );
      const bad = Arr.filter(
        Arr.flatMap(r.claims, (c) => axiomsOf(c.evidence)),
        (a) => !ALLOWED_AXIOMS.has(a)
      );
      yield* ensure(
        bad.length === 0,
        `${r.moduleName}: prohibited axioms ${Arr.join(Arr.dedupe(bad), ", ")}`
      );
    }
    return { receipts, gatedReports };
  });

const program = Effect.gen(function* () {
  const gitSha = Schema.decodeUnknownOption(C.GitSha)(
    git(["rev-parse", "HEAD"])
  );
  if (Option.isNone(gitSha)) return yield* fail("git HEAD unavailable");
  const gitDirty = (git(["status", "--porcelain"]) ?? "") !== "";
  const outside = yield* profileStage;
  const seam = yield* seamStage;
  const lean = leanBinaryDigest();
  const { receipts, gatedReports } = yield* kernelStage(
    gitSha.value,
    gitDirty,
    lean
  );
  const theorems = Arr.reduce(receipts, 0, (n, r) => n + r.theoremCount);
  const gatedDefs = Arr.reduce(gatedReports, 0, (n, g) => n + g.assay.length);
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
  const baselined = Arr.map(
    seam.manifest.entries,
    (e) => `\`${e.file}\` (${Arr.join(e.codes, ", ")})`
  );
  const markdown = Arr.join(
    [
      "### Proofseam Self-Check",
      `Commit: \`${gitSha.value.slice(0, 12)}\`${gitDirty ? " (dirty)" : ""} | Mode: \`${seam.mode}\` | Lean: \`${lean === undefined ? "unpinned" : Str.slice(0, 19)(lean)}\` | Kernel: ${String(receipts.length)}/${String(receipts.length + KERNEL_GAPS.size)} modules, ${String(theorems)} theorems, axioms within ${Arr.join([...ALLOWED_AXIOMS], ", ")} | Anti-theater/Assay: ${String(gatedReports.length)} modules, ${String(gatedDefs)} defs accepted`,
      `Seam scan: ${seam.output} Baselined: ${baselined.length === 0 ? "none" : Arr.join(baselined, ", ")}`,
      `Kernel gaps (unverified): ${Arr.join(
        Arr.map([...KERNEL_GAPS], ([m, why]) => `\`${m}\` ${why}`),
        "; "
      )}`,
      W.renderAssuranceLedger(ledger),
      "",
    ],
    "\n\n"
  );
  process.stdout.write(markdown);
  const summary = yield* Config.option(Config.String("GITHUB_STEP_SUMMARY"));
  if (Option.isSome(summary) && summary.value !== "")
    appendFileSync(summary.value, markdown, "utf8");
}).pipe(Effect.provide(NodeServices.layer));

await Effect.runPromise(program);
