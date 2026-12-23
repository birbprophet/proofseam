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
import { runCli } from "../src/index.ts";
import {
  attributeReceipt,
  axiomsOf,
  selectModules,
} from "./dogfood-receipt.ts";

const ROOT = realpathSync(fileURLToPath(new URL("../../../", import.meta.url)));
const PROFILE_ROOTS = [
  "packages/core/src",
  "packages/cli/src",
  "rust/proofseam-core/src",
  "rust/proofseam-kcheck/src",
  "rust/proofseam-kcheck-core/src",
] as const;
const KERNEL_CLEAN = [
  "proofseam.anchor",
  "proofseam.antitheater",
  "proofseam.arith",
  "proofseam.binding",
  "proofseam.bindingcomp",
  "proofseam.cegis",
  "proofseam.cligate",
  "proofseam.compare",
  "proofseam.controlmatrix",
  "proofseam.ir",
  "proofseam.kcheck.arena",
  "proofseam.kcheck.conformance",
  "proofseam.kcheck.defeq",
  "proofseam.kcheck.inductive",
  "proofseam.kcheck.jsoncodec",
  "proofseam.kcheck.level",
  "proofseam.kcheck.policy",
  "proofseam.kcheck.session",
  "proofseam.kcheck.subst",
  "proofseam.kcheck.whnf",
  "proofseam.kcheck.whnfconformance",
  "proofseam.merkle",
  "proofseam.morphism",
  "proofseam.quorum",
  "proofseam.quorumkcheck",
  "proofseam.ratchet",
  "proofseam.replay",
  "proofseam.rustemit",
  "proofseam.scope",
  "proofseam.sdf",
  "proofseam.specaudit",
  "proofseam.strengthening",
  "proofseam.transcript",
  "proofseam.tsconformance",
  "proofseam.vacuitygate",
  "proofseam.verdictlattice",
  "proofseam.witnesssound",
  "proofseam.zygotepool",
] as const;
const KERNEL_GAPS: ReadonlyMap<string, string> = new Map();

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

const closureBytes = (moduleName: string): number => {
  const seen = new Set<string>();
  const visit = (name: string): number => {
    if (seen.has(name)) return 0;
    seen.add(name);
    const source = readFileSync(
      join(ROOT, "lean", `${Str.replaceAll(".", "/")(name)}.lean`),
      "utf8"
    );
    return Arr.reduce(
      Arr.fromIterable(Str.matchAll(source, /^import (proofseam\.\S+)$/gmu)),
      source.length,
      (total, match) => total + visit(match[1] ?? "")
    );
  };
  return visit(moduleName);
};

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
    const selected = selectModules({
      args: process.argv.slice(2),
      modules: Arr.sortWith(
        KERNEL_CLEAN,
        closureBytes,
        Order.flip(Order.Number)
      ),
    });
    if (Result.isFailure(selected)) return yield* fail(selected.failure);
    const verified = yield* Effect.forEach(
      selected.success,
      (moduleName) =>
        Effect.gen(function* () {
          const cliFlags = ["verify", moduleName, "--json"];
          const r = yield* cli(cliFlags);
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
          const derived = C.deriveReceipt({
            parent: receipt,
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
          return derived.success;
        }),
      { concurrency: 4 }
    );
    return Arr.sortWith(verified, (r) => r.moduleName, Order.String);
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
  const receipts = yield* kernelStage(gitSha.value, gitDirty, lean);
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
  const baselined = Arr.map(
    seam.manifest.entries,
    (e) => `\`${e.file}\` (${Arr.join(e.codes, ", ")})`
  );
  const markdown = Arr.join(
    [
      "### Proofseam Self-Check",
      `Commit: \`${gitSha.value.slice(0, 12)}\`${gitDirty ? " (dirty)" : ""} | Mode: \`${seam.mode}\` | Lean: \`${lean === undefined ? "unpinned" : Str.slice(0, 19)(lean)}\` | Kernel: ${String(receipts.length)}/${String(receipts.length + KERNEL_GAPS.size)} modules, ${String(theorems)} theorems, axioms within ${Arr.join(C.STANDARD_KERNEL_AXIOMS, ", ")}`,
      `Seam scan: ${seam.output} Baselined: ${baselined.length === 0 ? "none" : Arr.join(baselined, ", ")}`,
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
}).pipe(Effect.provide(NodeServices.layer));

await Effect.runPromise(program);
