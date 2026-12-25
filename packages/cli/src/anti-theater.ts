import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import { mintAntiTheaterReceipt } from "@proofseam/core/verifier/anti-theater-mint";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import { attributeMint } from "../scripts/dogfood-mint.ts";
import * as Sh from "./cli-shared.ts";

const refuse = (message: string) => Sh.fail({ code: "config", message });

export const mintEvidence = (i: {
  readonly cwd: string;
  readonly projectDir: string;
  readonly specHash: V.VerifyRequest["specHash"];
  readonly binding: C.AntiTheaterBinding;
}): E.Effect<Sh.AntiTheaterEvidence, Sh.ProofseamCliError, Sh.CliServices> =>
  E.gen(function* () {
    const { binding, cwd, projectDir } = i;
    const { moduleName } = binding;
    const artifactPath = path.join(cwd, binding.artifactPath);
    const present = yield* Sh.regularFile({
      cwd,
      rel: path.normalize(binding.artifactPath),
    });
    if (!present)
      return yield* refuse(
        `${moduleName}: committed artifact not found: ${binding.artifactPath}`
      );
    const { receipt } = yield* Sh.auditModuleStrict({
      config: { projectDir, workspaceDir: projectDir },
      request: {
        moduleName,
        specHash: i.specHash,
        sourcePath: `${T.replaceAll(".", "/")(moduleName)}.lean`,
      },
    }).pipe(E.mapError((e) => refuse(e.message)));
    const specHash = yield* S.decodeEffect(C.Sha256Digest)(
      receipt.specHash
    ).pipe(E.mapError((e) => refuse(e.message)));
    const timeoutMs = yield* Sh.VerifyStepLimit;
    const { minted, verdict } = yield* mintAntiTheaterReceipt({
      ...binding,
      projectDir,
      specHash,
      artifactPath,
      timeoutMs,
    }).pipe(E.mapError((e) => refuse(e.message)));
    if (!verdict.accepted)
      return yield* refuse(
        `${moduleName}: anti-theater refused ${A.join(
          A.map(verdict.refusals, (r) => `${r.check} (${r.reason})`),
          ", "
        )}`
      );
    const committed = yield* E.try({
      try: () => fs.readFileSync(artifactPath),
      catch: (e) => refuse(Sh.causeMsg(e)),
    });
    const attributed = attributeMint({
      binding,
      artifactDigest: C.sha256Digest(committed),
      kernel: [receipt],
      minted,
    });
    return R.isFailure(attributed)
      ? yield* refuse(attributed.failure)
      : { receipt, minted: attributed.success };
  });

export const describeMint = ({ minted: m }: Sh.AntiTheaterEvidence) =>
  `anti-theater ${m.target} pinned by ${m.theorem}, live in ${m.entry} ${String(m.seed)}, ${String(m.receipt.ratio.mutantsKilled)}/${String(m.receipt.ratio.mutantsTotal)} mutants killed`;

export const readBinding = (i: {
  readonly cwd: string;
  readonly file: string;
  readonly moduleName: string;
}) =>
  E.gen(function* () {
    const rel = Sh.insideCwd({ cwd: i.cwd, file: path.resolve(i.cwd, i.file) });
    if (rel === undefined)
      return yield* refuse(`Anti-theater binding escapes --cwd: ${i.file}`);
    const present = yield* Sh.regularFile({ cwd: i.cwd, rel });
    if (!present)
      return yield* refuse(`Anti-theater binding not found: ${i.file}`);
    const raw = yield* E.try({
      try: () => fs.readFileSync(path.join(i.cwd, rel), "utf8"),
      catch: (e) => refuse(Sh.causeMsg(e)),
    });
    const decoded = C.decodeAntiTheaterBindingJson(raw);
    if (R.isFailure(decoded))
      return yield* refuse(
        `Invalid anti-theater binding ${i.file}: ${decoded.failure.message}`
      );
    return decoded.success.moduleName === i.moduleName
      ? decoded.success
      : yield* refuse(
          `Anti-theater binding names ${decoded.success.moduleName}, not ${i.moduleName}`
        );
  });
