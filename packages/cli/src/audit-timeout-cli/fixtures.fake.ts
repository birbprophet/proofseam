import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Deferred from "effect/Deferred";
import * as Effect from "effect/Effect";
import * as ChildProcessSpawner from "effect/process/ChildProcessSpawner";
import * as Sink from "effect/Sink";
import * as Stream from "effect/Stream";

import type { runCheck } from "../cli-check.ts";
import { VerifyStepLimit } from "../cli-shared.ts";
import { putFile } from "../consumer-harness.fake.ts";

export const BAD_AUDIT_TIMEOUTS = [
  "0",
  "-5",
  "1.5",
  "NaN",
  "abc",
  "3600001",
  "01",
] as const;

export const BAD_MCP_TIMEOUTS = [0, -1, 1.5, 3_600_001, "100"] as const;

export const seedRealizeCrates = (dir: string) => {
  putFile(dir)(
    "proofseam.json",
    JSON.stringify({
      version: 1,
      mode: "gate",
      realize: {
        crates: [{ path: "crates/missing_a" }, { path: "crates/valid_b" }],
      },
    })
  );
  putFile(dir)(
    "crates/valid_b/Cargo.toml",
    '[package]\nname = "valid_b"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\n'
  );
  putFile(dir)(
    "crates/valid_b/src/lib.rs",
    "#![no_std]\n#![forbid(unsafe_code)]\n\npub fn add(a: u32, b: u32) -> u32 {\n    a.wrapping_add(b)\n}\n"
  );
};

export const seedTraceAuditFixtures = (dir: string) => {
  putFile(dir)("ref.txt", "ref-content\n");
  putFile(dir)("port.txt", "port-content\n");
  const refDig = C.sha256Digest("ref-content\n");
  const portDig = C.sha256Digest("port-content\n");
  const validReceipt = C.sealTraceDiffReceipt({
    schemaVersion: C.TRACE_DIFF_SCHEMA_VERSION,
    seamId: "seam-ok",
    referenceEntrypoint: "ref.txt",
    referenceDigest: refDig,
    portEntrypoint: "port.txt",
    portDigest: portDig,
    ticksChecked: 1,
    expectedMinTicks: 1,
    tolerance: { mode: "exact" },
    verdict: "equivalent",
    firstDivergence: null,
    minimalPrefix: [],
  });
  putFile(dir)("receipt-ok.json", `${C.encodeTraceJson(validReceipt)}\n`);
  putFile(dir)(
    "manifest.json",
    JSON.stringify({
      schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
      seams: [
        {
          seamId: "seam-ok",
          referenceEntrypoint: "ref.txt",
          portEntrypoint: "port.txt",
          minTicks: 1,
          tolerance: { mode: "exact" },
        },
      ],
    })
  );
  putFile(dir)(
    "receipt-tampered-other.json",
    `${C.encodeTraceJson({ ...validReceipt, seamId: "other" })}\n`
  );
  putFile(dir)(
    "manifest-heavy.json",
    JSON.stringify({
      schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
      seams: Array.from({ length: 20 }, (_, i) => ({
        seamId: i === 0 ? "seam-ok" : `seam-${String(i)}`,
        referenceEntrypoint: "ref.txt",
        portEntrypoint: "port.txt",
        minTicks: 1,
        tolerance: { mode: "exact" },
      })),
    })
  );
};

const makeFakeHandle = (code: number) =>
  ChildProcessSpawner.makeHandle({
    pid: ChildProcessSpawner.ProcessId(1),
    exitCode: Effect.succeed(ChildProcessSpawner.ExitCode(code)),
    exitStatus: Effect.succeed({
      _tag: "Exited" as const,
      code: ChildProcessSpawner.ExitCode(code),
    }),
    isRunning: Effect.succeed(false),
    kill: () => Effect.void,
    stdin: Sink.drain,
    stdout: Stream.empty,
    stderr: Stream.empty,
    all: Stream.empty,
    getInputFd: () => Sink.drain,
    getOutputFd: () => Stream.empty,
    unref: Effect.succeed(Effect.void),
  });

const withFakeElanHome = <X, Err, Env>(
  dir: string,
  use: (fakeLean: string) => Effect.Effect<X, Err, Env>
) =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const fakeElan = path.join(dir, "fake-elan");
      const elanBin = path.join(fakeElan, "bin");
      const ext = process.platform === "win32" ? ".exe" : "";
      fs.mkdirSync(elanBin, { recursive: true });
      const fakeLean = path.join(elanBin, `lean${ext}`);
      const fakeChecker = path.join(elanBin, `leanchecker${ext}`);
      fs.writeFileSync(fakeLean, "#!/bin/sh\nexit 1\n", { mode: 0o755 });
      fs.writeFileSync(fakeChecker, "#!/bin/sh\nexit 1\n", { mode: 0o755 });
      const prevElanHome = process.env.ELAN_HOME;
      process.env.ELAN_HOME = fakeElan;
      return { prevElanHome, fakeLean: fs.realpathSync(fakeLean) };
    }),
    ({ fakeLean }) => use(fakeLean),
    ({ prevElanHome }) =>
      Effect.sync(() => {
        if (prevElanHome === undefined) delete process.env.ELAN_HOME;
        else process.env.ELAN_HOME = prevElanHome;
      })
  );

export const makeLeanSpySpawner = (opts: {
  readonly fakeLean: string;
  readonly observed: Array<number>;
  readonly onLean: "sleep" | "fail";
  readonly observedArgs?: Array<ReadonlyArray<string>>;
}) =>
  ChildProcessSpawner.make((command) =>
    Effect.gen(function* () {
      const isLean =
        command._tag === "StandardCommand" &&
        (command.command === opts.fakeLean ||
          A.contains(command.args, opts.fakeLean));
      if (!isLean) return makeFakeHandle(0);
      const limit = yield* VerifyStepLimit;
      opts.observed.push(limit);
      opts.observedArgs?.push(
        A.filter(command.args, (arg): arg is string => typeof arg === "string")
      );
      if (opts.onLean === "sleep") yield* Effect.sleep("5 seconds");
      return makeFakeHandle(1);
    })
  );

function makeSpyRunCheck(opts: {
  readonly label: string;
  readonly aEntered: Deferred.Deferred<void>;
  readonly releaseA: Deferred.Deferred<void>;
  readonly bDone: Deferred.Deferred<void>;
  readonly observedTimeouts: Map<string, number | undefined>;
}): typeof runCheck {
  return (checkInput) =>
    Effect.gen(function* () {
      if (opts.label === "a") {
        yield* Deferred.succeed(opts.aEntered, undefined);
        yield* Deferred.await(opts.releaseA);
      } else {
        yield* Deferred.await(opts.aEntered);
        yield* Deferred.succeed(opts.bDone, undefined);
      }
      opts.observedTimeouts.set(opts.label, checkInput.auditTimeoutMs);
      return {
        tool: "proofseam" as const,
        command: "check" as const,
        mode: "gate" as const,
        config: null,
        ok: true,
        ran: [],
        skipped: [],
        tiers: [],
      };
    });
}

export const auditTimeoutOps = { withFakeElanHome, makeSpyRunCheck };
