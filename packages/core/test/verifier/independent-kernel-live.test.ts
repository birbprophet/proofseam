import { spawnSync } from "node:child_process";
import {
  accessSync,
  constants,
  mkdirSync,
  mkdtempSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { delimiter, join } from "node:path";

import { NodeServices } from "@effect/platform-node";
import { afterAll, assert, beforeAll, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const DW = process.platform === "darwin";
const LIN = process.platform === "linux";
const REQ_SB =
  DW ||
  (LIN &&
    (process.env.CI === "true" ||
      process.env.PROOFSEAM_REQUIRE_SANDBOX === "1"));
const MODE: V.SandboxMode = REQ_SB ? "strict" : "auto";

const elanHome = process.env.ELAN_HOME ?? join(homedir(), ".elan");
const elanBin = join(elanHome, "bin");
const leanTcBin = join(elanHome, V.KERNEL_PIN.elanBinDir);

const isExec = (path: string): boolean => {
  const st = statSync(path, { throwIfNoEntry: false });
  if (st === undefined || !st.isFile()) return false;
  try {
    accessSync(path, constants.X_OK);
    return true;
  } catch {
    return false;
  }
};

const findBinary = (name: string): string | undefined => {
  const dirs = [
    leanTcBin,
    elanBin,
    ...Str.split(delimiter)(process.env.PATH ?? ""),
  ];
  for (const dir of dirs) {
    if (dir === "") continue;
    const candidate = join(dir, name);
    if (isExec(candidate)) return candidate;
  }
  return undefined;
};

const nanodaBin = findBinary("nanoda_bin");
const conRonBin = findBinary("con-ron");
const conLecheBin = findBinary("con-leche");
const hasLiveQuorum = nanodaBin !== undefined && conRonBin !== undefined;
const hasConLeche = nanodaBin !== undefined && conLecheBin !== undefined;

const OK_SRC = "theorem t : True := trivial\n";
const OK_INTRO_SRC = "theorem t : True := True.intro\n";
const OK_HELPER_SRC =
  "theorem t : True := by\n  have h : True := trivial\n  exact h\n";
const MISMATCH_SRC = "theorem t : 1 = 1 := rfl\n";
const DEF_OK_SRC = "def p : Prop := True\ntheorem t : p := trivial\n";
const DEF_ALT_SRC = "def p : Prop := 1 = 1\ntheorem t : p := rfl\n";
const EM_SRC = "theorem em_ok (P : Prop) : P ∨ ¬ P := Classical.em P\n";
const SORRY_SRC = "theorem bad : False := sorry\n";
const AXIOM_SRC = "axiom bogus : False\ntheorem bad : False := bogus\n";
const VAC_SRC = "theorem v (h : False) : False := h\n";

const req = (mod: string, rel: string): V.VerifyRequest => ({
  moduleName: mod,
  specHash: "unpinned",
  sourcePath: `${rel}.lean`,
});

let fixtureDir = "";
let driverCache: V.LeanDriverCache;
let okExport: Q.LeanExportArtifact;
let okIntroExport: Q.LeanExportArtifact;
let okHelperExport: Q.LeanExportArtifact;
let mismatchExport: Q.LeanExportArtifact;
let defOkExport: Q.LeanExportArtifact;
let defAltExport: Q.LeanExportArtifact;
let emExport: Q.LeanExportArtifact;

const compileAndExport = (
  mod: string,
  rel: string,
  decls: ReadonlyArray<string>
): Q.LeanExportArtifact => {
  const env = {
    ...process.env,
    PATH: `${leanTcBin}${delimiter}${elanBin}${delimiter}${process.env.PATH ?? ""}`,
    LEAN_PATH: fixtureDir,
  };
  const compiled = spawnSync(
    join(leanTcBin, "lean"),
    ["-o", join(fixtureDir, `${rel}.olean`), join(fixtureDir, `${rel}.lean`)],
    { cwd: fixtureDir, env, encoding: "utf8" }
  );
  assert.strictEqual(compiled.status, 0, compiled.stderr);
  const exported = spawnSync(
    join(leanTcBin, "leanexport"),
    [mod, "--", ...decls],
    { cwd: fixtureDir, env, encoding: "utf8" }
  );
  assert.strictEqual(exported.status, 0, exported.stderr);
  const art = {
    payload: exported.stdout,
    expectedDigest: C.sha256Digest(exported.stdout),
  };
  assert.isTrue(Q.validateLeanExportArtifact(art));
  return art;
};

const makeLiveLayer = (
  checkers: ReadonlyArray<V.IndependentKernelChecker>,
  ov: Partial<V.IndependentKernelVerifierConfig> = {}
) =>
  V.makeIndependentKernelVerifierLayer({
    projectDir: fixtureDir,
    workspaceDir: fixtureDir,
    sandboxMode: MODE,
    driverCache,
    checkers,
    ...ov,
  }).pipe(Layer.provide(NodeServices.layer));

const livePair = (
  conKind: "con-ron" | "con-leche",
  conCmd: string
): ReadonlyArray<V.IndependentKernelChecker> => [
  {
    kind: "nanoda",
    kernelId: "nanoda-1",
    kernelFamily: "nanoda",
    command: nanodaBin ?? "",
    tcbLoc: 900,
    jobs: 4,
  },
  {
    kind: conKind,
    kernelId: `${conKind}-1`,
    kernelFamily: conKind,
    command: conCmd,
    tcbLoc: 1200,
    jobs: 4,
  },
];

const runVerify = (
  layer: Layer.Layer<V.VerifierBackend>,
  request: V.VerifyRequest
) =>
  Effect.exit(
    Effect.flatMap(V.VerifierBackend, (b) => b.verifyModule(request)).pipe(
      Effect.provide(layer)
    )
  );

const ok = <A>(exit: Exit.Exit<A, unknown>): A =>
  Exit.isSuccess(exit)
    ? exit.value
    : assert.fail(String(Cause.squash(exit.cause)));

const failCode = (
  exit: Exit.Exit<unknown, unknown>,
  code: V.VerifierDiagnosticCode,
  re?: RegExp
) => {
  if (!Exit.isFailure(exit)) assert.fail("expected failure");
  const err = Cause.squash(exit.cause);
  if (!Schema.is(V.VerifierError)(err)) assert.fail(String(err));
  assert.strictEqual(err.backend, "independent-kernel");
  assert.strictEqual(err.code, code, err.message);
  if (re) assert.match(err.message, re);
};

describe.skipIf(!hasLiveQuorum)(
  "@proofseam/core/verifier live independent-kernel quorum (#20 Layer C)",
  () => {
    beforeAll(() => {
      driverCache = V.makeLeanDriverCache();
      fixtureDir = mkdtempSync(join(tmpdir(), "ps-ik-live-"));
      mkdirSync(join(fixtureDir, "ps"), { recursive: true });
      const files: ReadonlyArray<readonly [string, string]> = [
        ["ok", OK_SRC],
        ["oki", OK_INTRO_SRC],
        ["okh", OK_HELPER_SRC],
        ["mm", MISMATCH_SRC],
        ["defok", DEF_OK_SRC],
        ["defalt", DEF_ALT_SRC],
        ["em", EM_SRC],
        ["sorry", SORRY_SRC],
        ["axiom", AXIOM_SRC],
        ["vac", VAC_SRC],
      ];
      for (const [name, src] of files)
        writeFileSync(join(fixtureDir, "ps", `${name}.lean`), src);
      okExport = compileAndExport("ps.ok", "ps/ok", ["t"]);
      okIntroExport = compileAndExport("ps.oki", "ps/oki", ["t"]);
      okHelperExport = compileAndExport("ps.okh", "ps/okh", ["t"]);
      mismatchExport = compileAndExport("ps.mm", "ps/mm", ["t"]);
      defOkExport = compileAndExport("ps.defok", "ps/defok", ["t"]);
      defAltExport = compileAndExport("ps.defalt", "ps/defalt", ["t"]);
      emExport = compileAndExport("ps.em", "ps/em", ["em_ok"]);
    });

    afterAll(() => {
      driverCache.dispose();
      if (fixtureDir) rmSync(fixtureDir, { recursive: true, force: true });
    });

    it.live(
      "passes strict-sandbox nanoda_bin + con-ron quorum with compareArtifact on True and Classical.em",
      () =>
        Effect.gen(function* () {
          const checkers = livePair("con-ron", conRonBin ?? "");
          const rTrue = ok(
            yield* runVerify(
              makeLiveLayer(checkers, {
                compareArtifact: okExport,
                requireCompare: true,
              }),
              req("ps.ok", "ps/ok")
            )
          );
          assert.strictEqual(rTrue.backend, "independent-kernel");
          assert.strictEqual(rTrue.mode, "strict");
          assert.match(
            rTrue.claims[0]?.evidence ?? "",
            /quorum=proven\(nanoda-1,con-ron-1\); families=nanoda,con-ron; export=sha256:[a-f0-9]{64}; compare=matched\(con-ron-1\)/u
          );

          const rHelper = ok(
            yield* runVerify(
              makeLiveLayer(checkers, {
                compareArtifact: okExport,
                requireCompare: true,
              }),
              req("ps.okh", "ps/okh")
            )
          );
          assert.strictEqual(rHelper.claims[0]?.status, "proven");
          assert.isTrue(
            Q.compareLeanExportStatements({
              actual: okHelperExport,
              expected: okExport,
              requiredClaims: ["t"],
            }).ok
          );

          const rIntro = ok(
            yield* runVerify(
              makeLiveLayer(checkers, {
                compareArtifact: okExport,
                requireCompare: true,
              }),
              req("ps.oki", "ps/oki")
            )
          );
          assert.strictEqual(rIntro.claims[0]?.status, "proven");
          assert.isTrue(
            Q.compareLeanExportStatements({
              actual: okIntroExport,
              expected: okExport,
              requiredClaims: ["t"],
            }).ok
          );
          assert.isTrue(
            Q.compareLeanExportStatements({
              actual: okExport,
              expected: okIntroExport,
              requiredClaims: ["t"],
            }).ok
          );

          const rEm = ok(
            yield* runVerify(
              makeLiveLayer(checkers, {
                compareArtifact: emExport,
                requireCompare: true,
              }),
              req("ps.em", "ps/em")
            )
          );
          assert.strictEqual(rEm.claims[0]?.status, "proven");
          assert.match(
            rEm.claims[0]?.evidence ?? "",
            /compare=matched\(con-ron-1\)/u
          );
        })
    );

    it.live(
      "fails closed on mismatched theorem statements and redefined referenced defs",
      () =>
        Effect.gen(function* () {
          const checkers = livePair("con-ron", conRonBin ?? "");
          failCode(
            yield* runVerify(
              makeLiveLayer(checkers, {
                compareArtifact: mismatchExport,
                requireCompare: true,
              }),
              req("ps.ok", "ps/ok")
            ),
            "spoofing",
            /compare statement mismatch/u
          );
          failCode(
            yield* runVerify(
              makeLiveLayer(checkers, {
                compareArtifact: defAltExport,
                requireCompare: true,
              }),
              req("ps.defok", "ps/defok")
            ),
            "spoofing",
            /compare statement mismatch/u
          );
          const sameDef = Q.compareLeanExportStatements({
            actual: defOkExport,
            expected: defOkExport,
            requiredClaims: ["t"],
          });
          if (!sameDef.ok) assert.fail(sameDef.reason);
          assert.isTrue(Arr.contains(sameDef.compared, "t"));
          assert.isFalse(
            Q.compareLeanExportStatements({
              actual: defOkExport,
              expected: defAltExport,
              requiredClaims: ["t"],
            }).ok
          );
        })
    );

    it.live(
      "fails closed on sorry, custom axiom, and vacuous theorem under strict sandbox",
      () =>
        Effect.gen(function* () {
          const layer = makeLiveLayer(livePair("con-ron", conRonBin ?? ""));
          failCode(
            yield* runVerify(layer, req("ps.sorry", "ps/sorry")),
            "forbidden-syntax"
          );
          failCode(
            yield* runVerify(layer, req("ps.axiom", "ps/axiom")),
            "unexpected-axiom"
          );
          failCode(
            yield* runVerify(layer, req("ps.vac", "ps/vac")),
            "vacuous-theorem"
          );
        })
    );

    it.live.skipIf(!hasConLeche)(
      "passes strict-sandbox nanoda_bin + con-leche quorum with compareArtifact",
      () =>
        Effect.gen(function* () {
          const receipt = ok(
            yield* runVerify(
              makeLiveLayer(livePair("con-leche", conLecheBin ?? ""), {
                compareArtifact: okExport,
                requireCompare: true,
              }),
              req("ps.ok", "ps/ok")
            )
          );
          assert.strictEqual(receipt.backend, "independent-kernel");
          assert.match(
            receipt.claims[0]?.evidence ?? "",
            /quorum=proven\(nanoda-1,con-leche-1\); families=nanoda,con-leche; export=sha256:[a-f0-9]{64}; compare=matched\(con-leche-1\)/u
          );
        })
    );
  }
);
