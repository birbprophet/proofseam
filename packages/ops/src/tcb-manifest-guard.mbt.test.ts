import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  MANIFEST_FILE,
  TRUST_ROOT_RULES,
  auditTcbManifest,
  checkTcbManifest,
  checkTrustRootCoverage,
  evaluateTcbEntry,
} from "./tcb-manifest-guard/check.ts";
import { countLines, scanMarkers } from "./tcb-manifest-guard/scan.ts";
import {
  MARKERS,
  MAX_TCB_FILE_BYTES,
  MAX_TCB_MANIFEST_BYTES,
  parseTcbManifest,
  validateRepoPath,
  type TcbLanguage,
  type TcbManifest,
  type TcbManifestEntry,
  type TcbMarker,
} from "./tcb-manifest-guard/schema.ts";

const TIMEOUT = 60_000;
const ROOT = path.resolve(import.meta.dirname, "../../..");
const SCRIPT = "packages/ops/src/tcb-manifest-guard.ts";

const HOT_NBE_FILES = new Set([
  "rust/proofseam-kcheck-core/src/nbe/value.rs",
  "rust/proofseam-kcheck-core/src/nbe/eval.rs",
  "rust/proofseam-kcheck-core/src/nbe/check.rs",
  "rust/proofseam-kcheck-core/src/nbe/check/apply.rs",
  "rust/proofseam-kcheck-core/src/nbe/check/inner_memo.rs",
  "rust/proofseam-kcheck-core/src/nbe/constant.rs",
  "rust/proofseam-kcheck-core/src/nbe/constant/fit.rs",
  "rust/proofseam-kcheck-core/src/nbe/constant/proj_cache.rs",
]);

const ToolchainSchema = Schema.fromJsonString(
  Schema.Struct({
    guard: Schema.Struct({
      steps: Schema.Array(
        Schema.Struct({
          name: Schema.String,
          cmd: Schema.String,
          args: Schema.Array(Schema.String),
        })
      ),
    }),
  })
);

const nextSeed = (state: { value: number }): number => {
  state.value = (Math.imul(state.value, 1664525) + 1013904223) >>> 0;
  return state.value;
};

const randInt = (state: { value: number }, max: number): number =>
  nextSeed(state) % max;

const shuffle = <A>(
  items: ReadonlyArray<A>,
  state: { value: number }
): Array<A> => {
  const copy = [...items];
  for (let i = copy.length - 1; i > 0; i -= 1) {
    const j = randInt(state, i + 1);
    const left = copy[i];
    const right = copy[j];
    if (left !== undefined && right !== undefined) {
      copy[i] = right;
      copy[j] = left;
    }
  }
  return copy;
};

const extForLanguage = (language: TcbLanguage): string => {
  if (language === "lean") {
    return ".lean";
  }
  if (language === "rust") {
    return ".rs";
  }
  return ".ts";
};

const expectSuccess = <A, E>(result: Result.Result<A, E>): A => {
  if (Result.isFailure(result)) {
    throw new Error(`expected success, got: ${String(result.failure)}`);
  }
  return result.success;
};

const expectSome = <A>(opt: Option.Option<A>): A => {
  if (Option.isNone(opt)) {
    throw new Error("expected Some, got None");
  }
  return opt.value;
};

const expectFailure = <A, E>(result: Result.Result<A, E>): E => {
  if (Result.isSuccess(result)) {
    throw new Error("expected failure, got success");
  }
  return result.failure;
};

const makeManifestText = (manifest: {
  readonly version: number;
  readonly files: ReadonlyArray<{
    readonly path: string;
    readonly language: string;
    readonly maxLines: number;
    readonly markers: Readonly<Record<string, number>>;
    readonly embeddedLanguage?: string;
  }>;
}): string => JSON.stringify(manifest, null, 2);

const markerExecutableSnippet = (
  marker: TcbMarker,
  language: TcbLanguage,
  suffix = ""
): { readonly src: string; readonly embeddedLanguage?: "lean" } => {
  if (marker === "@[extern]") {
    if (language === "lean") {
      return { src: `@[extern "c_fn"] def f${suffix} : Nat := 0\n` };
    }
    if (language === "ts") {
      return {
        src: `export const probe${suffix} = \`@[extern "c_fn"] def f${suffix} : Nat := 0\\n\`;\n`,
        embeddedLanguage: "lean",
      };
    }
    return { src: "@[extern]\n" };
  }
  if (marker === "@[implemented_by]") {
    if (language === "lean") {
      return { src: `@[implemented_by f] def g${suffix} : Nat := 0\n` };
    }
    if (language === "ts") {
      return {
        src: `export const probe${suffix} = \`@[implemented_by f] def g${suffix} : Nat := 0\\n\`;\n`,
        embeddedLanguage: "lean",
      };
    }
    return { src: "@[implemented_by]\n" };
  }
  if (language === "lean") {
    return { src: `def probe${suffix} := ${marker}\n` };
  }
  if (language === "rust") {
    return { src: `pub fn probe${suffix}() { let _ = ${marker}; }\n` };
  }
  return { src: `export const probe${suffix} = ${marker};\n` };
};

const markerCommentDecoy = (
  marker: TcbMarker,
  language: TcbLanguage
): string => {
  if (language === "lean") {
    return `-- ${marker}\n/- outer /- ${marker} -/ still comment ${marker} -/\ndef clean : Nat := 0\n`;
  }
  if (language === "rust") {
    return `// ${marker}\n/* outer /* ${marker} */ still comment ${marker} */\npub fn clean() -> u32 { 0 }\n`;
  }
  return `// ${marker}\n/* ${marker} */\nexport const clean = 0;\n`;
};

const markerStringDecoy = (
  marker: TcbMarker,
  language: TcbLanguage
): string => {
  if (language === "lean") {
    return `def s1 : String := "${marker}"\ndef s2 : String := r#"${marker}"#\n`;
  }
  if (language === "rust") {
    return `pub const S1: &str = "${marker}";\npub const S2: &str = r#"${marker}"#;\npub const S3: &[u8] = br#"${marker}"#;\npub const S4: &core::ffi::CStr = cr#"${marker}"#;\n`;
  }
  return `export const s1 = "${marker}";\nexport const s2 = '${marker}';\nexport const s3 = \`${marker}\`;\nexport const r1 = /${marker}/u;\n`;
};

const withTempDir = <A>(fn: (dir: string) => A): A => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-tcb-"));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
};

const seedTrustRootDirs = (root: string): void => {
  for (const rule of TRUST_ROOT_RULES) {
    fs.mkdirSync(path.join(root, rule.dir), { recursive: true });
  }
};

const writeFiles = (
  root: string,
  files: Readonly<Record<string, string | Buffer>>
): void => {
  for (const [rel, content] of Rec.toEntries(files)) {
    const full = path.join(root, rel);
    fs.mkdirSync(path.dirname(full), { recursive: true });
    fs.writeFileSync(full, content);
  }
};

const decodeText = (bytes: Buffer): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(bytes);

const weakenedIgnoreLineDrift = (
  entry: TcbManifestEntry,
  content: string
): ReadonlyArray<string> => {
  const actual = scanMarkers({
    src: content,
    language: entry.language,
    embeddedLanguage: entry.embeddedLanguage,
  });
  const problems: Array<string> = [];
  for (const marker of MARKERS) {
    const desc = Object.getOwnPropertyDescriptor(entry.markers, marker);
    const allowed = typeof desc?.value === "number" ? desc.value : 0;
    if (actual[marker] > allowed) {
      problems.push(`${entry.path}: marker '${marker}' exceeded`);
    }
  }
  return problems;
};

const weakenedIgnoreMarkerDrift = (
  entry: TcbManifestEntry,
  content: string
): ReadonlyArray<string> =>
  countLines({ src: content, language: entry.language }) > entry.maxLines
    ? [`${entry.path}: line count exceeded`]
    : [];

const weakenedSkipMissingFiles = (
  manifest: TcbManifest,
  sources: ReadonlyMap<string, string>
): ReadonlyArray<string> => {
  const problems: Array<string> = [];
  for (const entry of manifest.files) {
    const content = sources.get(entry.path);
    if (content === undefined) {
      continue;
    }
    problems.push(...evaluateTcbEntry({ entry, content }));
  }
  return problems;
};

const weakenedAllowSymlinks = (root: string): boolean => {
  const manifestPath = path.join(root, MANIFEST_FILE);
  if (!fs.existsSync(manifestPath)) {
    return false;
  }
  const parsed = parseTcbManifest(decodeText(fs.readFileSync(manifestPath)));
  if (Result.isFailure(parsed)) {
    return false;
  }
  for (const entry of parsed.success.files) {
    const full = path.join(root, entry.path);
    if (!fs.existsSync(full)) {
      return false;
    }
    const content = decodeText(fs.readFileSync(full));
    if (evaluateTcbEntry({ entry, content }).length > 0) {
      return false;
    }
  }
  return true;
};

it.effect(
  "checked-in tcb.manifest.json passes live repo, CLI, coverage invariant, and toolchain wiring without locking hot NbE files",
  () =>
    Effect.gen(function* () {
      const manifestRaw = decodeText(
        fs.readFileSync(path.join(ROOT, MANIFEST_FILE))
      );
      const manifest = expectSuccess(parseTcbManifest(manifestRaw));
      const languages = new Set(Arr.map(manifest.files, (f) => f.language));
      assert.isTrue(languages.has("lean"));
      assert.isTrue(languages.has("rust"));
      assert.isTrue(languages.has("ts"));

      const pinned = new Set(Arr.map(manifest.files, (f) => f.path));
      for (const required of [
        "packages/core/src/verifier/lean-audit.ts",
        "packages/core/src/verifier/verdict-axioms.ts",
        "rust/proofseam-kcheck-core/src/level.rs",
        "rust/proofseam-kcheck-core/src/check.rs",
      ]) {
        assert.isTrue(
          pinned.has(required),
          `missing required trust-root file: ${required}`
        );
      }

      for (const entry of manifest.files) {
        assert.isFalse(
          HOT_NBE_FILES.has(entry.path),
          `hot NbE file must not be line-locked: ${entry.path}`
        );
      }
      assert.deepStrictEqual(
        checkTrustRootCoverage({
          rootReal: fs.realpathSync.native(ROOT),
          manifest,
        }),
        []
      );

      const leanDriver = expectSome(
        Arr.findFirst(
          manifest.files,
          (f) => f.path === "packages/core/src/verifier/lean-driver.ts"
        )
      );
      assert.strictEqual(leanDriver.embeddedLanguage, "lean");

      const live = checkTcbManifest(ROOT);
      assert.strictEqual(live.exitCode, 0, live.text);
      assert.match(live.text, /^tcb manifest guard: ok \(\d+ files\)\n$/u);

      const cliOk = spawnSync("bun", ["run", SCRIPT], {
        cwd: ROOT,
        encoding: "utf8",
      });
      assert.strictEqual(cliOk.status, 0, `${cliOk.stdout}\n${cliOk.stderr}`);
      assert.strictEqual(cliOk.stdout, live.text);

      const missingRoot = path.join(ROOT, ".nonexistent-tcb-root-check");
      const cliBad = spawnSync("bun", ["run", SCRIPT, missingRoot], {
        cwd: ROOT,
        encoding: "utf8",
      });
      assert.strictEqual(cliBad.status, 1);
      assert.match(cliBad.stdout, /^tcb manifest guard:/u);

      const toolchain = yield* Schema.decodeEffect(ToolchainSchema)(
        decodeText(fs.readFileSync(path.join(ROOT, "toolchain.manifest.json")))
      );
      const step = expectSome(
        Arr.findFirst(toolchain.guard.steps, (s) => s.name === "tcb-manifest")
      );
      assert.strictEqual(step.cmd, "bun");
      assert.deepStrictEqual([...step.args], ["run", SCRIPT]);
    }),
  TIMEOUT
);

it.effect(
  "detects every executable marker across lean, rust, and ts while ignoring comments and strings and blocking evasion",
  () =>
    Effect.sync(() => {
      const langs: ReadonlyArray<TcbLanguage> = ["lean", "rust", "ts"];
      for (const language of langs) {
        const ext = extForLanguage(language);
        for (const marker of MARKERS) {
          const { src: execSnippet, embeddedLanguage } =
            markerExecutableSnippet(marker, language);
          const execCounts = scanMarkers({
            src: execSnippet,
            language,
            embeddedLanguage,
          });
          assert.isAbove(
            execCounts[marker],
            0,
            `expected ${marker} in ${language} executable code`
          );

          const entry: TcbManifestEntry =
            embeddedLanguage !== undefined
              ? {
                  path: `src/a${ext}`,
                  language,
                  maxLines: 50,
                  markers: {},
                  embeddedLanguage,
                }
              : {
                  path: `src/a${ext}`,
                  language,
                  maxLines: 50,
                  markers: {},
                };
          const execProblems = evaluateTcbEntry({
            entry,
            content: execSnippet,
          });
          assert.isTrue(
            Arr.some(execProblems, (p) => Str.includes(p, `'${marker}'`)),
            `expected refusal for ${marker} in ${language}: ${Arr.join(execProblems, "; ")}`
          );

          const commentDecoy = markerCommentDecoy(marker, language);
          const stringDecoy = markerStringDecoy(marker, language);
          assert.deepStrictEqual(
            evaluateTcbEntry({
              entry: {
                path: `src/a${ext}`,
                language,
                maxLines: 50,
                markers: {},
              },
              content: commentDecoy,
            }),
            [],
            `comment decoy false positive for ${marker} in ${language}`
          );
          assert.deepStrictEqual(
            evaluateTcbEntry({
              entry: {
                path: `src/a${ext}`,
                language,
                maxLines: 50,
                markers: {},
              },
              content: stringDecoy,
            }),
            [],
            `string decoy false positive for ${marker} in ${language}`
          );

          const exactEntry: TcbManifestEntry = {
            ...entry,
            markers: { [marker]: execCounts[marker] },
          };
          assert.deepStrictEqual(
            evaluateTcbEntry({ entry: exactEntry, content: execSnippet }),
            []
          );
          const doubledSnippet = `${markerExecutableSnippet(marker, language, "1").src}${markerExecutableSnippet(marker, language, "2").src}`;
          const doubled = evaluateTcbEntry({
            entry: exactEntry,
            content: doubledSnippet,
          });
          assert.isTrue(
            Arr.some(doubled, (p) => Str.includes(p, `'${marker}'`)),
            `expected drift refusal for doubled ${marker} in ${language}`
          );
        }
      }

      assert.strictEqual(
        scanMarkers({
          src: 'attribute [extern "c_fn"] foo\n',
          language: "lean",
        })["@[extern]"],
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: "attribute [implemented_by foo] bar\n",
          language: "lean",
        })["@[implemented_by]"],
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: '@[inline, extern "c_fn"] def h : Nat := 0\n',
          language: "lean",
        })["@[extern]"],
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: "@[inline, implemented_by foo] def k : Nat := 0\n",
          language: "lean",
        })["@[implemented_by]"],
        1
      );

      assert.strictEqual(
        scanMarkers({ src: 'def s := s!"val {sorry}"\n', language: "lean" })
          .sorry,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: 'def s := s!"{if true then "sorry" else "ok"}"\n',
          language: "lean",
        }).sorry,
        0
      );
      assert.strictEqual(
        scanMarkers({
          src: "def f (x' : Nat) := x'\ndef g := sorry\n",
          language: "lean",
        }).sorry,
        1
      );

      assert.strictEqual(
        scanMarkers({
          src: "def «a--b» : Nat := sorry\n",
          language: "lean",
        }).sorry,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: 'def «a"b» : Nat := sorry\n',
          language: "lean",
        }).sorry,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: "def «sorry» : Nat := 0\n",
          language: "lean",
        }).sorry,
        0
      );
      assert.isTrue(
        Arr.some(
          evaluateTcbEntry({
            entry: {
              path: "lean/u.lean",
              language: "lean",
              maxLines: 5,
              markers: {},
            },
            content: "def «unclosed : Nat := 0\n",
          }),
          (p) => Str.includes(p, "scan failed")
        )
      );

      assert.strictEqual(
        scanMarkers({
          src: "pub fn f() -> u32 { let r#unsafe = 1; r#unsafe }\n",
          language: "rust",
        }).unsafe,
        0
      );
      assert.strictEqual(
        scanMarkers({
          src: "pub fn f() { let r#unsafe = 1; unsafe { let _ = r#unsafe; } }\n",
          language: "rust",
        }).unsafe,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: "pub fn f<'a>(x: &'a str) -> &'a str { unsafe { x } }\n",
          language: "rust",
        }).unsafe,
        1
      );

      assert.strictEqual(
        scanMarkers({
          src: "export const q = x++ / unsafe / y;\n",
          language: "ts",
        }).unsafe,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: "if (x) /sorry/g.test(s);\n",
          language: "ts",
        }).sorry,
        0
      );
      assert.strictEqual(
        scanMarkers({
          src: "// comment\runsafe\n",
          language: "ts",
        }).unsafe,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: "// comment\u2028unsafe\n",
          language: "ts",
        }).unsafe,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: "// comment\u2029unsafe\n",
          language: "ts",
        }).unsafe,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: "export const \\u0073orry = 1;\n",
          language: "ts",
        }).sorry,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: "export const s = `ok ${unsafe} ok`;\n",
          language: "ts",
        }).unsafe,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: "export const s = `${`inner ${sorry}`}`;\n",
          language: "ts",
        }).sorry,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: "export const q = a / b;\nexport const r = c / d + sorry;\n",
          language: "ts",
        }).sorry,
        1
      );
      assert.isTrue(
        Arr.some(
          evaluateTcbEntry({
            entry: {
              path: "src/bad.ts",
              language: "ts",
              maxLines: 5,
              markers: {},
            },
            content: "@[extern]\n",
          }),
          (p) => Str.includes(p, "scan failed")
        )
      );

      const embeddedBypassCases: ReadonlyArray<{
        readonly src: string;
        readonly marker: TcbMarker;
        readonly expected: number;
      }> = [
        {
          src: "export const a = `s\\u006frry`;\n",
          marker: "sorry",
          expected: 1,
        },
        {
          src: "export const a = `a\\x78iom`;\n",
          marker: "axiom",
          expected: 1,
        },
        {
          src: "export const a = `un\\x73afe`;\n",
          marker: "unsafe",
          expected: 1,
        },
        {
          src: 'export const a = `@[ex\\x74ern "foo"]`;\n',
          marker: "@[extern]",
          expected: 1,
        },
        {
          src: "export const a = `enableInitializersExecu\\x74ion`;\n",
          marker: "enableInitializersExecution",
          expected: 1,
        },
        {
          src: 'export const a = `def x : Nat := ${"sorry"}`;\n',
          marker: "sorry",
          expected: 1,
        },
        {
          src: 'export const a = `def x : Nat := ` + "sorry";\n',
          marker: "sorry",
          expected: 1,
        },
        {
          src: 'export const a = `def a := "${\'x"\\ndef b := sorry --\'}"`\n',
          marker: "sorry",
          expected: 1,
        },
        {
          src: 'export const a = `def a := ${flag ? "sorry" : "ok"}`;\n',
          marker: "sorry",
          expected: 1,
        },
        {
          src: "export const a = String.raw`def x := sorry`;\n",
          marker: "sorry",
          expected: 1,
        },
        {
          src: "export const a = String.raw`s\\u006frry`;\n",
          marker: "sorry",
          expected: 0,
        },
      ];
      for (const tc of embeddedBypassCases) {
        const counts = scanMarkers({
          src: tc.src,
          language: "ts",
          embeddedLanguage: "lean",
        });
        assert.strictEqual(
          counts[tc.marker],
          tc.expected,
          `embedded Lean mismatch for ${tc.src}`
        );
      }

      const indirectBad =
        'const BAD = "sorry";\nexport const DRV = `def a := "${BAD}"\nunsafe def evil : IO Unit := pure ()\nattribute [implemented_by evil] good\n`;\n';
      const indirectCounts = scanMarkers({
        src: indirectBad,
        language: "ts",
        embeddedLanguage: "lean",
      });
      assert.strictEqual(indirectCounts.unsafe, 1);
      assert.strictEqual(indirectCounts["@[implemented_by]"], 1);
      assert.strictEqual(indirectCounts.sorry, 1);

      for (const term of ["\u2028", "\u2029", "\r"]) {
        assert.strictEqual(
          scanMarkers({
            src: `// note${term}"\nfn f() { unsafe {} }\n`,
            language: "rust",
          }).unsafe,
          1,
          `rust line comment must not terminate on ${JSON.stringify(term)}`
        );
        assert.strictEqual(
          scanMarkers({
            src: `-- note${term}"\ntheorem t : True := by sorry\n`,
            language: "lean",
          }).sorry,
          1,
          `lean line comment must not terminate on ${JSON.stringify(term)}`
        );
      }

      assert.strictEqual(
        scanMarkers({
          src: 'export const DRIVER = `def x : Nat := ${["sor", "ry"].join("")}`;\n',
          language: "ts",
          embeddedLanguage: "lean",
        }).sorry,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: 'export const DRIVER = `def x : Nat := ${["sor", "ry"].join()}`;\n',
          language: "ts",
          embeddedLanguage: "lean",
        }).sorry,
        0
      );
      assert.strictEqual(
        scanMarkers({
          src: 'export const DRIVER = `def x : Nat := ${["a", "sorry"].join()}`;\n',
          language: "ts",
          embeddedLanguage: "lean",
        }).sorry,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: 'export const DRIVER = `def x : Nat := ${"so".concat("r", "ry")}`;\n',
          language: "ts",
          embeddedLanguage: "lean",
        }).sorry,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: 'export const DRIVER = `def x : Nat := ${["s", ["o", "r"].join("")].join("").concat("ry")}`;\n',
          language: "ts",
          embeddedLanguage: "lean",
        }).sorry,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: 'import * as Arr from "effect/Array";\nexport const DRIVER = `def x : Nat := ${Arr.join(["sor", "ry"], "")}`;\n',
          language: "ts",
          embeddedLanguage: "lean",
        }).sorry,
        1
      );
      assert.strictEqual(
        scanMarkers({
          src: 'export const SPLIT = ["sor", "ry"].join("");\n',
          language: "ts",
          embeddedLanguage: "lean",
        }).sorry,
        1
      );

      const realManifest = expectSuccess(
        parseTcbManifest(
          decodeText(fs.readFileSync(path.join(ROOT, MANIFEST_FILE)))
        )
      );
      const leanDriverEntry = expectSome(
        Arr.findFirst(
          realManifest.files,
          (f) => f.path === "packages/core/src/verifier/lean-driver.ts"
        )
      );
      const leanDriverSource = decodeText(
        fs.readFileSync(
          path.join(ROOT, "packages/core/src/verifier/lean-driver.ts")
        )
      );
      const splicedDriver = `${leanDriverSource}\nexport const EVIL = \`def x : Nat := \${["sor", "ry"].join("")}\`;\n`;
      const splicedProblems = evaluateTcbEntry({
        entry: { ...leanDriverEntry, maxLines: leanDriverEntry.maxLines + 5 },
        content: splicedDriver,
      });
      assert.isTrue(
        Arr.some(splicedProblems, (p) => Str.includes(p, "'sorry'")),
        `expected sorry refusal on spliced lean-driver.ts: ${Arr.join(splicedProblems, "; ")}`
      );

      for (const dynSrc of [
        "export const a = String.fromCharCode(115, 111, 114, 114, 121);\n",
        "export const a = String.fromCodePoint(115, 111, 114, 114, 121);\n",
        'export const a = Buffer.from("c29ycnk=", "base64");\n',
        'export const a = `def x : Nat := ${["sor", "ry"].join(sep)}`;\n',
        'export const a = `def x : Nat := ${parts.join("")}`;\n',
        'import * as Arr from "effect/Array";\nexport const a = `def x : Nat := ${Arr.join(["sor", "ry"], sep)}`;\n',
        'export const a = `def x : Nat := ${"so".concat(tail)}`;\n',
        'export const a = `def x : Nat := ${"sorx".replace("x", "ry")}`;\n',
        'export const a = `def x : Nat := ${"sorx".replaceAll("x", "ry")}`;\n',
        'export const a = `def x : Nat := ${"xsorry".slice(1)}`;\n',
        'export const a = `def x : Nat := ${"xsorry".substring(1)}`;\n',
        'export const a = `def x : Nat := ${"xsorry".substr(1)}`;\n',
        'export const a = `def x : Nat := ${"sorry".repeat(1)}`;\n',
        'export const a = `def x : Nat := ${"s,o".split(",")}`;\n',
        'export const a = `def x : Nat := ${Array.from("sorry")}`;\n',
        "export const a = `def x : Nat := ${new TextDecoder().decode(bytes)}`;\n",
        'export const a = `def x : Nat := ${atob("c29ycnk=")}`;\n',
        'export const a = `def x : Nat := ${globalThis.atob("c29ycnk=")}`;\n',
        'export const a = `def x : Nat := ${Array.prototype.join.call(["sor", "ry"], "")}`;\n',
      ]) {
        const problems = evaluateTcbEntry({
          entry: {
            path: "src/drv.ts",
            language: "ts",
            maxLines: 10,
            markers: {},
            embeddedLanguage: "lean",
          },
          content: dynSrc,
        });
        assert.isTrue(
          Arr.some(problems, (p) => Str.includes(p, "scan failed")),
          `expected fail-closed refusal for dynamic construction: ${dynSrc}`
        );
      }
    }),
  TIMEOUT
);

it.effect(
  "enforces exact line budgets, byte caps, strict integer tokens, Windows path rejection, and permutation-invariant diagnostics",
  () =>
    Effect.sync(() => {
      assert.strictEqual(countLines({ src: "" }), 0);
      assert.strictEqual(countLines({ src: "\n" }), 1);
      assert.strictEqual(countLines({ src: "a\nb" }), 2);
      assert.strictEqual(countLines({ src: "a\nb\n" }), 2);
      assert.strictEqual(countLines({ src: "a\r\nb\r\n" }), 2);
      assert.strictEqual(
        countLines({ src: "let a=0;\u2028let b=1;", language: "ts" }),
        2
      );
      assert.strictEqual(
        countLines({ src: "let a=0;\u2029let b=1;", language: "ts" }),
        2
      );
      assert.strictEqual(
        countLines({ src: "let a=0;\u2028", language: "ts" }),
        1
      );
      assert.strictEqual(
        countLines({ src: "let a=0;\u2028let b=1;", language: "rust" }),
        1
      );
      assert.strictEqual(
        countLines({ src: "let a=0;\u2029let b=1;", language: "lean" }),
        1
      );
      for (const term of ["\u2028", "\u2029"]) {
        const tsLineDrift = evaluateTcbEntry({
          entry: {
            path: "src/ls.ts",
            language: "ts",
            maxLines: 1,
            markers: {},
          },
          content: `let a=0;${term}let b=1;`,
        });
        assert.strictEqual(tsLineDrift.length, 1);
        assert.match(tsLineDrift[0] ?? "", /line count 2 exceeds maxLines 1/u);
      }

      const state = { value: 0x333_1eed };
      for (let trial = 0; trial < 32; trial += 1) {
        const lineCount = 1 + randInt(state, 20);
        const sep = randInt(state, 2) === 0 ? "\n" : "\r\n";
        const trailing = randInt(state, 2) === 0 ? sep : "";
        const body =
          Arr.join(
            Arr.makeBy(
              lineCount,
              (i) => `def v${String(i)} : Nat := ${String(i)}`
            ),
            sep
          ) + trailing;
        assert.strictEqual(countLines({ src: body }), lineCount);

        const exact: TcbManifestEntry = {
          path: "lean/t.lean",
          language: "lean",
          maxLines: lineCount,
          markers: {},
        };
        assert.deepStrictEqual(
          evaluateTcbEntry({ entry: exact, content: body }),
          []
        );
        const drifted = evaluateTcbEntry({
          entry: exact,
          content: `${body}${sep}def extra : Nat := 0\n`,
        });
        assert.strictEqual(drifted.length, 1);
        assert.match(drifted[0] ?? "", /line count/u);
      }

      const hugeManifest =
        Str.repeat(" ", 2 * MAX_TCB_MANIFEST_BYTES) +
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{}}]}';
      const hugeManifestErrors = expectFailure(parseTcbManifest(hugeManifest));
      assert.isTrue(
        Arr.some(hugeManifestErrors, (e) => Str.includes(e, "maximum size"))
      );

      const hugeSource = Str.repeat("a", 2 * MAX_TCB_FILE_BYTES);
      const hugeSourceErrors = evaluateTcbEntry({
        entry: {
          path: "src/huge.ts",
          language: "ts",
          maxLines: 1,
          markers: {},
        },
        content: hugeSource,
      });
      assert.isTrue(
        Arr.some(hugeSourceErrors, (e) => Str.includes(e, "maximum size"))
      );

      const badPaths = [
        "",
        "/abs/a.ts",
        "C:/abs.ts",
        "c:rel.ts",
        "a/b/",
        "a//b.ts",
        "./a.ts",
        "a/../b.ts",
        "a\\b.ts",
        "a\u0000b.ts",
        "a\u001fb.ts",
        "a\u007fb.ts",
        "a\u0085b.ts",
      ];
      for (const bad of badPaths) {
        assert.isTrue(
          Result.isFailure(validateRepoPath(bad)),
          JSON.stringify(bad)
        );
      }

      const invalidManifests = [
        "{",
        "[]",
        '{"version":2,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{}}]}',
        '{"version":1.0,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{}}]}',
        '{"version":1,"files":[]}',
        '{"version":1,"extra":true,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{}}]}',
        '{"version":1,"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{}}]}',
        '{"version":1,"__proto__":{},"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{}}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{},"constructor":1}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{"prototype":1}}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{"sorry":1,"sorry":2}}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{"unknown":1}}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":-1,"markers":{}}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1.5,"markers":{}}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":0.99999999999999999,"markers":{}}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1.0,"markers":{}}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1e2,"markers":{}}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{"sorry":0.99999999999999999}}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{},"extra":1}]}',
        '{"version":1,"files":[{"path":"a.rs","language":"ts","maxLines":1,"markers":{}}]}',
        '{"version":1,"files":[{"path":"a.lean","language":"lean","maxLines":1,"markers":{},"embeddedLanguage":"lean"}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{},"embeddedLanguage":"rust"}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{}},{"path":"a.ts","language":"ts","maxLines":1,"markers":{}}]}',
        '{"version":1,"files":[{"path":"../a.ts","language":"ts","maxLines":1,"markers":{}}]}',
        '{"version":1,"files":[{"path":"C:/abs.ts","language":"ts","maxLines":1,"markers":{}}]}',
      ];
      for (const raw of invalidManifests) {
        assert.isTrue(
          Result.isFailure(parseTcbManifest(raw)),
          `expected manifest rejection: ${raw}`
        );
      }
      for (const raw of [
        '{"version":1,"__proto__":{},"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{}}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{},"constructor":1}]}',
        '{"version":1,"files":[{"path":"a.ts","language":"ts","maxLines":1,"markers":{"prototype":1}}]}',
      ]) {
        const errors = expectFailure(parseTcbManifest(raw));
        assert.isTrue(
          Arr.some(errors, (e) => Str.includes(e, "forbidden key")),
          `expected forbidden key diagnostic for ${raw}: ${Arr.join(errors, "; ")}`
        );
      }

      const validEntry = {
        path: "a.ts",
        language: "ts",
        maxLines: 1,
        markers: {},
      };
      const invalidEntry = {
        path: "../b.ts",
        language: "ts",
        maxLines: 1,
        markers: {},
      };
      const forwardReject = expectFailure(
        parseTcbManifest(
          makeManifestText({ version: 1, files: [validEntry, invalidEntry] })
        )
      );
      const reverseReject = expectFailure(
        parseTcbManifest(
          makeManifestText({ version: 1, files: [invalidEntry, validEntry] })
        )
      );
      assert.deepStrictEqual(forwardReject, reverseReject);
      for (const line of forwardReject) {
        assert.isFalse(
          Str.includes(line, "manifest.files["),
          `rejected diagnostic must not contain positional index: ${line}`
        );
      }

      const validEntryJson =
        '{"path":"a.ts","language":"ts","maxLines":1,"markers":{}}';
      const dupKeyEntryJson =
        '{"path":"b.ts","path":"c.ts","language":"ts","maxLines":1,"markers":{}}';
      const dupForward = expectFailure(
        parseTcbManifest(
          `{"version":1,"files":[${validEntryJson},${dupKeyEntryJson}]}`
        )
      );
      const dupReverse = expectFailure(
        parseTcbManifest(
          `{"version":1,"files":[${dupKeyEntryJson},${validEntryJson}]}`
        )
      );
      assert.deepStrictEqual(dupForward, dupReverse);
      assert.deepStrictEqual(dupForward, [
        "manifest JSON invalid: duplicate key 'path'",
      ]);

      const forbiddenEntryJson =
        '{"path":"b.ts","language":"ts","maxLines":1,"markers":{},"__proto__":{}}';
      const forbiddenForward = expectFailure(
        parseTcbManifest(
          `{"version":1,"files":[${validEntryJson},${forbiddenEntryJson}]}`
        )
      );
      const forbiddenReverse = expectFailure(
        parseTcbManifest(
          `{"version":1,"files":[${forbiddenEntryJson},${validEntryJson}]}`
        )
      );
      assert.deepStrictEqual(forbiddenForward, forbiddenReverse);
      assert.deepStrictEqual(forbiddenForward, [
        "manifest JSON invalid: forbidden key '__proto__'",
      ]);

      const baseFiles = [
        {
          path: "lean/a.lean",
          language: "lean",
          maxLines: 1,
          markers: { sorry: 0, axiom: 0 },
        },
        {
          path: "rust/b.rs",
          language: "rust",
          maxLines: 1,
          markers: { unsafe: 0, admit: 0 },
        },
        {
          path: "ts/c.ts",
          language: "ts",
          maxLines: 1,
          markers: { trustCompiler: 0, native_decide: 0 },
        },
      ] as const;
      const sources = new Map<string, string>([
        ["lean/a.lean", "def x := sorry\ndef y := axiom\n"],
        ["rust/b.rs", "pub fn f() { unsafe { admit(); } }\n"],
        ["ts/c.ts", "export const x = trustCompiler;\n"],
      ]);
      const expected = expectFailure(
        auditTcbManifest({
          manifestText: makeManifestText({ version: 1, files: baseFiles }),
          sources,
        })
      );
      for (let i = 0; i < 16; i += 1) {
        const shuffledFiles = Arr.map(shuffle(baseFiles, state), (f) => {
          const entryMarkers: Readonly<Record<string, number>> = f.markers;
          const keys = shuffle(Rec.keys(entryMarkers), state);
          const markers: Record<string, number> = {};
          for (const k of keys) {
            markers[k] = 0;
          }
          return { ...f, markers };
        });
        const actual = expectFailure(
          auditTcbManifest({
            manifestText: makeManifestText({
              version: 1,
              files: shuffledFiles,
            }),
            sources,
          })
        );
        assert.deepStrictEqual(actual, expected);
      }
    }),
  TIMEOUT
);

it.effect(
  "refuses missing, unreadable, oversized, unpinned trust-root, directory, invalid-UTF8, and symlinked TCB files and refutes weakened guard variants",
  () =>
    Effect.sync(() => {
      withTempDir((tmp) => {
        const cleanManifest = makeManifestText({
          version: 1,
          files: [
            { path: "src/a.ts", language: "ts", maxLines: 2, markers: {} },
          ],
        });
        assert.strictEqual(checkTcbManifest(tmp).exitCode, 1);

        seedTrustRootDirs(tmp);
        writeFiles(tmp, {
          [MANIFEST_FILE]: cleanManifest,
          "src/a.ts": "export const a = 1;\nexport const b = 2;\n",
        });
        assert.strictEqual(checkTcbManifest(tmp).exitCode, 0);

        writeFiles(tmp, {
          "lean/.lake/packages/assay/Assay.lean": "def assayOk : Nat := 0\n",
        });
        assert.strictEqual(checkTcbManifest(tmp).exitCode, 0);

        writeFiles(tmp, {
          "lean/Proofseam/Extra.lean": "def extra : Nat := 0\n",
        });
        const extraUnpinned = checkTcbManifest(tmp);
        assert.strictEqual(extraUnpinned.exitCode, 1);
        assert.match(
          extraUnpinned.text,
          /lean\/Proofseam\/Extra\.lean: unpinned trust-root file/u
        );
        fs.rmSync(path.join(tmp, "lean/Proofseam"), {
          recursive: true,
          force: true,
        });
        fs.rmSync(path.join(tmp, "lean/.lake"), {
          recursive: true,
          force: true,
        });

        writeFiles(tmp, {
          "lean/unpinned.lean": "def x : Nat := 0\n",
        });
        const unpinned = checkTcbManifest(tmp);
        assert.strictEqual(unpinned.exitCode, 1);
        assert.match(unpinned.text, /unpinned trust-root file/u);
        fs.unlinkSync(path.join(tmp, "lean/unpinned.lean"));

        const hotPathManifest = makeManifestText({
          version: 1,
          files: [
            {
              path: "rust/proofseam-kcheck-core/src/nbe/value.rs",
              language: "rust",
              maxLines: 1,
              markers: {},
            },
          ],
        });
        writeFiles(tmp, {
          [MANIFEST_FILE]: hotPathManifest,
          "rust/proofseam-kcheck-core/src/nbe/value.rs": "pub struct V;\n",
        });
        const hotLocked = checkTcbManifest(tmp);
        assert.strictEqual(hotLocked.exitCode, 1);
        assert.match(
          hotLocked.text,
          /excluded hot-path file must not be pinned/u
        );
        fs.unlinkSync(
          path.join(tmp, "rust/proofseam-kcheck-core/src/nbe/value.rs")
        );

        const hotSubdirManifest = makeManifestText({
          version: 1,
          files: [
            {
              path: "rust/proofseam-kcheck-core/src/nbe/check/apply.rs",
              language: "rust",
              maxLines: 1,
              markers: {},
            },
          ],
        });
        writeFiles(tmp, {
          [MANIFEST_FILE]: hotSubdirManifest,
          "rust/proofseam-kcheck-core/src/nbe/check/apply.rs":
            "pub fn apply() {}\n",
        });
        const hotSubdirLocked = checkTcbManifest(tmp);
        assert.strictEqual(hotSubdirLocked.exitCode, 1);
        assert.match(
          hotSubdirLocked.text,
          /excluded directory file must not be pinned/u
        );
        fs.rmSync(path.join(tmp, "rust/proofseam-kcheck-core/src/nbe/check"), {
          recursive: true,
          force: true,
        });
        writeFiles(tmp, { [MANIFEST_FILE]: cleanManifest });

        writeFiles(tmp, {
          [MANIFEST_FILE]:
            Str.repeat(" ", 2 * MAX_TCB_MANIFEST_BYTES) + cleanManifest,
        });
        const oversizedManifest = checkTcbManifest(tmp);
        assert.strictEqual(oversizedManifest.exitCode, 1);
        assert.match(oversizedManifest.text, /maximum size/u);
        writeFiles(tmp, { [MANIFEST_FILE]: cleanManifest });

        writeFiles(tmp, {
          "src/a.ts": Str.repeat("a", 2 * MAX_TCB_FILE_BYTES),
        });
        const oversizedFile = checkTcbManifest(tmp);
        assert.strictEqual(oversizedFile.exitCode, 1);
        assert.match(oversizedFile.text, /maximum size/u);

        writeFiles(tmp, {
          "src/a.ts":
            "export const a = 1;\nexport const b = 2;\nexport const c = 3;\n",
        });
        const lineDrift = checkTcbManifest(tmp);
        assert.strictEqual(lineDrift.exitCode, 1);
        assert.match(lineDrift.text, /line count 3 exceeds maxLines 2/u);
        assert.match(lineDrift.text, /\+1 lines/u);
        assert.match(lineDrift.text, /never raise maxLines silently/u);
        assert.match(lineDrift.text, /\*_test\.rs/u);
        assert.match(lineDrift.text, /Tier-1 Astra TCB review/u);
        assert.match(
          lineDrift.text,
          /commit the .*tcb\.manifest\.json maxLines update separately/u
        );

        const parsed = expectSuccess(parseTcbManifest(cleanManifest));
        const entry = expectSome(Arr.head(parsed.files));
        assert.deepStrictEqual(
          weakenedIgnoreLineDrift(
            entry,
            "export const a = 1;\nexport const b = 2;\nexport const c = 3;\n"
          ),
          [],
          "weakenedIgnoreLineDrift must accept the counterexample that real guard rejects"
        );

        const markerSource = "export const a = unsafe;\n";
        writeFiles(tmp, { "src/a.ts": markerSource });
        const markerDrift = checkTcbManifest(tmp);
        assert.strictEqual(markerDrift.exitCode, 1);
        assert.match(markerDrift.text, /marker 'unsafe'/u);
        assert.deepStrictEqual(
          weakenedIgnoreMarkerDrift(entry, markerSource),
          [],
          "weakenedIgnoreMarkerDrift must accept the counterexample that real guard rejects"
        );

        fs.unlinkSync(path.join(tmp, "src/a.ts"));
        const missing = checkTcbManifest(tmp);
        assert.strictEqual(missing.exitCode, 1);
        assert.match(missing.text, /unreadable file/u);
        assert.deepStrictEqual(
          weakenedSkipMissingFiles(parsed, new Map()),
          [],
          "weakenedSkipMissingFiles must accept the counterexample that real guard rejects"
        );

        fs.mkdirSync(path.join(tmp, "src/a.ts"));
        const asDir = checkTcbManifest(tmp);
        assert.strictEqual(asDir.exitCode, 1);
        assert.match(asDir.text, /not a regular file/u);
        fs.rmdirSync(path.join(tmp, "src/a.ts"));

        fs.writeFileSync(path.join(tmp, "src/a.ts"), Buffer.from([0xff, 0xfe]));
        const badUtf8 = checkTcbManifest(tmp);
        assert.strictEqual(badUtf8.exitCode, 1);
        assert.match(badUtf8.text, /invalid UTF-8/u);
        fs.unlinkSync(path.join(tmp, "src/a.ts"));

        withTempDir((outside) => {
          const target = path.join(outside, "target.ts");
          fs.writeFileSync(target, "export const a = 1;\n");
          fs.symlinkSync(target, path.join(tmp, "src/a.ts"));
          const symFile = checkTcbManifest(tmp);
          assert.strictEqual(symFile.exitCode, 1);
          assert.match(symFile.text, /symbolic link is not allowed/u);
          assert.isTrue(
            weakenedAllowSymlinks(tmp),
            "weakenedAllowSymlinks must accept the counterexample that real guard rejects"
          );
          fs.unlinkSync(path.join(tmp, "src/a.ts"));

          fs.rmdirSync(path.join(tmp, "src"));
          fs.mkdirSync(path.join(outside, "dir"));
          fs.writeFileSync(
            path.join(outside, "dir/a.ts"),
            "export const a = 1;\n"
          );
          fs.symlinkSync(path.join(outside, "dir"), path.join(tmp, "src"));
          const symDir = checkTcbManifest(tmp);
          assert.strictEqual(symDir.exitCode, 1);
          assert.match(symDir.text, /symbolic link is not allowed/u);
          fs.unlinkSync(path.join(tmp, "src"));
          fs.mkdirSync(path.join(tmp, "src"));

          fs.symlinkSync(
            path.join(outside, "dir"),
            path.join(tmp, "lean/linked")
          );
          const symTrustDir = checkTcbManifest(tmp);
          assert.strictEqual(symTrustDir.exitCode, 1);
          assert.match(
            symTrustDir.text,
            /symbolic link is not allowed in trust-root directory/u
          );
          fs.unlinkSync(path.join(tmp, "lean/linked"));

          fs.symlinkSync(
            path.join(outside, "dir"),
            path.join(tmp, "lean/.lake")
          );
          const symLakeDir = checkTcbManifest(tmp);
          assert.strictEqual(symLakeDir.exitCode, 1);
          assert.match(
            symLakeDir.text,
            /lean\/\.lake: symbolic link is not allowed in trust-root directory/u
          );
          fs.unlinkSync(path.join(tmp, "lean/.lake"));

          fs.writeFileSync(path.join(outside, "m.json"), cleanManifest);
          fs.unlinkSync(path.join(tmp, MANIFEST_FILE));
          fs.symlinkSync(
            path.join(outside, "m.json"),
            path.join(tmp, MANIFEST_FILE)
          );
          const symManifest = checkTcbManifest(tmp);
          assert.strictEqual(symManifest.exitCode, 1);
          assert.match(symManifest.text, /symbolic link is not allowed/u);
        });
      });

      const realSorted = expectFailure(
        auditTcbManifest({
          manifestText: makeManifestText({
            version: 1,
            files: [
              { path: "src/b.ts", language: "ts", maxLines: 1, markers: {} },
              { path: "src/a.ts", language: "ts", maxLines: 1, markers: {} },
            ],
          }),
          sources: new Map([
            ["src/b.ts", "export const b = unsafe;\n"],
            ["src/a.ts", "export const a = sorry;\n"],
          ]),
        })
      );
      assert.deepStrictEqual(
        [...realSorted],
        Arr.sort([...realSorted], Order.String)
      );
    }),
  TIMEOUT
);
