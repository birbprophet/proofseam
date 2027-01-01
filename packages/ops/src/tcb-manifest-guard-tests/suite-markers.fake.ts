import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  evaluateTcbEntry,
  MANIFEST_FILE,
} from "../tcb-manifest-guard/check.ts";
import { scanMarkers } from "../tcb-manifest-guard/scan.ts";
import {
  MARKERS,
  parseTcbManifest,
  type TcbLanguage,
  type TcbManifestEntry,
} from "../tcb-manifest-guard/schema.ts";
import {
  DYNAMIC_CONSTRUCTION_CASES,
  EMBEDDED_BYPASS_CASES,
  extForLanguage,
  markerFixtureOps,
} from "./marker-fixtures.fake.ts";
import {
  decodeText,
  expectSome,
  expectSuccess,
  ROOT,
  TIMEOUT,
} from "./shared.fake.ts";

const { markerCommentDecoy, markerExecutableSnippet, markerStringDecoy } =
  markerFixtureOps;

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

      for (const tc of EMBEDDED_BYPASS_CASES) {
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

      for (const dynSrc of DYNAMIC_CONSTRUCTION_CASES) {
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
