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
  type TcbManifestEntry,
} from "../tcb-manifest-guard/schema.ts";
import {
  DYNAMIC_CONSTRUCTION_CASES,
  EMBEDDED_BYPASS_CASES,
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
      for (const marker of MARKERS) {
        const leanSnippet = markerExecutableSnippet(marker, "lean");
        const leanCounts = scanMarkers({
          src: leanSnippet.src,
          language: "lean",
        });
        assert.isAbove(
          leanCounts[marker],
          0,
          `expected ${marker} in lean executable code`
        );

        const leanEntry: TcbManifestEntry = {
          path: "lean/a.lean",
          language: "lean",
          markers: {},
        };
        const leanProblems = evaluateTcbEntry({
          entry: leanEntry,
          content: leanSnippet.src,
        });
        assert.isTrue(
          Arr.some(leanProblems, (p) => Str.includes(p, `'${marker}'`)),
          `expected refusal for ${marker} in lean: ${Arr.join(leanProblems, "; ")}`
        );

        const embeddedSnippet = markerExecutableSnippet(marker, "ts");
        const embeddedCounts = scanMarkers({
          src: embeddedSnippet.src,
          language: "ts",
          embeddedLanguage: "lean",
        });
        assert.isAbove(
          embeddedCounts[marker],
          0,
          `expected ${marker} in embedded lean template`
        );

        const embeddedEntry: TcbManifestEntry = {
          path: "src/a.ts",
          language: "ts",
          markers: {},
          embeddedLanguage: "lean",
        };
        const embeddedProblems = evaluateTcbEntry({
          entry: embeddedEntry,
          content: embeddedSnippet.src,
        });
        assert.isTrue(
          Arr.some(embeddedProblems, (p) => Str.includes(p, `'${marker}'`)),
          `expected refusal for ${marker} in embedded lean: ${Arr.join(embeddedProblems, "; ")}`
        );

        assert.strictEqual(
          scanMarkers({
            src: markerExecutableSnippet(marker, "rust").src,
            language: "rust",
          })[marker],
          0,
          `rust files must not be scanned for Lean marker ${marker}`
        );
        const tsIdent =
          marker === "@[extern]" || marker === "@[implemented_by]"
            ? "sorry"
            : marker;
        assert.strictEqual(
          scanMarkers({
            src: `export const probe = ${tsIdent};\n`,
            language: "ts",
          })[marker],
          0,
          `non-embedded ts files must not be scanned for Lean marker ${marker}`
        );

        assert.deepStrictEqual(
          evaluateTcbEntry({
            entry: leanEntry,
            content: markerCommentDecoy(marker, "lean"),
          }),
          [],
          `comment decoy false positive for ${marker} in lean`
        );
        assert.deepStrictEqual(
          evaluateTcbEntry({
            entry: leanEntry,
            content: markerStringDecoy(marker, "lean"),
          }),
          [],
          `string decoy false positive for ${marker} in lean`
        );

        const exactEntry: TcbManifestEntry = {
          ...leanEntry,
          markers: { [marker]: leanCounts[marker] },
        };
        assert.deepStrictEqual(
          evaluateTcbEntry({ entry: exactEntry, content: leanSnippet.src }),
          []
        );
        const doubledSnippet = `${markerExecutableSnippet(marker, "lean", "1").src}${markerExecutableSnippet(marker, "lean", "2").src}`;
        const doubled = evaluateTcbEntry({
          entry: exactEntry,
          content: doubledSnippet,
        });
        assert.isTrue(
          Arr.some(doubled, (p) => Str.includes(p, `'${marker}'`)),
          `expected drift refusal for doubled ${marker} in lean`
        );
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
              markers: {},
            },
            content: "def «unclosed : Nat := 0\n",
          }),
          (p) => Str.includes(p, "scan failed")
        )
      );

      assert.isTrue(
        Arr.some(
          evaluateTcbEntry({
            entry: {
              path: "src/bad.ts",
              language: "ts",
              markers: {},
              embeddedLanguage: "lean",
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
        entry: leanDriverEntry,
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
