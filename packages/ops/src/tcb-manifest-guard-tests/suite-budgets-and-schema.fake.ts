import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  auditTcbManifest,
  evaluateTcbEntry,
} from "../tcb-manifest-guard/check.ts";
import { countLines } from "../tcb-manifest-guard/scan.ts";
import {
  MAX_TCB_FILE_BYTES,
  MAX_TCB_MANIFEST_BYTES,
  parseTcbManifest,
  type TcbManifestEntry,
  validateRepoPath,
} from "../tcb-manifest-guard/schema.ts";
import { expectFailure, makeManifestText, TIMEOUT } from "./shared.fake.ts";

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
