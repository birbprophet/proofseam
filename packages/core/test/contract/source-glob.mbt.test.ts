import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const TIMEOUT = 60_000;
const SEGMENTS = [
  "**",
  "*",
  "?",
  "a",
  "ab",
  "a*",
  "*b",
  "a?",
  "*a*b",
  "aa*ab",
  ".x",
  "a.ts",
  "*.ts",
  "a+b",
] as const;
const NAMES = [
  "a",
  "b",
  "ab",
  "aab",
  "abb",
  ".x",
  "a.ts",
  "axts",
  "a+b",
] as const;

const tails = <T>(xs: ReadonlyArray<T>): ReadonlyArray<ReadonlyArray<T>> =>
  Arr.makeBy(xs.length + 1, (n) => xs.slice(n));
const charsMatch = (pattern: string, name: string): boolean => {
  if (pattern === "") return name === "";
  const [head, rest] = [pattern[0], Str.slice(1)(pattern)];
  if (head === "*")
    return Arr.some(
      Arr.makeBy(name.length + 1, (n) => Str.slice(n)(name)),
      (tail) => charsMatch(rest, tail)
    );
  return (
    name !== "" &&
    (head === "?" || head === name[0]) &&
    charsMatch(rest, Str.slice(1)(name))
  );
};
const pathMatches = (
  pattern: ReadonlyArray<string>,
  names: ReadonlyArray<string>
): boolean => {
  const [head, ...rest] = pattern;
  if (head === undefined) return names.length === 0;
  if (head === "**")
    return Arr.some(tails(names), (tail) => pathMatches(rest, tail));
  const [name, ...others] = names;
  return (
    name !== undefined && charsMatch(head, name) && pathMatches(rest, others)
  );
};

it.effect(
  "matches paths exactly as the recursive definition of *, ?, and ** does",
  () =>
    Effect.gen(function* () {
      const seen = new Set<boolean>();
      const verdict = yield* checkTape({
        seed: 0x259_0002,
        runs: 20_000,
        gen: (t) => ({
          glob: Arr.makeBy(t.int(1, 5), () => t.pick(SEGMENTS) ?? "a"),
          file: Arr.makeBy(t.int(1, 5), () => t.pick(NAMES) ?? "a"),
        }),
        prop: ({ glob, file }) =>
          Effect.sync(() => {
            const expected = pathMatches(glob, file);
            seen.add(expected);
            assert.strictEqual(
              C.matchesSourceGlob({
                glob: Arr.join(glob, "/"),
                file: Arr.join(file, "/"),
              }),
              expected,
              `${Arr.join(glob, "/")} on ${Arr.join(file, "/")}`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(seen.size, 2);
    }),
  TIMEOUT
);

const REFUSED = [
  "",
  "/src/**",
  "..",
  "../src/**",
  "src/../lib/**",
  "C:/src/**",
  "src\\app.ts",
  "src/\0.ts",
  "src/",
  "src//a.ts",
  "./src/**",
  "src/./a.ts",
  "!src/**",
  "src/[ab].ts",
  "src/a].ts",
  "src/{a,b}.ts",
  "src/a}.ts",
  "src/@(a|b).ts",
  "src/?(a).ts",
  "a|b",
  "src/**.ts",
  "src/a**",
] as const;
const ACCEPTED = [
  "**",
  "src/**",
  "**/*.ts",
  "app/(group)/page.tsx",
  "src/..a/x!.ts",
] as const;

it.effect(
  "refuses escaping, absolute, and unsupported globs in proofseam.json",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          field: ["include", "exclude"] as const,
          glob: [...REFUSED, ...ACCEPTED],
          beside: [false, true] as const,
        },
        prop: ({ field, glob, beside }) =>
          Effect.sync(() => {
            const decoded = C.decodeProofseamConfig(
              JSON.stringify({
                version: 1,
                witness: { [field]: [...(beside ? ["src/**"] : []), glob] },
              })
            );
            assert.strictEqual(
              Result.isSuccess(decoded),
              Arr.some(ACCEPTED, (ok) => ok === glob),
              glob
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const [baseline, allowed] of [
        ["nested/baseline.json", true],
        ["/baseline.json", false],
        ["../baseline.json", false],
        ["C:/baseline.json", false],
      ] as const)
        assert.strictEqual(
          Result.isSuccess(
            C.decodeProofseamConfig(
              JSON.stringify({ version: 1, witness: { baseline } })
            )
          ),
          allowed,
          baseline
        );
      for (const field of ["include", "exclude"])
        assert.isTrue(
          Result.isFailure(
            C.decodeProofseamConfig(
              JSON.stringify({ version: 1, witness: { [field]: [] } })
            )
          )
        );
    }),
  TIMEOUT
);

const FILES = ["a.ts", "lib/a.ts", "src/a.ts", "src/b.ts"] as const;
const GLOBS = ["**", "src/**", "lib/*", "*.ts", "none/**", "src/a.ts"] as const;
const CODES = ["PROOFSEAM_NONDETERMINISM", "PROOFSEAM_UNSAFE_CODE"] as const;

it.effect(
  "a scoped ratchet judges only files in scope and carries every other sealed entry over",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x259_0003,
        runs: 3_000,
        gen: (t) => {
          const globs = () =>
            t.int(0, 1) === 0
              ? undefined
              : Arr.makeBy(t.int(1, 2), () => t.pick(GLOBS) ?? "**");
          const rows = () =>
            Arr.flatMap(FILES, (file) =>
              Arr.flatMap(CODES, (code) =>
                t.int(0, 1) === 0 ? [] : [{ file, code }]
              )
            );
          return {
            include: globs(),
            exclude: globs(),
            sealed: rows(),
            found: rows(),
            stored: Arr.makeBy(
              FILES.length * CODES.length,
              () => t.int(0, 1) === 1
            ),
            native: t.int(0, 1) === 1,
            windows: t.int(0, 1) === 1,
          };
        },
        prop: ({ include, exclude, sealed, found, stored, native, windows }) =>
          Effect.gen(function* () {
            const scope = { include, exclude };
            const hits = (globs: ReadonlyArray<string>, file: string) =>
              Arr.some(globs, (g) =>
                pathMatches(Str.split("/")(g), Str.split("/")(file))
              );
            const inside = (file: string) =>
              (include === undefined || hits(include, file)) &&
              !hits(exclude ?? [], file);
            const refusal = C.sourceScopeRefusal({ scope, files: FILES });
            assert.strictEqual(
              refusal !== undefined,
              (include !== undefined || exclude !== undefined) &&
                (Arr.some(
                  include ?? [],
                  (g) => !Arr.some(FILES, (f) => hits([g], f))
                ) ||
                  !Arr.some(FILES, inside)),
              JSON.stringify(scope)
            );
            const key = (r: { file: string; code: string }) =>
              `${r.file} ${r.code}`;
            const manifest = (
              rows: ReadonlyArray<{
                readonly file: string;
                readonly code: (typeof CODES)[number];
              }>
            ) =>
              Effect.fromResult(
                C.makeBaselineManifest(
                  Arr.map(rows, (r) => ({ file: r.file, codes: [r.code] }))
                )
              );
            const seen = Arr.filter(found, (r) => inside(r.file));
            const ratchet = C.ratchetBaseline({
              baseline: yield* manifest(
                Arr.map(sealed, (r, i) =>
                  windows && stored[i] === true
                    ? { ...r, file: Str.replaceAll("/", "\\")(r.file) }
                    : r
                )
              ),
              findings: Arr.map(seen, (r) => ({
                ...r,
                file:
                  windows && native
                    ? Str.replaceAll("/", "\\")(r.file)
                    : r.file,
                severity: "error" as const,
                line: 1,
                message: r.code,
              })),
              scope,
              ...(windows ? { separator: path.win32.sep } : {}),
            });
            const sealedKeys = new Set(Arr.map(sealed, key));
            const seenKeys = new Set(Arr.map(seen, key));
            assert.deepStrictEqual(
              Arr.map(ratchet.regressions, key),
              Arr.filter([...seenKeys], (k) => !sealedKeys.has(k))
            );
            assert.deepStrictEqual(
              yield* Effect.fromResult(ratchet.next),
              yield* manifest(
                Arr.filter(
                  sealed,
                  (r) => !inside(r.file) || seenKeys.has(key(r))
                )
              )
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "names a file the same way on every platform and keeps a POSIX backslash",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x259_0006,
        runs: 2_000,
        gen: (t) =>
          Arr.makeBy(t.int(1, 5), () => t.pick([...NAMES, "a b", "ü"]) ?? "a"),
        prop: (names) =>
          Effect.sync(() => {
            for (const { join, sep } of [path.win32, path.posix])
              assert.strictEqual(
                C.toSourcePath({ path: join(...names), separator: sep }),
                Arr.join(names, "/")
              );
            const odd = Arr.join(names, "\\");
            assert.strictEqual(
              C.toSourcePath({ path: odd, separator: path.posix.sep }),
              odd
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "keeps a POSIX file whose name holds a backslash apart from a nested file",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          sealed: ["src/a.ts", "src\\a.ts"] as const,
          found: ["src/a.ts", "src\\a.ts"] as const,
          separator: [path.posix.sep, path.win32.sep] as const,
        },
        prop: ({ sealed, found, separator }) =>
          Effect.gen(function* () {
            const code = "PROOFSEAM_NONDETERMINISM" as const;
            const ratchet = C.ratchetBaseline({
              baseline: yield* Effect.fromResult(
                C.makeBaselineManifest([{ file: sealed, codes: [code] }])
              ),
              findings: [
                { code, severity: "error", file: found, message: code },
              ],
              separator,
            });
            const same = separator === path.win32.sep || sealed === found;
            assert.strictEqual(ratchet.ok, same);
            assert.strictEqual(ratchet.resolved.length, same ? 0 : 1);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
