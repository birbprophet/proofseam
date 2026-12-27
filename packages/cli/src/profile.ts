import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import { classifyTsProfile } from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Match from "effect/Match";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";

const row = (profileRow: string, modeledFragment: string) => ({
  profileRow,
  modeledFragment,
});
const profiles = [
  C.ProfileSpec.make({
    language: "lean4",
    rows: [
      row(
        "lean4.kernel",
        "Kernel-checked Lean 4 declarations and their transitive dependencies under the verifier's axiom policy."
      ),
    ],
  }),
  C.ProfileSpec.make({
    language: "rust",
    rows: [
      row(
        "rust.syntax",
        "Rust parsed without errors or missing tokens. Macros are scanned before expansion."
      ),
      row(
        "rust.memory",
        "Safe Rust without unsafe declarations, unsafe blocks or raw pointers."
      ),
      row(
        "rust.execution",
        "Synchronous functions, closures and blocks without async or await."
      ),
      row(
        "rust.abi",
        "Rust ABI without extern modifiers or inline assembly macros."
      ),
      row(
        "rust.types",
        "Static dispatch and data types without dyn trait objects or unions."
      ),
    ],
  }),
  C.ProfileSpec.make({
    language: "typescript",
    rows: [
      row(
        "typescript.syntax",
        "Parseable TypeScript and JavaScript, including JSX and TSX."
      ),
      row(
        "typescript.code",
        "Statically authored code without eval or Function calls and constructors."
      ),
      row(
        "typescript.objects",
        "Object operations without Proxy, Reflect or delete."
      ),
      row("typescript.scope", "Lexical scope without with statements."),
      row(
        "typescript.modules",
        "Static module imports without import() expressions."
      ),
    ],
  }),
];

const ignored = new Set([".git", "node_modules", "target", "dist", ".lake"]);
const languageOf = (file: string) => {
  const ext = T.toLowerCase(path.extname(file));
  if (ext === ".rs") return "rust";
  if (/^\.[cm]?[jt]sx?$/u.test(ext)) return "typescript";
  return undefined;
};
export const scanProfile = (target: string) =>
  E.tryPromise({
    try: async () => {
      const { classifyRustProfile, prepareRustSyntax } =
        await import("@proofseam/core/realize");
      await E.runPromise(prepareRustSyntax());
      const diagnostics: Array<C.OutsideProfileDiagnostic> = [];
      const scan = (file: string): void => {
        const stat = fs.lstatSync(file);
        if (stat.isDirectory()) {
          for (const entry of A.sort(fs.readdirSync(file), Order.String))
            if (!ignored.has(entry)) scan(path.join(file, entry));
          return;
        }
        const language = languageOf(file);
        if (!stat.isFile() || language === undefined) {
          if (file === target)
            throw new Error(
              `Expected a Rust or TypeScript/JavaScript file or directory: ${target}`
            );
          return;
        }
        const source = Sh.readUtf8Strict(file);
        const classify = Match.value(language).pipe(
          Match.when("rust", () => classifyRustProfile),
          Match.when("typescript", () => classifyTsProfile),
          Match.exhaustive
        );
        for (const diagnostic of classify(source, file))
          diagnostics.push(diagnostic);
      };
      Sh.requireUnlinkedPath({
        targetPath: target,
        kind: fs.lstatSync(target).isDirectory() ? "directory" : "file",
      });
      scan(target);
      return diagnostics;
    },
    catch: (error) => Sh.fail({ code: "io", message: String(error) }),
  });

export const outsideVerdict = (
  diagnostic: C.OutsideProfileDiagnostic
): C.ObligationVerdict => ({
  kind: "outside-profile",
  diagnostic,
});
const encodeProfiles = S.encodeEffect(S.fromJsonString(S.Array(C.ProfileSpec)));
const encodeScan = S.encodeEffect(
  S.fromJsonString(
    S.Struct({
      profiles: S.Array(C.ProfileSpec),
      diagnostics: S.Array(C.OutsideProfileDiagnostic),
    })
  )
);
export const runProfile = E.fn("Proofseam.profile")(function* (
  target: string | undefined,
  json: boolean,
  strict: boolean
) {
  const diagnostics = target === undefined ? [] : yield* scanProfile(target);
  const output = json
    ? yield* (
        target === undefined
          ? encodeProfiles(profiles)
          : encodeScan({ profiles, diagnostics })
      ).pipe(
        E.mapError((error) =>
          Sh.fail({ code: "encode", message: String(error) })
        )
      )
    : A.join(
        [
          ...A.map(profiles, (p) =>
            A.join(
              [
                p.language,
                ...A.map(
                  p.rows,
                  (r) => `  ${r.profileRow}  ${r.modeledFragment}`
                ),
              ],
              "\n"
            )
          ),
          ...A.map(
            diagnostics,
            (d) => `${C.renderVerdict(outsideVerdict(d))} [${d.profileRow}]`
          ),
        ],
        "\n"
      );
  const ok = A.every(diagnostics, (d) =>
    C.gatePasses(outsideVerdict(d), strict)
  );
  return { output, exitCode: ok ? 0 : 2 };
});
