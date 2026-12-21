import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";

import { assert } from "@effect/vitest";
import {
  RustFunctionSignature,
  TypedConformanceVectorInput,
} from "@proofseam/core/realize";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as Res from "effect/Result";
import * as S from "effect/Schema";

export const NS = "#![no_std]\n#![forbid(unsafe_code)]\n";
export const PKG = (i: { readonly name: string; readonly extra?: string }) =>
  `[package]\nname = "${i.name}"\nedition = "2024"\n${i.extra ?? ""}`;
export const LEAN_BUNDLE = {
  "lean/Spec.lean":
    "import Aeneas\ndef specClampAdd (a b cap : Nat) : Nat := min (a + b) cap\n",
  "lean/Proof.lean":
    "import MyCrate\nimport Spec\ntheorem clamp_add_equiv : True := trivial\n",
};
export const manifest = {
  crateRoot: ".",
  crateName: "my_crate",
  edition: "2024" as const,
  targetFunctions: ["ops::clamp_add"],
  leanBundle: {
    specModulePath: "lean/Spec.lean",
    specModuleName: "Spec",
    theoremName: "clamp_add_equiv",
    proofModulePath: "lean/Proof.lean",
    proofModuleName: "Proof",
  },
};
const u64 = { kind: "scalar", scalar: "u64" } as const;
const decSig = S.decodeSync(RustFunctionSignature);
export const sig = decSig({
  rustPath: "ops::clamp_add",
  leanName: "specClampAdd",
  params: [
    { name: "a", type: u64 },
    { name: "b", type: u64 },
    { name: "cap", type: u64 },
  ],
  returnType: u64,
});
export const vec = (expected = "3") =>
  S.decodeSync(TypedConformanceVectorInput)({
    caseId: "case-1",
    fnName: "ops::clamp_add",
    args: ["1", "2", "10"],
    expected,
  });
export const cycleSig = decSig({
  rustPath: "f",
  leanName: "specF",
  params: [{ name: "a", type: u64 }],
  returnType: u64,
});

type TreeFiles = Record<string, string>;
export const writeTree = (i: {
  readonly root: string;
  readonly files: TreeFiles;
}) => {
  for (const [rel, text] of Rec.toEntries(i.files)) {
    const full = join(i.root, rel);
    fs.mkdirSync(dirname(full), { recursive: true });
    fs.writeFileSync(full, text);
  }
  return i.root;
};
const mk = (prefix: string, files: TreeFiles = {}) =>
  writeTree({
    root: fs.realpathSync(fs.mkdtempSync(join(tmpdir(), prefix))),
    files,
  });
const rm = (root: string) => fs.rmSync(root, { recursive: true, force: true });
type Arg<R> = {
  readonly prefix: string;
  readonly files?: TreeFiles;
  readonly fn: (root: string) => R;
};
export const withTempTree = <T>(i: Arg<T>): T => {
  const root = mk(i.prefix, i.files);
  try {
    return i.fn(root);
  } finally {
    rm(root);
  }
};
export const withTempTreeAsync = async <T>(i: Arg<Promise<T>>): Promise<T> => {
  const root = mk(i.prefix, i.files);
  try {
    return await i.fn(root);
  } finally {
    rm(root);
  }
};
export const withTempTreeEffect = <A0, E0, R0>(i: Arg<E.Effect<A0, E0, R0>>) =>
  E.acquireUseRelease(
    E.sync(() => mk(i.prefix, i.files)),
    i.fn,
    (r) => E.sync(() => rm(r))
  );
export const okRes = <A, Err>(r: Res.Result<A, Err>): A =>
  Res.isSuccess(r) ? r.success : assert.fail(String(r.failure));
