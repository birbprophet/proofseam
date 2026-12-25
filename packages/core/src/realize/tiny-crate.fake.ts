import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

const FILES = {
  "Cargo.toml":
    '[package]\nname = "tinypick"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\n',
  "src/lib.rs":
    "#![no_std]\n#![forbid(unsafe_code)]\n\npub fn pick(a: u32, b: u32) -> u32 {\n    if a < b { b } else { a }\n}\n",
  "lean/Spec.lean":
    "import Aeneas\n\nnamespace TinySpec\ndef pick (a b : Aeneas.Std.U32) : Aeneas.Std.U32 := if a.val < b.val then b else a\nend TinySpec\n",
  "lean/Proof.lean":
    "import Aeneas\nimport Spec\nimport Tinypick\n\ntheorem pick_eq : ∀ (a : Aeneas.Std.U32) (b : Aeneas.Std.U32), _root_.tinypick.pick a b = _root_.Aeneas.Std.Result.ok (_root_.TinySpec.pick a b : Aeneas.Std.U32) := by\n  intro a b\n  unfold tinypick.pick TinySpec.pick\n  split <;> simp_all\n",
} satisfies Readonly<Record<string, string>>;

const U32 = { kind: "scalar", scalar: "u32" } as const;

export interface TinyVector {
  readonly caseId: string;
  readonly args: ReadonlyArray<string>;
  readonly expected: string;
}

export const tinyRequest = (o: {
  readonly vectors: ReadonlyArray<TinyVector>;
  readonly vectorPolicy?: string | undefined;
}) => ({
  crateManifest: {
    crateRoot: ".",
    crateName: "tinypick",
    edition: "2024",
    targetFunctions: ["pick"],
    leanBundle: {
      specModulePath: "lean/Spec.lean",
      specModuleName: "Spec",
      theoremName: "pick_eq",
      proofModulePath: "lean/Proof.lean",
      proofModuleName: "Proof",
    },
  },
  signatures: [
    {
      rustPath: "pick",
      leanName: "TinySpec.pick",
      params: [
        { name: "a", type: U32 },
        { name: "b", type: U32 },
      ],
      returnType: U32,
    },
  ],
  vectors: Arr.map(o.vectors, (v) => ({ ...v, fnName: "pick" })),
  aeneasModuleName: "Tinypick",
  ...(o.vectorPolicy === undefined ? {} : { vectorPolicy: o.vectorPolicy }),
});

export const tinyWorkspace = Effect.acquireRelease(
  Effect.sync(() => {
    const root = fs.realpathSync(
      fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-tiny-"))
    );
    for (const [rel, text] of Rec.toEntries(FILES)) {
      const file = path.join(root, rel);
      fs.mkdirSync(path.dirname(file), { recursive: true });
      fs.writeFileSync(file, text);
    }
    return root;
  }),
  (root) => Effect.sync(() => fs.rmSync(root, { recursive: true, force: true }))
);
