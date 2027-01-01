import { readFileSync } from "node:fs";
import * as path from "node:path";

import { beforeAll, describe } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import { Language } from "web-tree-sitter";

import { registerAnalyzersFailClosed } from "./ast-walker/analyzers-fail-closed.fake.ts";
import { registerClassificationAndMetadata } from "./ast-walker/classification-and-metadata.fake.ts";
import { registerGrammarAndSites } from "./ast-walker/grammar-and-sites.fake.ts";
import { registerIterationAndOracle } from "./ast-walker/iteration-and-oracle.fake.ts";
import { registerPresetsAndBabel } from "./ast-walker/presets-and-babel.fake.ts";

const loadRust = async (): Promise<Language> => {
  await W.prepareRustAnalyzer();
  return Language.load(
    readFileSync(
      path.resolve(
        import.meta.dirname,
        "../../node_modules/tree-sitter-rust/tree-sitter-rust.wasm"
      )
    )
  );
};

describe("@proofseam/core shared fail-closed AST walker MBT", () => {
  let rust: Language;
  beforeAll(async () => {
    rust = await loadRust();
  });

  const getRust = (): Language => rust;

  registerGrammarAndSites(getRust);
  registerIterationAndOracle();
  registerClassificationAndMetadata();
  registerPresetsAndBabel(getRust);
  registerAnalyzersFailClosed();
});
