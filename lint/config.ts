import { lint } from "@milkenjoyer/lint/lint";
import type { OxlintConfig } from "vite-plus/lint";

export const ignores = [
  "**/dist/**",
  "node_modules/**",
  ".cache/**",
  ".alchemy/**",
  ".venv/**",
  "rust/target/**",
  "lean/.lake/**",
];

export const proofseamLint: OxlintConfig = lint({ ignores });
