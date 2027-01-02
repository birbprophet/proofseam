import { DRV_MAIN_SRC } from "./lean-driver/driver-main.ts";
import { LEAN_INPUT_POLICY } from "./lean-driver/input-policy.ts";
import {
  OLEAN_CHECKS,
  OLEAN_EXTENSIONS,
  OLEAN_IMPORTS,
} from "./lean-driver/olean-checks.ts";
import { DRV_VACUITY_SRC } from "./lean-driver/vacuity-checks.ts";

export {
  isSafeLeanOption,
  isBoundedLeanOption,
  LEAN_FORBIDDEN_WORDS,
  LEAN_INPUT_POLICY,
} from "./lean-driver/input-policy.ts";
export { OLEAN_EXTENSIONS };

export const OLEAN_INSPECTOR = `import Lean.Environment
import Lean.Util.FoldConsts
${OLEAN_IMPORTS}
${OLEAN_CHECKS}
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let parts ← checkOleanParts "input" "input.olean"
  let data ← privatePart "input" parts
  let env ← importModules (data.imports.map fun i => { i with importAll := true }) {} (loadExts := false)
  let locals := data.constants.foldl (init := ({} : NameMap ConstantInfo)) fun m c => m.insert c.name c
  discard <| checkDefinitions "input" data fun name => locals.find? name <|> env.find? name
  initSearchPath (← findSysroot) ["."]
  unsafe enableInitializersExecution
  let full ← importModules #[{ module := \`input, importAll := true }] {} (loadExts := true)
  for part in parts do
    checkSimpEntries "input" part (full.setExporting false)
    checkGeneratedEntries "input" part (full.setExporting false)
  IO.println s!"OK:{Lean.versionString}"
`;

export const DRV_SRC = `import Lean.Elab.Frontend
import Lean.Elab.MutualInductive
import Lean.Meta.NatTable
import Lean.Elab.Tactic.Omega
import Lean.Replay
import Lean.Meta.Tactic.Contradiction
import Lean.Meta.Tactic.Delta
import Lean.Meta.Tactic.Subst
${OLEAN_IMPORTS}
${OLEAN_CHECKS}
${LEAN_INPUT_POLICY}
${DRV_VACUITY_SRC}
${DRV_MAIN_SRC}
`;
