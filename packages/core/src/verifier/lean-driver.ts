import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { DRV_MAIN_SRC } from "./lean-driver/driver-main.ts";
import {
  DERIVED_CLASSES,
  OLEAN_CHECKS,
  OLEAN_EXTENSIONS,
  OLEAN_IMPORTS,
} from "./lean-driver/olean-checks.ts";
import { DRV_VACUITY_SRC } from "./lean-driver/vacuity-checks.ts";
import { DRV_STD } from "./types.ts";

export { OLEAN_EXTENSIONS };

const SAFE_OPTIONS_OFF = ["autoImplicit", "relaxedAutoImplicit"] as const;
const SAFE_OPTION_FAMILIES = ["linter.", "pp.", "format."] as const;
export const isSafeLeanOption = ({
  name,
  value,
}: {
  readonly name: string;
  readonly value: boolean;
}) =>
  (!value && Arr.some(SAFE_OPTIONS_OFF, (o) => o === name)) ||
  Arr.some(
    SAFE_OPTION_FAMILIES,
    (p) => Str.startsWith(p)(name) && name.length > p.length
  );

const BOUNDED_OPTIONS = [
  { name: "maxHeartbeats", max: 1_000_000 },
  { name: "maxRecDepth", max: 10_000 },
] as const;
export const isBoundedLeanOption = ({
  name,
  digits,
}: {
  readonly name: string;
  readonly digits: string;
}) =>
  /^[1-9][0-9]*$/u.test(digits) &&
  Arr.some(BOUNDED_OPTIONS, (o) => o.name === name && Number(digits) <= o.max);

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

const LEAN_BAD_TOKENS =
  "sorry admit unsafe partial opaque meta native_decide native bv_decide bv_decide? bv_decide_push bv_check include_str dbg_trace run_tac run_meta run_elab run_cmd println! panic! assert! debug_assert! unreachable! by_elab scoped set_option Macro.trace[";
const LEAN_BAD_IDENTS =
  "sorry sorryAx IO BaseIO EIO EST System Lean Lake Macro dbgTrace dbgTraceVal dbgTraceIfShared dbgStackTrace dbgStackTraceIf dbgSleep unsafeIO unsafeBaseIO unsafeEIO unsafeCast println panic ofReduceBool ofReduceNat trustCompiler native";
export const LEAN_FORBIDDEN_WORDS = Str.split(
  `${LEAN_BAD_TOKENS} ${LEAN_BAD_IDENTS}`,
  " "
);
export const LEAN_INPUT_POLICY = `def K := ("declaration namespace section end open variable universe attribute moduleDoc eoi set_option".splitOn " ", "inline reducible irreducible semireducible match_pattern".splitOn " ", "${Arr.join(DERIVED_CLASSES, " ")}".splitOn " ", "${LEAN_BAD_TOKENS}".splitOn " ", "${LEAN_BAD_IDENTS}".splitOn " ", "Lean.Parser.Term.quot Lean.Parser.Term.precheckedQuot Lean.Parser.Term.dynamicQuot Lean.Parser.Command.quot Lean.Parser.Tactic.quot Lean.Parser.Tactic.quotSeq Lean.Parser.Command.openScoped Lean.Parser.Term.openScoped Lean.Parser.Command.eraseAttr Lean.Parser.Tactic.config Lean.Parser.Tactic.valConfigItem".splitOn " ")
def die (s : String) : IO α := throw <| IO.userError s
def stdOk (m : Name) : Bool := (\`Init).isPrefixOf m || m == \`Std || ([${Str.slice(1, -1)(DRV_STD)}] : List Name).any (·.isPrefixOf m)
def stdTransOk (m : Name) : Bool := stdOk m || ((\`Std).isPrefixOf m && !((\`Std.Net).isPrefixOf m) && !((\`Std.Internal).isPrefixOf m))
def guilCharOk (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\\''
def guilSegOk (s : String) : Bool := s.length >= 2 && s.front == '«' && s.back == '»' && let b := (s.drop 1).dropEnd 1; !b.isEmpty && b.all guilCharOk
def guilOk (raw : String) : Bool := (raw.splitOn ".").all fun s => if s.contains '«' || s.contains '»' then guilSegOk s else true
def chkMsg (ml : MessageLog) (bad : Bool) (fb : String) : IO Unit := if bad then do die (← match ml.toList.find? (fun m => m.severity == .error || m.severity == .warning) with | some m => m.toString | none => pure fb) else pure ()
def addSpan (ic : Parser.InputContext) (p e : String.Pos.Raw) (ls : Std.HashSet Nat) : Std.HashSet Nat := if p < e then let l1 := (ic.fileMap.toPosition p).line; (List.range ((ic.fileMap.toPosition ⟨e.byteIdx - 1⟩).line - l1 + 1)).foldl (fun m d => m.insert (l1 + d)) ls else ls
def addInfo (ic : Parser.InputContext) (ls : Std.HashSet Nat) : SourceInfo → Std.HashSet Nat | .original _ p _ e => addSpan ic p e ls | _ => ls
def optionOk (name value : String) : Bool :=
  (value == "false" && ("${Arr.join(SAFE_OPTIONS_OFF, " ")}".splitOn " ").contains name) ||
    (["true", "false"].contains value && ("${Arr.join(SAFE_OPTION_FAMILIES, " ")}".splitOn " ").any fun p => name.startsWith p && name.length > p.length)
def boundedOptionOk (name digits : String) : Bool :=
  !digits.isEmpty && digits.all Char.isDigit && digits.front != '0' &&
    ([${Arr.join(
      Arr.map(BOUNDED_OPTIONS, (o) => `("${o.name}", ${String(o.max)})`),
      ", "
    )}] : List (String × Nat)).any fun (option, cap) => option == name && digits.toNat?.any (· <= cap)
def optionArgsOk (cs : Array Syntax) : Bool :=
  match cs[1]!, cs[3]! with
  | .ident _ raw id _, .atom _ value => cs[2]!.getArgs.isEmpty && raw.toString == id.toString && optionOk raw.toString value
  | .ident _ raw id _, .node _ \`num #[.atom _ digits] => cs[2]!.getArgs.isEmpty && raw.toString == id.toString && boundedOptionOk raw.toString digits
  | _, _ => false
def optionKinds : List Name := [\`Lean.Parser.Command.set_option, \`Lean.Parser.Term.set_option, \`Lean.Parser.Tactic.set_option]
partial def chk (ic : Parser.InputContext) (s : Syntax) (ls : Std.HashSet Nat) : IO (Std.HashSet Nat) := match s with
  | .node _ k cs => do
    if k == \`Lean.Parser.Command.docComment || k == \`Lean.Parser.Command.moduleDoc then return ls
    if k == strLitKind || k == charLitKind || k == interpolatedStrLitKind || k == numLitKind || k == scientificLitKind then return match s.getPos?, s.getTailPos? with | some p, some e => addSpan ic p e ls | _, _ => ls
    if K.2.2.2.2.2.contains k.toString then die s!"forbidden syntax {k}"
    if optionKinds.contains k then
      unless optionArgsOk cs do die s!"forbidden option {cs[1]!.getId}{(cs[3]!.getHead?.map fun v => s!" {v.getAtomVal}").getD ""}"
      let .atom info "set_option" := cs[0]! | die "forbidden option keyword"
      return ← (cs.extract 1 cs.size).foldlM (fun m c => chk ic c m) (addInfo ic ls info)
    if k == \`Lean.Parser.Term.attrInstance then let ak := cs[1]!.getKind.toString; if ak != "Lean.Parser.Attr.simp" && ak != "Lean.Parser.Attr.ext" && !(ak == "Lean.Parser.Attr.simple" && cs[1]![0]!.isIdent && K.2.1.contains cs[1]![0]!.getId.toString) then die s!"forbidden attr {ak}"
    if k == \`Lean.Parser.Command.derivingClass && !(cs[1]!.isIdent && K.2.2.1.contains cs[1]!.getId.toString) then die "forbidden deriving"
    cs.foldlM (fun m c => chk ic c m) ls
  | .atom info v => let t := v.trimAscii.toString; if K.2.2.2.1.contains t then die s!"forbidden token {t}" else pure (addInfo ic ls info)
  | .ident info r v _ => let raw := r.toString; if raw.any (fun c => c == '«' || c == '»') && !guilOk raw then die s!"forbidden guillemet ident {v}" else if (v.toString.splitOn ".").any K.2.2.2.2.1.contains then die s!"forbidden ident {v}" else pure (addInfo ic ls info)
  | .missing => die "missing syntax"`;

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
