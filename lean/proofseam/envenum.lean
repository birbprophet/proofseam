import Lean

namespace Proofseam.EnvEnum
open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"

structure Entry where
  name : String
  kind : String

def entryJson (e : Entry) : Json :=
  Json.mkObj [("name", e.name), ("kind", e.kind)]

def entriesOf (env : Environment) (target : Name) : Except String (Array Entry) := do
  let some idx := env.getModuleIdx? target
    | throw s!"module not imported: {target}"
  let some data := env.header.moduleData[idx]?
    | throw s!"module data unavailable: {target}"
  let entries := data.constants.filter (fun info => !info.name.isInternalDetail) |>.map fun info => {
    name := info.name.toString
    kind := kindOf info
  }
  return entries.qsort fun a b => a.name < b.name

def inventoryJson (env : Environment) (target : Name) : Except String Json := do
  let entries ← entriesOf env target
  return Json.mkObj [
    ("module", target.toString),
    ("declarations", Json.arr (entries.map entryJson))
  ]

def loadInventory (target : Name) : IO (Except String Json) := do
  try
    let env ← importModules #[{ module := target }] {}
    return inventoryJson env target
  catch e =>
    return .error (toString e)

def main (args : List String) : IO UInt32 := do
  match args with
  | [name] =>
    match ← loadInventory name.toName with
    | .ok json =>
      IO.println json.compress
      return 0
    | .error message =>
      IO.eprintln message
      return 1
  | _ =>
    IO.eprintln "usage: envenum <module>"
    return 2
end Proofseam.EnvEnum
