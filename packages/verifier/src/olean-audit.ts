import * as Arr from "effect/Array";
import * as Str from "effect/String";

export const DERIVED_CLASSES = [
  "DecidableEq",
  "Repr",
  "BEq",
  "Inhabited",
  "Hashable",
  "Ord",
  "Nonempty",
  "LawfulBEq",
  "ReflBEq",
  "ToString",
] as const;

export const OLEAN_EXTENSIONS = [
  "Lean.declRangeExt",
  "Lean.docStringExt",
  "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
  "Lean.deprecatedModuleExt",
  "Lean.noncomputableExt",
  "Lean.protectedExt",
  "Lean.auxRecExt",
  "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
  "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
  "Lean.noConfusionExt",
  "Lean.projectionFnInfoExt",
  "_private.Lean.Structure.0.Lean.structureExt",
  "Lean.classExtension",
  "Lean.defeqAttr",
  "Lean.backwardDefeqAttr",
  "Lean.Meta.Match.Extension.extension",
  "Lean.Meta.completionBlackListExt",
  "Lean.Elab.Structural.eqnInfoExt",
  "recExt",
  "reducibilityCore",
  "Lean.IR.declMapExt",
  "Lean.Compiler.inlineAttrs",
  "Lean.Compiler.LCNF.baseExt",
  "Lean.Compiler.LCNF.monoExt",
  "Lean.Compiler.LCNF.monoTypeExt",
  "Lean.Compiler.LCNF.impureSigExt",
  "Lean.Compiler.LCNF.specExtension",
  "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
  "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
  "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
  "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt",
  "_private.Lean.Namespace.0.Lean.namespacesExt",
  "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
  "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
  "_private.Lean.ExtraModUses.0.Lean.extraModUses",
] as const;

export const OLEAN_CODES = [
  "olean-extension",
  "definition-choice",
  "unresolved-dependency",
] as const;

export const oleanFailure = (message: string) =>
  Arr.findFirst(OLEAN_CODES, (code) =>
    Str.startsWith(`uncaught exception: ${code} `)(message)
  );

export const OLEAN_IMPORTS = `import Lean.ScopedEnvExtension
import Lean.Meta.Instances
import Lean.Meta.Tactic.Simp.SimpTheorems
import Lean.Compiler.ImplementedByAttr
import Lean.Meta.Tactic.Grind.Extension
import Lean.Meta.MethodSpecs`;

export const OLEAN_CHECKS = `
def allowedEntries : NameSet := NameSet.ofList
  (("${Arr.join(OLEAN_EXTENSIONS, " ")}".splitOn " ").map String.toName)

def derivedClasses : List String :=
  "${Arr.join(DERIVED_CLASSES, " ")}".splitOn " "

def unwrapScoped {α : Type} (e : ScopedEnvExtension.Entry α) : α :=
  match e with
  | .global a => a
  | .scoped _ a => a

partial def targetType : Expr → Expr
  | .forallE _ _ b _ => targetType b
  | .mdata _ e => targetType e
  | e => e

def matchesClassOn (ci : ConstantInfo) (cls : Name) (indName : Name) : Bool :=
  let t := targetType ci.type
  t.getAppFn.constName? == some cls &&
    match t.getAppArgs.back? with
    | some a => a.getAppFn.constName? == some indName
    | none => false

def matchesLawfulOn (ci : ConstantInfo) (cls : Name) (indName : Name) : Bool :=
  let t := targetType ci.type
  t.getAppFn.constName? == some cls &&
    match t.getAppArgs[0]? with
    | some a => a.getAppFn.constName? == some indName
    | none => false

partial def isInjEqRhs (e : Expr) : Bool :=
  if e.isAppOfArity \`And 2 then
    isInjEqRhs (e.getArg! 0) && isInjEqRhs (e.getArg! 1)
  else if e.isAppOfArity \`Eq 3 then
    (e.getArg! 1).isBVar && (e.getArg! 2).isBVar
  else if e.isAppOfArity \`HEq 4 then
    (e.getArg! 1).isBVar && (e.getArg! 3).isBVar
  else
    false

def isInjEqType (ci : ConstantInfo) (indName : Name) (ctor : Name) : Bool :=
  match ci with
  | .thmInfo _ =>
    let t := targetType ci.type
    t.isAppOfArity \`Eq 3 &&
      t.getArg! 0 == .sort .zero &&
      let lhs := t.getArg! 1
      lhs.isAppOfArity \`Eq 3 &&
        (lhs.getArg! 0).getAppFn.constName? == some indName &&
        (lhs.getArg! 1).getAppFn.constName? == some ctor &&
        (lhs.getArg! 2).getAppFn.constName? == some ctor &&
        isInjEqRhs (t.getArg! 2)
  | _ => false

def isSizeOfSpecType (ci : ConstantInfo) (indName : Name) (ctor : Name) : Bool :=
  match ci with
  | .thmInfo _ =>
    let t := targetType ci.type
    t.isAppOfArity \`Eq 3 &&
      t.getArg! 0 == .const \`Nat [] &&
      let lhs := t.getArg! 1
      lhs.isAppOfArity \`SizeOf.sizeOf 3 &&
        (lhs.getArg! 0).getAppFn.constName? == some indName &&
        (lhs.getArg! 1).getAppFn.constName? == some (indName.str "_sizeOf_inst") &&
        (lhs.getArg! 2).getAppFn.constName? == some ctor
  | _ => false

def isKeyConst (k : Option Meta.DiscrTree.Key) (nm : Name) : Bool :=
  match k with
  | some (.const c _) => c == nm
  | _ => false

def matchesInstKeys (keys : Array Meta.DiscrTree.Key) (cls : Name) (indName : Name) : Bool :=
  if cls == \`DecidableEq then
    isKeyConst keys[0]? \`Decidable &&
      isKeyConst keys[1]? \`Eq &&
      isKeyConst keys[2]? indName
  else
    isKeyConst keys[0]? cls &&
      isKeyConst keys[1]? indName

def matchesSimpKeys (keys : Array Meta.DiscrTree.Key) (indName : Name) (ctor : Name) (isInjEq : Bool) : Bool :=
  let head := if isInjEq then \`Eq else \`SizeOf.sizeOf
  let need := if isInjEq then 2 else 1
  let ctorCount := keys.foldl (init := 0) fun acc k =>
    match k with
    | .const c _ => if c == ctor then acc + 1 else acc
    | _ => acc
  isKeyConst keys[0]? head &&
    isKeyConst keys[1]? indName &&
    ctorCount >= need

def matchesGrindEntry (t : Meta.Grind.EMatchTheorem) (d : Name) (indName : Name) (ctor : Name) (isInjEq : Bool) : Bool :=
  let head := if isInjEq then \`Eq else \`SizeOf.sizeOf
  let symbolsOk := t.symbols.all fun
    | .const s => s == head || s == indName || s == ctor
    | _ => false
  let patsOk := !t.patterns.isEmpty && t.patterns.all fun pat =>
    if isInjEq then
      pat.isAppOfArity \`Eq 3 &&
        (pat.getArg! 0).consumeMData.getAppFn.constName? == some indName &&
        (pat.getArg! 1).consumeMData.getAppFn.constName? == some ctor &&
        (pat.getArg! 2).consumeMData.getAppFn.constName? == some ctor
    else
      pat.isAppOfArity \`SizeOf.sizeOf 3 &&
        (pat.getArg! 0).consumeMData.getAppFn.constName? == some indName &&
        (pat.getArg! 2).consumeMData.getAppFn.constName? == some ctor
  t.proof.constName? == some d && symbolsOk && patsOk

unsafe def checkEntriesUnsafe (ms : String) (data : ModuleData) (indData : ModuleData) : IO Unit := do
  let locals := indData.constants.foldl (init := ({} : NameMap ConstantInfo)) fun m c =>
    m.insert c.name c
  let mut indNames : NameSet := {}
  let mut simpThms : NameMap (Name × Name × Bool) := {}
  let mut allowedElims : NameSet := {}
  let mut allowedInsts : NameMap (Name × Name) := {}
  for ci in indData.constants do
    let .inductInfo ind := ci | continue
    indNames := indNames.insert ind.name
    for ctor in ind.ctors do
      let sizeOfName := ctor.str "sizeOf_spec"
      if let some ts := locals.find? sizeOfName then
        if isSizeOfSpecType ts ind.name ctor then
          simpThms := simpThms.insert sizeOfName (ind.name, ctor, false)
      if let some (.ctorInfo cinfo) := locals.find? ctor then
        if cinfo.numFields > 0 then
          let injName := ctor.str "injEq"
          if let some ti := locals.find? injName then
            if isInjEqType ti ind.name ctor then
              simpThms := simpThms.insert injName (ind.name, ctor, true)
      if ind.ctors.length >= 2 then
        let elimName := ctor.str "elim"
        if let some (.defnInfo _) := locals.find? elimName then
          allowedElims := allowedElims.insert elimName
    if isPrivateName ind.name then continue
    let sizeOfInst := ind.name.str "_sizeOf_inst"
    if let some instCi := locals.find? sizeOfInst then
      if matchesClassOn instCi \`SizeOf ind.name then
        allowedInsts := allowedInsts.insert sizeOfInst (\`SizeOf, ind.name)
    let .str parent short := ind.name | continue
    for clsStr in derivedClasses do
      let instName := Name.mkStr parent s!"inst{clsStr}{short}"
      let cls := clsStr.toName
      if let some instCi := locals.find? instName then
        if !isPrivateName instName &&
            (matchesClassOn instCi cls ind.name ||
              ((cls == \`LawfulBEq || cls == \`ReflBEq) && matchesLawfulOn instCi cls ind.name)) then
          allowedInsts := allowedInsts.insert instName (cls, ind.name)
  let mut denied : List String := []
  for (ext, vals) in data.entries do
    if allowedEntries.contains ext then continue
    match ext.toString with
    | "Lean.Meta.instanceExtension" =>
      let ok := vals.all fun v =>
        let e : Meta.InstanceEntry := unwrapScoped (unsafeCast v)
        e.priority == 1000 &&
          match e.globalName? with
          | some g =>
            !isPrivateName g &&
              e.val.constName? == some g &&
              match allowedInsts.find? g with
              | some (cls, indName) => matchesInstKeys e.keys cls indName
              | none => false
          | none => false
      unless ok do denied := ext.toString :: denied
    | "Lean.Elab.Term.elabAsElim" =>
      let ok := vals.all fun v =>
        let nm : Name := unsafeCast v
        allowedElims.contains nm
      unless ok do denied := ext.toString :: denied
    | "Lean.Meta.simpExtension" =>
      let ok := vals.all fun v =>
        let e : Meta.SimpEntry := unwrapScoped (unsafeCast v)
        match e with
        | .thm t =>
          match t.origin with
          | .decl d _ _ =>
            t.proof.constName? == some d &&
              match simpThms.find? d with
              | some (indName, ctor, isInjEq) => matchesSimpKeys t.keys indName ctor isInjEq
              | none => false
          | _ => false
        | _ => false
      unless ok do denied := ext.toString :: denied
    | "Lean.Compiler.implementedByAttr" =>
      let ok := vals.all fun v =>
        let (decl, impl) : Name × Name := unsafeCast v
        match decl with
        | .str indName "ctorIdx" =>
          indNames.contains indName && impl == decl.str "_impl"
        | _ => false
      unless ok do denied := ext.toString :: denied
    | "Lean.Meta.Grind.grindExt" =>
      let ok := vals.all fun v =>
        let e : Meta.Grind.Entry := unwrapScoped (unsafeCast v)
        match e with
        | .ematch t =>
          match t.origin with
          | .decl d =>
            match simpThms.find? d with
            | some (indName, ctor, isInjEq) => matchesGrindEntry t d indName ctor isInjEq
            | none => false
          | _ => false
        | _ => false
      unless ok do denied := ext.toString :: denied
    | "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr" =>
      let ok := vals.all fun v =>
        let (instName, info) : Name × MethodSpecsAttrData := unsafeCast v
        allowedInsts.contains instName && !info.privateSpecs &&
          (info.clsName == \`BEq || info.clsName == \`Ord ||
            info.clsName == \`LawfulBEq || info.clsName == \`ReflBEq)
      unless ok do denied := ext.toString :: denied
    | _ =>
      denied := ext.toString :: denied
  unless denied.isEmpty do
    throw <| IO.userError s!"olean-extension {ms}: {String.intercalate ", " denied.reverse}"

def checkEntries (ms : String) (_data : ModuleData) (_indData : ModuleData) : IO Unit :=
  throw <| IO.userError s!"olean-extension {ms}: entry inspector unavailable"

attribute [implemented_by checkEntriesUnsafe] checkEntries

def checkOleanFile (ms : String) (file : System.FilePath) : IO ModuleData := do
  let (base, _) ← readModuleData file
  if base.isModule then
    let parts ← readModuleDataParts #[file, ⟨file.toString ++ ".server"⟩, ⟨file.toString ++ ".private"⟩]
    let some (priv, _) := parts.back? | throw <| IO.userError s!"olean-extension {ms}: missing private data"
    for (part, _) in parts do checkEntries ms part priv
    return priv
  else
    checkEntries ms base base
    return base

def checkDefinitions (ms : String) (data : ModuleData)
    (lookup : Name → Option ConstantInfo) : IO Unit := do
  let mut seen : NameSet := {}
  for ci in data.constants do
    unless (match ci with | .defnInfo _ | .opaqueInfo _ => true | _ => false) do continue
    let mut todo := [ci.name]
    while let name :: rest := todo do
      todo := rest
      if seen.contains name then continue
      if name == \`Classical.choice then
        throw <| IO.userError s!"definition-choice {ms}: {ci.name} depends on {name}"
      seen := seen.insert name
      let some dep := lookup name | throw <| IO.userError s!"unresolved-dependency {ms}: {name}"
      let refs := match dep with
        | .thmInfo th => th.type.getUsedConstantsAsSet
        | _ => dep.getUsedConstantsAsSet
      todo := refs.toList ++ todo
`;

export const OLEAN_INSPECTOR = `import Lean.Environment
import Lean.Util.FoldConsts
${OLEAN_IMPORTS}
open Lean
${OLEAN_CHECKS}
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let data ← checkOleanFile "input" "input.olean"
  let env ← importModules (data.imports.map fun i => { i with importAll := true }) {} (loadExts := false)
  let locals := data.constants.foldl (init := ({} : NameMap ConstantInfo)) fun m c => m.insert c.name c
  checkDefinitions "input" data fun name => locals.find? name <|> env.find? name
  IO.println s!"OK:{Lean.versionString}"
`;
