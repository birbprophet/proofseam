import * as Arr from "effect/Array";

import * as C from "../../contract/index.ts";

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

const DECIDABLE_CLASSES = [
  "Decidable",
  "DecidableEq",
  "DecidablePred",
  "DecidableRel",
] as const;

export const OLEAN_IMPORTS = `import Lean.ScopedEnvExtension
import Lean.Meta.Instances
import Lean.Meta.Constructions.CasesOn
import Lean.Meta.Constructions.CasesOnSameCtor
import Lean.Meta.Constructions.CtorElim
import Lean.Meta.Constructions.CtorIdx
import Lean.Meta.Tactic.Simp.SimpTheorems
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InlineAttrs
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.NoncomputableAttr
import Lean.Meta.Tactic.Grind.Extension
import Lean.Meta.MethodSpecs
import Lean.Meta.CongrTheorems
import Lean.Meta.Tactic.Ext
import Lean.Elab.PreDefinition.WF.Eqns`;

export const OLEAN_CHECKS = `open Lean
def allowedEntries : NameSet := NameSet.ofList
  (("${Arr.join(OLEAN_EXTENSIONS, " ")}".splitOn " ").map String.toName)

def derivedClasses : List String :=
  "${Arr.join(DERIVED_CLASSES, " ")}".splitOn " "

def unwrapScoped {α : Type} (e : ScopedEnvExtension.Entry α) : α :=
  match e with
  | .global a | .scoped _ a => a

partial def targetType : Expr → Expr
  | .forallE _ _ b _ | .mdata _ b => targetType b
  | e => e

def matchesClassOn (ci : ConstantInfo) (cls indName : Name) (first := false) : Bool :=
  let t := targetType ci.type
  let args := t.getAppArgs
  let arg := if first then args[0]? else args.back?
  t.getAppFn.constName? == some cls && arg.any (·.getAppFn.constName? == some indName)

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

def isLocalThm (locals : NameMap ConstantInfo) (n : Name) : Bool :=
  match locals.find? n with
  | some (.thmInfo _) => true
  | _ => false

def matchesLocalSimp (locals : NameMap ConstantInfo) (t : Meta.SimpTheorem) (d : Name) : Bool :=
  isLocalThm locals d && !t.keys.isEmpty &&
    match t.proof.constName? with
    | some p => p == d || match p, locals.find? p with
      | .str parent s, some (.thmInfo th) =>
        parent == d && s.startsWith "_simp_" && th.value.getUsedConstants.contains d
      | _, _ => false
    | none => false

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

def matchesWfEqn (locals : NameMap ConstantInfo) (key : Name) (info : Elab.WF.EqnInfo) : Bool :=
  let isLocalDef := fun n => match locals.find? n with
    | some (.defnInfo _) => true
    | _ => false
  match locals.find? key with
  | some (.defnInfo d) =>
    info.declName == key && info.declNames.contains key && info.declNames.all isLocalDef &&
      isLocalDef info.declNameNonRec && info.levelParams == d.levelParams && info.type == d.type
  | _ => false

inductive CongrTransport where
  | eq (lhs rhs hyp : Expr)
  | inst (lhs rhs : Expr)

inductive CongrRhs where
  | exact (e : Expr)
  | cast (target : Expr) (transports : Array CongrTransport)

def findTransport (transports : Array CongrTransport) (start : Nat) (lhs rhs major : Expr) : Option Nat :=
  let matchesStep : CongrTransport → Bool
    | .eq x y eq => lhs == x && rhs == y && major == eq
    | .inst x y =>
      lhs == x && rhs == y &&
        major.isAppOfArity \`Subsingleton.elim 4 &&
        major.getArg! 2 == x && major.getArg! 3 == y
  (transports.extract start transports.size).findIdx? matchesStep |>.map (start + ·)

def isLaterInstRhs (transports : Array CongrTransport) (after : Nat) (e : Expr) : Bool :=
  (transports.extract (after + 1) transports.size).any fun
    | .inst _ y => e == y
    | .eq _ _ _ => false

def peelLams (extra : Array Expr) (minor : Expr) : Option Expr :=
  extra.foldlM (init := minor) fun cur ex =>
    match cur with
    | .lam _ _ b _ => some (b.instantiate1 ex)
    | _ => none

mutual
  partial def matchesCastRhs (transports : Array CongrTransport) (start : Nat) (target : Expr) (e : Expr) : Bool :=
    let fn := e.getAppFn
    let args := e.getAppArgs
    if (fn.constName? == some \`Eq.ndrec || fn.constName? == some \`Eq.rec) && args.size >= 6 then
      match findTransport transports start args[1]! args[4]! args[5]! with
      | none => false
      | some idx =>
        let extra := args.extract 6 args.size
        if extra.all (isLaterInstRhs transports idx) then
          match peelLams extra args[3]! with
          | some inner => matchesCastInner transports (idx + 1) target inner
          | none => false
        else
          false
    else
      false

  partial def matchesCastInner (transports : Array CongrTransport) (start : Nat) (target : Expr) (e : Expr) : Bool :=
    if e == target then
      true
    else
      matchesCastRhs transports start target e
end

partial def matchesCongrShape (parent : Name) (kinds : List Meta.CongrArgKind) (type : Expr) (hetero : Bool)
    (used : Nat := 0) (lhs : Array Expr := #[]) (rhs : Array CongrRhs := #[])
    (transports : Array CongrTransport := #[]) : Bool :=
  let var := fun i => Expr.fvar ⟨.num \`_congr i⟩
  let next := fun (t : Expr) (i : Nat) => match t with
    | .forallE _ d b _ => some (d, b.instantiate1 (var i))
    | _ => none
  let a := var used
  let b := var (used + 1)
  let c := var (used + 2)
  match kinds with
  | [] =>
    let sides := if hetero && type.isAppOfArity \`HEq 4 then some (type.getArg! 1, type.getArg! 3)
      else if !hetero && type.isAppOfArity \`Eq 3 then some (type.getArg! 1, type.getArg! 2)
      else none
    match sides with
    | some (l, r) =>
      l.getAppFn.constName? == some parent && l.getAppFn == r.getAppFn && l.getAppArgs == lhs &&
        r.getAppArgs.size == rhs.size &&
        (r.getAppArgs.zip rhs).all fun (got, want) =>
          match want with
          | .exact e => got == e
          | .cast target ts => matchesCastRhs ts 0 target got
    | none => false
  | kind :: rest =>
    match next type used with
    | none => false
    | some (_, t1) =>
      match kind with
      | .fixed => !hetero && matchesCongrShape parent rest t1 hetero (used + 1) (lhs.push a) (rhs.push (.exact a)) transports
      | .cast => !hetero && matchesCongrShape parent rest t1 hetero (used + 1) (lhs.push a) (rhs.push (.cast a transports)) transports
      | .fixedNoParam => false
      | _ =>
        match next t1 (used + 1) with
        | none => false
        | some (_, t2) =>
          if kind == .subsingletonInst then
            !hetero && matchesCongrShape parent rest t2 hetero (used + 2) (lhs.push a) (rhs.push (.exact b))
              (transports.push (.inst a b))
          else match next t2 (used + 2) with
            | none => false
            | some (h, t3) =>
              let linked := if kind == .eq then
                  h.isAppOfArity \`Eq 3 && h.getArg! 1 == a && h.getArg! 2 == b
                else
                  hetero && h.isAppOfArity \`HEq 4 && h.getArg! 1 == a && h.getArg! 3 == b
              let nextTransports := if kind == .eq then transports.push (.eq a b c) else transports
              linked && matchesCongrShape parent rest t3 hetero (used + 3) (lhs.push a) (rhs.push (.exact b)) nextTransports

def matchesCongrKinds (locals : NameMap ConstantInfo) (key : Name) (kinds : Array Meta.CongrArgKind) : Bool :=
  match key, locals.find? key with
  | .str parent s, some (.thmInfo th) =>
    if s == Meta.congrSimpSuffix then matchesCongrShape parent kinds.toList th.type false
    else s == s!"{Meta.hcongrThmSuffixBasePrefix}{kinds.size}" && matchesCongrShape parent kinds.toList th.type true
  | _, _ => false

def matchesExtEntry (locals : NameMap ConstantInfo) (indNames : NameSet) (e : Meta.Ext.ExtTheorem) : Bool :=
  match locals.find? e.declName with
  | some (.thmInfo th) =>
    let t := targetType th.type
    e.priority == 1000 && t.isAppOfArity \`Eq 3 &&
      match (t.getArg! 0).getAppFn.constName? with
      | some indName => indNames.contains indName && isKeyConst e.keys[0]? indName
      | none => false
  | _ => false

def decidableClasses : List Name :=
  ("${Arr.join(DECIDABLE_CLASSES, " ")}".splitOn " ").map String.toName

def isSafeLocalDef (locals : NameMap ConstantInfo) (n : Name) : Bool :=
  match locals.find? n with
  | some (.defnInfo d) => d.safety == .safe
  | _ => false

def sameCtorParts (n : Name) : Option (Name × Name) :=
  if !n.hasMacroScopes then none
  else match n.eraseMacroScopes with
    | .str (.str ind "match_on_same_ctor") "het" => some (ind, n)
    | .str ind "match_on_same_ctor" => some (ind, n.modifyBase (.str · "het"))
    | _ => none

def matchesSameCtor (locals : NameMap ConstantInfo) (indNames : NameSet) (n : Name) : Bool :=
  match sameCtorParts n with
  | some (ind, _) => indNames.contains ind && isSafeLocalDef locals n
  | none => false

def isSameCtorHet (n : Name) : Bool :=
  (sameCtorParts n).any fun (_, het) => het == n

def matchesDecidableInst (locals : NameMap ConstantInfo) (e : Meta.InstanceEntry) (g : Name) : Bool :=
  match locals.find? g with
  | some ci =>
    isSafeLocalDef locals g && e.attrKind == .global &&
      (targetType ci.type).getAppFn.constName?.any decidableClasses.contains &&
      isKeyConst e.keys[0]? \`Decidable
  | none => false

def refusal (ext : Name) (names : Array Name) (cause : String) : String :=
  s!"{ext} ({cause}: {String.intercalate ", " ((names.toList.take 3).map (·.toString.quote))})"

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
              ((cls == \`LawfulBEq || cls == \`ReflBEq) && matchesClassOn instCi cls ind.name true)) then
          allowedInsts := allowedInsts.insert instName (cls, ind.name)
  let mut denied : List String := []
  for (ext, vals) in data.entries do
    if allowedEntries.contains ext then continue
    match ext.toString with
    | "Lean.Meta.instanceExtension" =>
      let bad := vals.filterMap fun v =>
        let entry : ScopedEnvExtension.Entry Meta.InstanceEntry := unsafeCast v
        let e := unwrapScoped entry
        let ok := entry matches .global _ && e.priority == 1000 &&
          match e.globalName? with
          | some g =>
            !isPrivateName g &&
              e.val.constName? == some g &&
              match allowedInsts.find? g with
              | some (cls, indName) => matchesInstKeys e.keys cls indName
              | none => matchesDecidableInst locals e g
          | none => false
        if ok then none else some (e.globalName?.getD .anonymous)
      unless bad.isEmpty do
        denied := refusal ext bad "not a public derived or Decidable instance of this module" :: denied
    | "Lean.Elab.Term.elabAsElim" =>
      let bad := vals.filterMap fun v =>
        let nm : Name := unsafeCast v
        if allowedElims.contains nm || matchesSameCtor locals indNames nm then none else some nm
      unless bad.isEmpty do
        denied := refusal ext bad "not an eliminator Lean generates for this module" :: denied
    | "Lean.Meta.matcherLikeExt" =>
      let bad := vals.filterMap fun v =>
        let nm : Name := unsafeCast v
        if isSameCtorHet nm && matchesSameCtor locals indNames nm then none else some nm
      unless bad.isEmpty do
        denied := refusal ext bad "not a same-constructor matcher Lean generates for this module" :: denied
    | "Lean.Meta.simpExtension" =>
      let ok := vals.all fun v =>
        let e : Meta.SimpEntry := unwrapScoped (unsafeCast v)
        match e with
        | .thm t =>
          match t.origin with
          | .decl d _ _ =>
            match simpThms.find? d with
            | some (indName, ctor, isInjEq) =>
              t.proof.constName? == some d && matchesSimpKeys t.keys indName ctor isInjEq
            | none => matchesLocalSimp locals t d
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
    | "Lean.Elab.WF.eqnInfoExt" =>
      let ok := vals.all fun v =>
        let (key, info) : Name × Elab.WF.EqnInfo := unsafeCast v
        matchesWfEqn locals key info
      unless ok do denied := ext.toString :: denied
    | "Lean.Meta.congrKindsExt" =>
      let ok := vals.all fun v =>
        let (key, kinds) : Name × Array Meta.CongrArgKind := unsafeCast v
        matchesCongrKinds locals key kinds
      unless ok do denied := ext.toString :: denied
    | "Lean.Meta.Ext.extExtension" =>
      let ok := vals.all fun v =>
        let e : Meta.Ext.ExtTheorem := unwrapScoped (unsafeCast v)
        matchesExtEntry locals indNames e
      unless ok do denied := ext.toString :: denied
    | _ =>
      denied := ext.toString :: denied
  unless denied.isEmpty do
    throw <| IO.userError s!"olean-extension {ms}: {String.intercalate ", " denied.reverse}"

def checkEntries (ms : String) (_data : ModuleData) (_indData : ModuleData) : IO Unit :=
  throw <| IO.userError s!"olean-extension {ms}: entry inspector unavailable"

attribute [implemented_by checkEntriesUnsafe] checkEntries

def checkOleanParts (ms : String) (file : System.FilePath) : IO (Array ModuleData) := do
  let (base, _) ← readModuleData file
  if base.isModule then
    let parts ← readModuleDataParts #[file, ⟨file.toString ++ ".server"⟩, ⟨file.toString ++ ".private"⟩]
    let some (priv, _) := parts.back? | throw <| IO.userError s!"olean-extension {ms}: missing private data"
    for (part, _) in parts do checkEntries ms part priv
    return parts.map (·.1)
  else
    checkEntries ms base base
    return #[base]

def privatePart (ms : String) (parts : Array ModuleData) : IO ModuleData :=
  match parts.back? with
  | some data => pure data
  | none => throw <| IO.userError s!"olean-extension {ms}: missing private data"

def checkOleanFile (ms : String) (file : System.FilePath) : IO ModuleData := do
  privatePart ms (← checkOleanParts ms file)

def sameSimpTheorem (env : Environment) (stored built : Meta.SimpTheorem) : Bool :=
  let statement (e : Environment) (p : Expr) : Option (List Name × Expr) := match p with
    | .const n [] => (e.find? n).map fun ci => (ci.levelParams, ci.type)
    | _ => none
  let name := stored.proof.constName?
  stored.keys == built.keys && stored.perm == built.perm && stored.post == built.post &&
    stored.rfl == built.rfl && stored.backwardRfl == built.backwardRfl &&
    stored.levelParams == built.levelParams &&
    (name == some stored.origin.key) == (built.proof.constName? == some stored.origin.key) &&
    match statement env stored.proof, statement env built.proof with
    | some a, some b => a == b
    | _, _ => false

def rebuildsSimpTheorem (stored : Meta.SimpTheorem) : Meta.MetaM Bool := do
  let .decl d post inv := stored.origin | return false
  let built ← Meta.mkSimpTheoremFromConst d post inv stored.priority
  return built.any (sameSimpTheorem (← getEnv) stored)

unsafe def checkSimpEntriesUnsafe (ms : String) (data : ModuleData) (env : Environment) : IO Unit := do
  for (ext, vals) in data.entries do
    unless ext == \`Lean.Meta.simpExtension do continue
    for v in vals do
      let e : Meta.SimpEntry := unwrapScoped (unsafeCast v)
      let .thm t := e | throw <| IO.userError s!"olean-extension {ms}: Lean.Meta.simpExtension"
      let same ← (((withCurrHeartbeats (rebuildsSimpTheorem t)).run' {} {}).run'
        { fileName := "", fileMap := default } { env }).toIO'
      unless same matches .ok true do
        throw <| IO.userError s!"olean-extension {ms}: Lean.Meta.simpExtension entry for {t.origin.key} differs from the entry Lean builds"

def checkSimpEntries (ms : String) (_data : ModuleData) (_env : Environment) : IO Unit :=
  throw <| IO.userError s!"olean-extension {ms}: entry inspector unavailable"

attribute [implemented_by checkSimpEntriesUnsafe] checkSimpEntries

def rebuildsSameCtor (ind het : Name) : Meta.MetaM Bool := do
  let env ← getEnv
  let base := het.modifyBase Name.getPrefix
  let probe := \`_proofseam.same_ctor
  let probeHet := probe.str "het"
  mkCasesOnSameCtor probe ind
  let built ← getEnv
  let same (stored rebuilt : Name) := match env.find? stored, built.find? rebuilt with
    | some (.defnInfo a), some (.defnInfo b) =>
      a.levelParams == b.levelParams && a.type == b.type &&
        a.value == b.value.replace fun
          | .const n us => if n == probeHet then some (.const het us) else none
          | _ => none
    | _, _ => false
  return same het probeHet && same base probe

def cloneInductive (ind : InductiveVal) : Meta.MetaM ((Name → Name) × (Expr → Expr)) := do
  let cloned := fun (n : Name) => \`_proofseam ++ privateToUserName n
  let members ← ind.all.flatMapM fun n => do
    let ctors := (← getConstInfoInduct n).ctors
    let helpers := ["rec", "casesOn", "ctorIdx", "ctorElimType", "ctorElim"].map n.str
    return n :: (mkCtorIdxName n).str "_impl" :: helpers ++ ctors ++ ctors.map (·.str "elim")
  let names := NameSet.ofList members
  let clone := fun (e : Expr) => e.replace fun
    | .const n us => if names.contains n then some (.const (cloned n) us) else none
    | _ => none
  let types ← ind.all.mapM fun member => do
    let info ← getConstInfoInduct member
    let ctors ← info.ctors.mapM fun ctor =>
      return { name := cloned ctor, type := clone (← getConstInfo ctor).type }
    return { name := cloned member, type := clone info.type, ctors }
  addDecl (.inductDecl ind.levelParams ind.numParams types ind.isUnsafe)
  for i in [:ind.numNested] do
    let n := (mkRecName (cloned ind.all.head!)).appendIndexAfter (i + 1)
    let some info := (← getEnv).toKernelEnv.find? n | throwError "missing nested recursor {n}"
    let recursor ← (← getEnv).addConstAsync n .recursor
    recursor.commitConst recursor.asyncEnv (info? := info)
    recursor.commitCheckEnv recursor.asyncEnv
    setEnv recursor.mainEnv
  compileDecls (ind.all.toArray.map cloned)
  return (cloned, clone)

def rebuildsCtorElims (indName : Name) : Meta.MetaM Bool := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? indName | return false
  let (cloned, clone) ← cloneInductive ind
  let probe := cloned indName
  for build in [mkCasesOn, mkCtorIdx, mkCtorElim] do build probe
  let built ← getEnv
  let helpers := ["casesOn", "ctorIdx", "ctorElimType", "ctorElim"].map indName.str
  let helpers := if ind.ctors.isEmpty then helpers.take 2 else helpers
  let impl := (mkCtorIdxName indName).str "_impl"
  let helpers := if env.contains impl || (Compiler.getImplementedBy? env (mkCtorIdxName indName)).isSome then impl :: helpers else helpers
  return (helpers ++ ind.ctors.map (·.str "elim")).all fun n =>
    match env.find? n, built.find? (cloned n) with
    | some (.defnInfo a), some (.defnInfo b) =>
      a.levelParams == b.levelParams && clone a.type == b.type && clone a.value == b.value &&
        a.safety == b.safety
    | _, _ => false

def rebuildsInstance (stored : ScopedEnvExtension.Entry Meta.InstanceEntry) : Meta.MetaM Bool := do
  let .global entry := stored | return false
  let some g := entry.globalName? | return false
  modifyEnv fun env => Meta.instanceExtension.modifyState env (·.eraseCore g)
  Meta.addInstance g .global 1000
  let some built := (Meta.instanceExtension.getState (← getEnv)).instanceNames.find? g | return false
  return entry.keys == built.keys && entry.val == built.val &&
    entry.synthOrder == built.synthOrder && entry.attrKind == built.attrKind

unsafe def checkGeneratedEntriesUnsafe (ms : String) (data : ModuleData) (env : Environment) : IO Unit := do
  let requireSame (ext n : Name) (rebuilds : Meta.MetaM Bool) : IO Unit := do
    let same ← (((withCurrHeartbeats rebuilds).run' {} {}).run'
      { fileName := "", fileMap := default } { env }).toIO'
    unless same matches .ok true do
      throw <| IO.userError s!"olean-extension {ms}: {ext} entry for {n.toString.quote} differs from the entry Lean builds"
  let mut rebuilt : NameSet := {}
  for (ext, vals) in data.entries do
    if ext == \`Lean.Meta.instanceExtension then
      for v in vals do
        let entry : ScopedEnvExtension.Entry Meta.InstanceEntry := unsafeCast v
        requireSame ext ((unwrapScoped entry).globalName?.getD .anonymous) (rebuildsInstance entry)
    else if ext == \`Lean.Compiler.implementedByAttr then
      for v in vals do
        let (decl, _) : Name × Name := unsafeCast v
        let ind := decl.getPrefix
        unless rebuilt.contains ind do
          requireSame ext decl (rebuildsCtorElims ind)
          rebuilt := rebuilt.insert ind
    else if ext == \`Lean.Meta.matcherLikeExt || ext == \`Lean.Elab.Term.elabAsElim then
      for v in vals do
        let nm : Name := unsafeCast v
        let required := match sameCtorParts nm, nm, env.find? nm.getPrefix with
          | some (ind, het), _, _ => [(het, rebuildsSameCtor ind het), (ind, rebuildsCtorElims ind)]
          | none, .str _ "elim", some (.ctorInfo ctor) => [(ctor.induct, rebuildsCtorElims ctor.induct)]
          | _, _, _ => [(nm, pure false)]
        for (subject, rebuilds) in required do
          if rebuilt.contains subject then continue
          rebuilt := rebuilt.insert subject
          requireSame ext nm rebuilds

def checkGeneratedEntries (ms : String) (_data : ModuleData) (_env : Environment) : IO Unit :=
  throw <| IO.userError s!"olean-extension {ms}: generated entry inspector unavailable"

attribute [implemented_by checkGeneratedEntriesUnsafe] checkGeneratedEntries

def standardAxioms : List Name := [${Arr.join(
  Arr.map(C.STANDARD_KERNEL_AXIOMS, (a) => `\`${a}`),
  ", "
)}]

structure CodeRecord where
  known : Bool := false
  compiled : NameSet := {}
  tagged : NameSet := {}

unsafe def codeRecordUnsafe (data : ModuleData) : CodeRecord := Id.run do
  let mut compiled : NameSet := {}
  let mut tagged : NameSet := {}
  for (ext, vals) in data.entries do
    for v in vals do
      if ext == \`Lean.noncomputableExt then
        tagged := tagged.insert (unsafeCast v : Name)
      else if ext == \`Lean.IR.declMapExt then
        compiled := compiled.insert (unsafeCast v : IR.Decl).name
      else if ext == \`Lean.Compiler.LCNF.baseExt then
        compiled := compiled.insert (unsafeCast v : Compiler.LCNF.Decl .pure).name
      else if ext == \`Lean.Compiler.inlineAttrs then
        let (name, kind) : Name × Compiler.InlineAttributeKind := unsafeCast v
        if kind matches .macroInline then compiled := compiled.insert name
  return { known := true, compiled, tagged }

def codeRecord (_data : ModuleData) : CodeRecord := {}

attribute [implemented_by codeRecordUnsafe] codeRecord

def isTaggedSpec (code : CodeRecord) : Name → Bool
  | .str p s =>
    code.tagged.contains (.str p s) || code.tagged.contains ((Name.str p s).str "_unsafe_rec") ||
      (["_f", "_sunfold"].contains s && isTaggedSpec code p)
  | n => code.tagged.contains n

def isSpecOnly (code : CodeRecord) (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo d =>
    code.known && !code.compiled.contains d.name &&
      ((targetType d.type).isSort || isTaggedSpec code d.name)
  | _ => false

def checkDefinitions (ms : String) (data : ModuleData)
    (lookup : Name → Option ConstantInfo) : IO NameSet := do
  let roots := data.constants.filter fun
    | .defnInfo _ | .opaqueInfo _ => true
    | _ => false
  let mut seen : NameSet := {}
  let mut users : NameMap (List Name) := {}
  let mut todo := roots.toList.map (·.name)
  while let name :: rest := todo do
    todo := rest
    if seen.contains name || name == \`Classical.choice then continue
    seen := seen.insert name
    let some dep := lookup name | throw <| IO.userError s!"unresolved-dependency {ms}: {name}"
    let refs := match dep with
      | .thmInfo th => th.type.getUsedConstantsAsSet
      | _ => dep.getUsedConstantsAsSet
    for ref in refs do
      users := users.insert ref (name :: (users.find? ref).getD [])
      todo := ref :: todo
  let mut choosing : NameSet := {}
  todo := [\`Classical.choice]
  while let name :: rest := todo do
    todo := rest
    for user in (users.find? name).getD [] do
      unless choosing.contains user do
        choosing := choosing.insert user
        todo := user :: todo
  let code := codeRecord data
  for ci in roots do
    if choosing.contains ci.name && !(standardAxioms.contains \`Classical.choice && isSpecOnly code ci) then
      throw <| IO.userError s!"definition-choice {ms}: {ci.name} depends on Classical.choice"
  return choosing
`;
