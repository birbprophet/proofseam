import * as Arr from "effect/Array";

import * as C from "../../contract/index.ts";

export const OLEAN_ENTRIES = `def refusal (ext : Name) (names : Array Name) (cause : String) : String :=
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
