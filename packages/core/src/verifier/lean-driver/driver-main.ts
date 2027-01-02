import * as C from "../../contract/index.ts";
import { UNIVERSALITY } from "./universality.ts";

export const DRV_MAIN_SRC = `${UNIVERSALITY}
def isTypeDef (e : Expr) : Meta.MetaM Bool :=
  withHeartbeatCap 20000000 <| Meta.forallTelescopeReducing e fun _ b => return (← Meta.whnf b).isSort
def isPropDef (e : Expr) : Meta.MetaM Bool :=
  Meta.forallTelescopeReducing e fun _ b => Meta.isProp b
def constKind (env : Environment) : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .defnInfo di =>
    if Meta.isInstanceCore env di.name then "instance"
    else match di.hints with
    | .abbrev => "abbrev"
    | _ => "def"
  | _ => "other"
structure AxiomMemo where
  done : Std.HashMap Name (Array Name) := {}
  busy : Std.HashSet Name := {}
def axiomNode (env : Environment) (c : Name) : IO (Name × List Name × List Expr) := do
  let find (n : Name) : IO ConstantInfo := match env.find? n with
    | some ci => pure ci
    | none => die s!"unresolved-dependency: {n}"
  let block (ind : Name) : IO (Name × List Name × List Expr) := do
    let .inductInfo root ← find ind | die s!"unresolved-dependency: {ind}"
    let mut members : List Name := []
    let mut types : List Expr := []
    for n in root.all do
      let .inductInfo v ← find n | die s!"unresolved-dependency: {n}"
      members := n :: v.ctors ++ members
      types := v.type :: types
      for ctor in v.ctors do types := (← find ctor).type :: types
    return (root.all.head?.getD ind, members, types)
  match ← find c with
  | .inductInfo _ => block c
  | .ctorInfo v => block v.induct
  | .defnInfo v => return (c, [], [v.type, v.value])
  | .thmInfo v => return (c, [], [v.type, v.value])
  | .opaqueInfo v => return (c, [], [v.type, v.value])
  | .axiomInfo v => return (c, [], [v.type])
  | .recInfo v => return (c, [], [v.type])
  | .quotInfo _ => return (c, [], [])
partial def axiomsOf (env : Environment) (memo : IO.Ref AxiomMemo) (c : Name) : IO (Array Name) := do
  if let some axs := (← memo.get).done[c]? then return axs
  let (root, members, exprs) ← axiomNode env c
  if (← memo.get).busy.contains root then die s!"cyclic dependency: {root}"
  memo.modify fun m => { m with busy := m.busy.insert root }
  let mut found : NameSet := match env.find? c with
    | some (.axiomInfo _) => NameSet.empty.insert c
    | _ => {}
  for e in exprs do
    for dep in e.getUsedConstantsAsSet do
      if members.contains dep then continue
      for ax in ← axiomsOf env memo dep do found := found.insert ax
  let axs := found.toArray.qsort Name.lt
  memo.modify fun m => { done := (root :: members).foldl (fun d n => d.insert n axs) m.done, busy := m.busy.erase root }
  return axs
def moduleConsts (env : Environment) (mods : List String) : IO (List (String × Array Name)) :=
  mods.mapM fun ms => match env.getModuleIdx? ms.toName with
    | some idx => pure (ms, env.header.moduleData[idx.toNat]!.constNames)
    | none => die s!"missing {ms}"
def isPublicDecl (env : Environment) (c : Name) : Bool :=
  !c.isInternal && !isPrivateName c && !isIndAux env c
def dependencyUsers (env : Environment) (starts : List Name) : IO (Std.HashMap Name (List Name)) := do
  let mut users : Std.HashMap Name (List Name) := {}
  let mut seen : Std.HashSet Name := {}
  let mut todo := starts
  while let c :: rest := todo do
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    let (_, peers, exprs) ← axiomNode env c
    for dep in exprs.foldl (fun deps e => e.getUsedConstants.toList ++ deps) peers do
      users := users.insert dep (c :: users.getD dep [])
      todo := dep :: todo
  return users
def dependentsOf (users : Std.HashMap Name (List Name)) (targets : List Name) : Std.HashSet Name := Id.run do
  let mut reached : Std.HashSet Name := {}
  let mut todo := targets
  while let c :: rest := todo do
    todo := rest
    for user in users.getD c [] do
      if reached.contains user then continue
      reached := reached.insert user
      todo := user :: todo
  return reached
def fieldOwner (env : Environment) : Name → List Name
  | .str p s => match env.find? p with
    | some (.inductInfo { ctors := [ctor], .. }) => match env.find? ctor with
      | some ci => if ci.type.getForallBinderNames.any (·.toString == s) then [p] else []
      | none => [p]
    | _ => []
  | _ => []
def namedDecls (env : Environment) (declared : List Name) (s : String) : List Name :=
  let exact := if env.contains s.toName then [s.toName] else []
  let found := exact ++ declared.filter fun c => (privateToUserName c).toString == s
  (found ++ found.flatMap (fieldOwner env)).eraseDups
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | "forbid" :: n :: count :: rest =>
    let some k := count.toNat? | die "bad args"
    let (names, mods) := (rest.take k, rest.drop k)
    let env := (← importModules (mods.toArray.map fun m => { module := m.toName, importAll := true }) {} (loadExts := false)).setExporting false
    let declared := (← moduleConsts env mods).flatMap fun (_, cs) => cs.toList
    let own := (← moduleConsts env (mods.filter fun ms => !isMetaModule ms.toName)).flatMap fun (_, cs) => cs.toList
    let theorems := own.filter fun c => isPublicDecl env c && env.find? c matches some (.thmInfo _)
    let users ← dependencyUsers env theorems
    let seams := names.map fun s => (s, namedDecls env declared s)
    IO.println s!"{n}:START:{Lean.versionString}"
    for (s, found) in seams do IO.println s!"{n}:FORBID:{s}:{String.intercalate "," (found.map toString)}"
    let dependents := seams.map fun (s, found) => (s, dependentsOf users found)
    for c in theorems do
      let hits := dependents.filterMap fun (s, reached) => if reached.contains c then some s else none
      IO.println s!"{n}:SEAM:{c}:{String.intercalate "," hits}"
    IO.println s!"{n}:END"
  | "audit" :: n :: mods =>
    let (_, loaded) ← withImporting <| (importModulesCore (mods.toArray.map fun m => { module := m.toName, importAll := true })).run
    let imported := withoutLibraryCode loaded
    let env ← finalizeAudit imported mods (loadExts := false)
    let mut choosing : NameSet := {}
    let mut inspected : List (String × ModuleData) := []
    for ms in mods do
      if isMetaModule ms.toName then continue
      let file ← findOLean ms.toName
      let parts ← checkOleanParts ms file
      let data ← privatePart ms parts
      for part in parts do inspected := (ms, part) :: inspected
      for name in ← checkDefinitions ms data (fun name => env.find? name) do
        choosing := choosing.insert name
    unsafe enableInitializersExecution
    let vacEnv ← finalizeAudit imported mods (loadExts := true)
    for (ms, data) in inspected do checkSimpEntries ms data vacEnv
    for (ms, data) in inspected do checkGeneratedEntries ms data vacEnv
    let allConsts ← moduleConsts env mods
    let modConsts := allConsts.map fun (ms, cs) =>
      if isMetaModule ms.toName then (ms, cs.filter fun c => env.find? c matches some (.axiomInfo _)) else (ms, cs)
    for (ms, cs) in modConsts do
      for c in cs do unless isPlainName c do die s!"olean-extension {ms}: forbidden name {c.toString.quote}"
    let nameSet (groups : List (String × Array Name)) : Std.HashSet Name := groups.foldl (fun s (_, cs) => cs.foldl (·.insert ·) s) {}
    let cSet := nameSet allConsts
    let ownSet := nameSet modConsts
    let derivedSet : Std.HashSet Name := modConsts.foldl (init := {}) fun acc (_, cs) =>
      cs.foldl (init := acc) fun s c => if isDerivedDecl vacEnv cs c then s.insert c else s
    let (opaqueVal, opaqueAll, univEnv) ← runMeta vacEnv do
      let mut oVal : Std.HashSet Name := {}
      let mut oAll : Std.HashSet Name := {}
      for (_, cs) in modConsts do
        for c in cs do
          if isProjectHead vacEnv ownSet derivedSet c then
            if let some (.defnInfo di) := vacEnv.find? c then
              if !(← isTypeDef di.type) then
                oAll := oAll.insert c
                if !(← isPropDef di.type) then
                  oVal := oVal.insert c
                  setIrreducibleAttribute c
      return (oVal, oAll, ← getEnv)
    let refs (e : Expr) := String.intercalate "," (e.getUsedConstantsAsSet.toList.filter ownSet.contains |>.map toString)
    let memo ← IO.mkRef ({} : AxiomMemo)
    IO.println s!"{n}:START:{Lean.versionString}"
    for m in env.header.moduleNames do if !(\`Init).isPrefixOf m then IO.println s!"{n}:MOD:{m}"
    for (ms, cs) in allConsts do
      unless isMetaModule ms.toName do continue
      let mut found : NameSet := {}
      for c in cs do
        let some ci := env.find? c | die s!"missing {c}"
        if ci.isUnsafe || ci.isPartial then continue
        for ax in ← axiomsOf env memo c do found := found.insert ax
      let axs := found.toArray.qsort Name.lt
      for ax in axs do unless isPlainName ax do die s!"olean-extension {ms}: forbidden name {ax.toString.quote}"
      IO.println s!"{n}:META:{ms}:{String.intercalate "," (axs.map toString).toList}"
    for (ms, cs) in modConsts do
      let mut generated : NameSet := {}
      for c in cs do
        let some (.inductInfo ind) := vacEnv.find? c | continue
        if !isPrivateName c && ind.all.head? == some c then
          generated := generated.union (← runMeta vacEnv (generatedHelpers ind))
      for c in cs do
        let some ci := env.find? c | die s!"missing {c}"
        let k := constKind vacEnv ci
        let isDefLike := k == "def" || k == "abbrev" || k == "instance"
        let isAuxDef := isGenAux vacEnv c || (declRangeExt.find? vacEnv c).isNone || (parentIsInstance vacEnv c && derivedSet.contains c)
        let isAuxThm := (declRangeExt.find? vacEnv c).isNone
        if isAuxThm && (isDefLike || k == "theorem") && !isPrivateName c && !c.isInternal then
          unless generated.contains c || (← runMeta vacEnv (isVacuityExempt vacEnv c)) do
            die s!"olean-extension {ms}: missing declaration range for {c}"
        let isPub :=
          if isDefLike then !isPrivateName c && !isAuxDef
          else isPublicDecl env c
        let m1 ← runMeta env do
          if k == "axiom" then countAndsM ci.type
          else if k == "theorem" && isPub && !isAuxThm then propParams ci.type
          else pure 0
        let axs ← if ci.isUnsafe || ci.isPartial then (Lean.collectAxioms (m := ReaderT Environment IO) c).run env else axiomsOf env memo c
        for ax in axs do unless isPlainName ax do die s!"olean-extension {ms}: forbidden name {ax.toString.quote}"
        let (tr, vr, body) := match ci with
          | .thmInfo ti =>
            if isPub then
              (refs ti.type, refs ti.value, "")
            else
              ("", "", "")
          | .defnInfo di =>
            ("", refs di.value, s!"{normExpr c di.type}|{normExpr c di.value}")
          | _ =>
            ("", "", "")
        IO.println s!"{n}:ROW:{ms}:{k}:{if isPub then 1 else 0}:{m1}:'{c}':'{privateToUserName c}':{tr}:{vr}:{String.intercalate "," (axs.map toString).toList}:{body}"
        if k == "theorem" && isPub then
          let (hCount, vStatus, wName) ← runMeta vacEnv (checkVacuity vacEnv cSet c ci)
          let premises ← runMeta vacEnv (survivingPremises vacEnv cSet ci.type)
          let (hCount, vStatus, wName) := match premises with | .arr rs => if hCount == 0 && vStatus == "unconditioned" && !rs.isEmpty then (rs.size, "unwitnessed", "") else (hCount, vStatus, wName) | _ => (hCount, vStatus, wName)
          let univ ← if isAuxThm then pure false else runMeta univEnv (hasGenuineUniversal univEnv ownSet derivedSet opaqueVal opaqueAll ci.type)
          IO.println s!"{n}:PREM:{c}:{premises.compress}"
          IO.println s!"{n}:VAC:{c}:{hCount}:{vStatus}:{wName}:{if univ then "universal" else "groundRfl"}:{if isAuxThm then 1 else 0}:{if derivedSet.contains c then 1 else 0}"
        else if isDefLike then
          let isPropVal ← runMeta vacEnv (isPropDef ci.type)
          let isTypeVal ← runMeta vacEnv (isTypeDef ci.type)
          let isDerived := k == "instance" && derivedSet.contains c
          IO.println s!"{n}:DEFMETA:{c}:{if isPub then 1 else 0}:{if isAuxDef then 1 else 0}:{if isPropVal then 1 else 0}:{if isTypeVal then 1 else 0}:{if isDerived then 1 else 0}:{if choosing.contains c then 1 else 0}"
    IO.println s!"{n}:END"
  | ["replay", n, ms] =>
    let file ← findOLean ms.toName
    let split := (← readModuleData file).1.isModule
    let parts ← readModuleDataParts <|
      if split then #[file, OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file] else #[file]
    let (some (base, _), some (full, _)) := (parts[0]?, parts.back?) | die s!"missing {ms}"
    let env ← withImporting do
      let (_, imported) ← (importModulesCore base.imports).run
      finalizeImport imported base.imports {} (leakEnv := false) (loadExts := false) (isModule := true)
    let mut added : Std.HashMap Name ConstantInfo := {}
    for name in full.constNames, ci in full.constants do added := added.insert name ci
    discard <| env.toKernelEnv.replay added
    IO.println s!"{n}:REPLAYED:{ms}"
  | "build" :: n :: rest =>
    let (loc, fullStd, prior, mods) ← match rest with
      | "--after" :: loc :: fullStd :: count :: rest =>
        let (some loc, some count) := (loc.toNat?, count.toNat?) | die "bad args"
        pure (loc, fullStd == "std", rest.take count, rest.drop count)
      | mods => pure (0, false, [], mods)
    let opts := Options.empty.setBool \`autoImplicit false |>.setBool \`relaxedAutoImplicit false |>.setBool \`warningAsError true |>.setBool \`Elab.async false
    let mut built : List Name := prior.map String.toName; let mut tot := loc; let mut stdFull := fullStd
    for m in mods do
      let rel := m.replace "." "/"; let p := s!"{rel}.lean"; let src ← IO.FS.readFile p; let ic := Parser.mkInputContext src p; let (hdr, ps, msgs) ← Parser.parseHeader ic
      chkMsg msgs (msgs.hasErrors || ps.recovering) "header parse error"
      let hs := hdr.raw; if !hs[1]!.isNone then die "prelude forbidden"
      for imp in hs[2]!.getArgs do
        let im := imp[4]!.getId
        if !imp[1]!.isNone then die "meta import forbidden"
        else if !imp[4]!.isIdent || im.isAnonymous || !imp[5]!.isNone || (!stdOk im && !built.contains im) then die s!"unaudited import {im}"
        if im == \`Std then stdFull := true
      let mut st : Std.HashSet Nat × Array String := (← chk ic hs {}, #[]); unsafe enableInitializersExecution
      let (env, msgs) ← processHeader hdr opts msgs ic (leakEnv := true) (mainModule := m.toName); chkMsg msgs msgs.hasErrors "import error"
      for im in env.header.moduleNames do if !stdTransOk im && !metaImportOk im && !built.contains im && !(stdFull && (\`Std).isPrefixOf im) then die s!"unaudited import {im}"
      let mut cs := Command.mkState env msgs opts; let mut ps := ps
      repeat
        let sc := cs.scopes.head!; let cpos := ps.pos; let (cmd, ps', msgs') := Parser.parseCommand ic { env := cs.env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls } ps cs.messages
        chkMsg msgs' (msgs'.hasErrors || ps'.recovering) "parse error"; st ← chkCmd ic cmd st
        if tot + st.1.size > ${String(C.DEFAULT_DE_BRUIJN_BUDGET_LOC)} then die s!"TCB LOC {tot + st.1.size} exceeds budget"
        ps := ps'; cs := { cs with messages := msgs' }; if cmd.isOfKind \`Lean.Parser.Command.eoi then break
        match ← EIO.toIO' ((Command.elabCommandTopLevel cmd { cmdPos := cpos, fileName := p, fileMap := ic.fileMap, snap? := none, cancelTk? := none }).run cs) with | .error e => die (← e.toMessageData.toString) | .ok (_, cs') => cs := cs'
        chkMsg cs.messages cs.messages.hasErrors "elab error"
      chkMsg cs.messages (cs.messages.toList.any fun m => m.severity == .error || m.severity == .warning) "warning"
      for (c, _) in cs.env.constants.map₂.toList do unless isPlainName c do die s!"forbidden name {c.toString.quote}"
      let auxs := cs.env.constants.map₂.toList.filterMap fun (c, _) => if isGenAux cs.env c then some c.toString else none
      writeModule cs.env s!"{rel}.olean"; built := m.toName :: built; tot := tot + st.1.size
      IO.println s!"{n}:MODLOC:{m}:{st.1.size}:{String.intercalate "," st.2.toList}:{String.intercalate "," auxs}"
    IO.println s!"{n}:DRV:{Lean.versionString}:{tot}"
  | _ => die "bad args"`;
