def transDeps (env : Environment) (ls : NameSet) (sv : Bool) (r : Name) : NameSet := Id.run do
  let step (n : Name) (wv : Bool) : Array Name :=
    let base := localDeps env ls wv n
    match env.find? n with
    | some (.inductInfo ind) =>
      ind.ctors.foldl (fun acc c =>
        if ls.contains c then acc.push c else acc ++ localDeps env ls false c) base
    | _ => base
  let mut vis : NameSet := {}
  let mut q := step r sv
  while !q.isEmpty do
    let k := q.back!
    q := q.pop
    if !vis.contains k then
      vis := vis.insert k
      match env.find? k with
      | some (.defnInfo _) =>
        for d in localDeps env ls true k do if !vis.contains d then q := q.push d
      | some (.inductInfo _) =>
        for d in step k false do if !vis.contains d then q := q.push d
      | some (.ctorInfo _) | some (.recInfo _) | some (.axiomInfo _) | some (.opaqueInfo _) =>
        for d in localDeps env ls false k do if !vis.contains d then q := q.push d
      | _ => pure ()
  return vis
def runMain (hOnly : Bool) (bD hD : String) : IO Unit := do
  let out ← IO.getStdout; let stdin ← IO.getStdin
  let ln : IO String := do return ((← stdin.getLine).replace "\r" "").replace "\n" ""
  let nonce ← ln; let (bMs0, hMs0, sMs0) := (parseMods (← ln), parseMods (← ln), parseMods (← ln))
  let bMs := if bMs0.isEmpty then #[`_PSMod] else bMs0; let hMs := if hMs0.isEmpty then #[`_PSMod] else hMs0
  let sActive := !sMs0.isEmpty
  let request ← ln
  let allowed : Array String ← if request.isEmpty then pure #[] else
    IO.ofExcept (Json.parse request >>= fromJson?)
  let emit (fs uses : Array Json) (bt ht : Json := .mkObj []) : IO Unit := do
    let j := Json.mkObj [("version", .str Lean.versionString), ("findings", .arr fs), ("baseTheorems", bt), ("headTheorems", ht)]
    let result := if uses.isEmpty then j else j.setObjVal! "acceptedAxiomUses" (.arr uses)
    out.putStr s!"PSW:{nonce}:{result.compress}\n"; out.flush
  let sr ← findSysroot; initSearchPath sr
  let sysLib := s!"{sr / "lib" / "lean"}{System.FilePath.pathSeparator}"; let sp ← searchPathRef.get
  let core (d : String) (s : ImportState) (is : Array Import) : IO ImportState := do
    searchPathRef.set ([System.FilePath.mk d] ++ sp)
    return (← withImporting <| (importModulesCore is).run s).2
  let fin (s : ImportState) (is : Array Import) (ex : Bool) : IO Environment :=
    withImporting <| finalizeImport s is {} (leakEnv := false) (loadExts := ex)
  let roots (ms : Array Name) := ms.map fun m => { module := m, importAll := true : Import }
  let load (d : String) (ms : Array Name) (seen : NameSet) (st : ImportState)
      (cached? : Option (Array Import × Environment) := none) := do
    let pre ← try
        let ds ← tgtImps sp d seen ms
        match cached? with
        | some (dsC, eC) =>
          if ds == dsC then pure (some (st, ds, eC))
          else
            let s0 ← core d st ds
            pure (some (s0, ds, ← fin s0 ds false))
        | none =>
          let s0 ← core d st ds
          pure (some (s0, ds, ← fin s0 ds false))
      catch _ => pure none
    let s1 ← core d (pre.map (·.1) |>.getD st) (roots ms)
    return (pre.map (·.1), s1, ← fin s1 (roots ms) false, pre.map fun (_, ds, e) => (ds, e))
  let paths (d : String) (env : Environment) : IO (Array String) := do
    searchPathRef.set ([System.FilePath.mk d] ++ sp)
    env.header.moduleNames.mapM fun m => return (← findOLean m).toString
  let (s0B, sB, bR, pB) ← load bD bMs {} default; let (aB, extB, doneU, hasExtB) ← auditRaw sysLib sp bD {} bR pB
  let shared ← match s0B, pB with
    | some st, some (dsB, e) => try
        if (← paths bD e) != (← paths hD e) then pure none else
        let r@(_, _, hR, pH) ← load hD hMs doneU st (some (dsB, e))
        pure (if closed hR (roots hMs) && pH.all (fun (ds, e) => closed e ds) then some r else none)
      catch _ => pure none
    | _, _ => pure none
  let (_, sH, hR, pH) ← match shared with | some r => pure r | none => load hD hMs doneU default
  let (aH, extH, _, hasExtH) ← auditRaw sysLib sp hD doneU hR pH
  if let some msg := aH <|> aB then emit #[mkF "_PSMod" "axiom" "SILENT_WEAKENING" "weaker" msg] #[]; return
  let extM := extB || extH
  let filt (env : Environment) (ns : Array Name) (p : ConstantInfo → Bool) := do
    let go n := match env.find? n with
      | some ci => pure (p ci && !isGenAux env extM n && !isProofAux env n) | none => pure false
    (·.1) <$> runC env (ns.filterM go)
  let (bN, hN) := (← collectDecls sp bD bMs bR, ← collectDecls sp hD hMs hR)
  let hasBv := hasExtB || hasExtH || envNeedsBv bR bN || envNeedsBv hR hN
  let (envB, envH, te?) ← if hOnly then pure (bR, hR, none) else if extM then do
      unsafe enableInitializersExecution
      searchPathRef.set [sr / "lib" / "lean"]
      let teImps := if hasBv then #[{ module := `Init, importAll := true }, { module := `Std.Tactic.BVDecide }]
        else #[{ module := `Init, importAll := true }]
      let te ← importModules teImps {} (loadExts := true)
      searchPathRef.set sp
      pure (bR, hR, some te)
    else if hasBv then do
      let bv := (roots bMs).push { module := `Std.Tactic.BVDecide }
      let envB ← try
          let s2 ← core bD sB #[{ module := `Std.Tactic.BVDecide }]
          unsafe enableInitializersExecution
          fin s2 bv true
        catch _ =>
          searchPathRef.set ([System.FilePath.mk bD] ++ sp)
          unsafe enableInitializersExecution
          fin sB (roots bMs) true
      searchPathRef.set ([System.FilePath.mk hD] ++ sp)
      unsafe enableInitializersExecution
      pure (envB, ← fin sH (roots hMs) true, none)
    else do
      searchPathRef.set ([System.FilePath.mk bD] ++ sp)
      unsafe enableInitializersExecution
      let envB ← fin sB (roots bMs) true
      searchPathRef.set ([System.FilePath.mk hD] ++ sp)
      unsafe enableInitializersExecution
      pure (envB, ← fin sH (roots hMs) true, none)
  let scope := (collectScope sMs0 envH).foldl (init := collectScope sMs0 envB) NameSet.insert
  let (bSet, hSet) := (bN.foldl NameSet.insert {}, hN.foldl NameSet.insert {})
  let mut ch : NameSet := {}
  let mut chT : NameSet := {}
  for n in hN do
    if let some chI := envH.find? n then
      let impCh := Compiler.getImplementedBy? envB n != Compiler.getImplementedBy? envH n
      let chg := match envB.find? n with | some cb => !ciEqv envB envH cb chI || impCh | none => true
      if chg then
        ch := ch.insert n
        match chI with
        | .inductInfo _ => chT := chT.insert n
        | .ctorInfo c => chT := (chT.insert n).insert c.induct
        | _ => pure ()
  let (ch0, chT0) := (ch, chT)
  let mut revD : NameMap (Array Name) := {}
  for n in hN do for d in localDeps envH hSet true n do
    revD := revD.insert d ((revD.find? d |>.getD #[]).push n)
  let propSet (rev : NameMap (Array Name)) (s0 : NameSet) : NameSet := Id.run do
    let mut vis := s0; let mut q := s0.toArray
    while !q.isEmpty do
      let k := q.back!; q := q.pop
      for nxt in rev.find? k |>.getD #[] do
        if !vis.contains nxt then vis := vis.insert nxt; q := q.push nxt
    return vis
  ch := propSet revD ch; chT := propSet revD chT
  let axCh := Id.run do
    let mut rev := revD
    for n in hN do
      if let some (.ctorInfo c) := envH.find? n then
        rev := rev.insert n ((rev.find? n |>.getD #[]).push c.induct)
    return propSet rev (ch0.foldl (init := chT0) NameSet.insert)
  let (fB, fH) := (filt envB bN, filt envH hN)
  let (bThms, hThms) := (← fB (· matches .thmInfo _), ← fH (· matches .thmInfo _))
  let keep (n : Name) := !sActive || scope.contains n
  let mut findings := #[]
  let mut uses := #[]
  let mut flagged : NameSet := {}
  for n in hN do
    let some ci := envH.find? n | continue
    let axH := (← cAx envH n).filter fun a => !stdAx.contains a
    if isProofAux envH n && !axH.isEmpty then
      let o := proofOwner envH hSet n
      if o != .anonymous && (!keep n || keep o) then
        let ownerAx := (← cAx envH o).filter fun a => !stdAx.contains a
        if axH.all ownerAx.contains then continue
    let axB ← if !axH.isEmpty && bSet.contains n then cAx envB n else pure #[]
    let forbidden (a : Name) := badAx.contains a || (a.toString.splitOn ".").contains "_native"
    let extra := axH.filter fun a => forbidden a || (a != n && (!axB.contains a || axCh.contains a))
    let add (fs : Array Json) (dk msg : String) := if keep n then
      fs.push (mkF n.toString dk "SILENT_WEAKENING" "weaker" msg) else fs
    let (accepted, refused) := extra.partition fun a =>
      allowed.contains a.toString && !forbidden a && bSet.contains a && !axCh.contains a &&
      (envB.find? a matches some (.axiomInfo _))
    if keep n then
      for a in accepted do
        uses := uses.push <| Json.mkObj [("declaration", .str n.toString), ("axiom", .str a.toString)]
    if !refused.isEmpty then
      flagged := flagged.insert n
      let dk := match ci with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "def"
      findings := add findings dk s!"axiom dependency: {String.intercalate ", " (refused.toList.map toString)}"
    match ci with
    | .axiomInfo _ =>
      if !bSet.contains n then findings := add findings "axiom" "new axiom"
      else if axCh.contains n then findings := add findings "axiom" "axiom modified"
    | .opaqueInfo _ =>
      if !hOnly && (envB.find? n).all (!ciEqv envB envH · ci) then
        let dk := if envB.find? n matches some (.thmInfo _) then "theorem" else "def"
        findings := add findings dk "opaque declaration"
    | _ =>
      if !hOnly && Compiler.getImplementedBy? envB n != Compiler.getImplementedBy? envH n then
        flagged := flagged.insert n
        findings := add findings "def" "implemented_by changed"
  if hOnly then
    let visRen := buildVisRen bR hR bN hN bSet hSet
    emit findings uses (thmMap bR bN ({} : NameMap Name) (bThms.filter keep)) (thmMap hR hN visRen (hThms.filter keep))
    return
  let (bDefs, hDefs) := (← fB (· matches .defnInfo _), ← fH (· matches .defnInfo _))
  let bAux := bN.filter fun n => (envB.find? n matches some (.thmInfo _)) &&
    !bThms.contains n && !isProofAux envB n && !isCompName envB n && !isIndAux envB n
  let mkCov {α} [BEq α] (env : Environment) (ls : NameSet) (ts : Array Name) (f : Name → α) := Id.run do
    let mut m : NameMap (Array α) := {}
    for t in ts do for d in transDeps env ls false t do
      let cur := m.find? d |>.getD #[]; let v := f t
      if !cur.contains v then m := m.insert d (cur.push v)
    return m
  let (covM, bCovM) := (mkCov envH hSet hThms toString, mkCov envB bSet bThms id)
  let (fs, _) ← runC envB
    (analyze envB envH te? extM hasBv bSet hSet ch chT ch0 chT0 bDefs hDefs bThms hThms bAux hN covM bCovM sActive scope flagged findings).run'
  emit fs uses

