  let cmpThm (psB psH : List Name) (tb0 th : Expr) (dB dH' : NameSet) (weakWitOnly : Bool := false) := do
    let chD := (dB.toList ++ dH'.toList).filter fun d => ch.contains d && !eqD.contains d
    let (tb, th1, allowFwd, allowBwd) :=
      if psB.length == psH.length then (tb0, if psB == psH then th else th.instantiateLevelParams psH (psB.map .param), true, true)
      else if !psB.isEmpty && psH.isEmpty then (tb0.instantiateLevelParams psB (psB.map fun _ => .zero), th, true, false)
      else if psB.isEmpty && !psH.isEmpty then (tb0, th.instantiateLevelParams psH (psH.map fun _ => .zero), false, true)
      else (tb0, th, false, false)
    let unf := chD.eraseDups.toArray.map toString
    if !allowFwd && !allowBwd then
      return { kind := "SPEC_CHANGED", dir := "unknown", unf := unf, wit := none, clauses := #[] }
    let compare (concrete : Bool) (dirOverride : Option String := none) : MetaM CmpOut := do
      let expand (p v : NameSet) (n : Name) := p.contains n || (concrete && v.contains n)
      let uB0 ← unfoldCore envB (expand predB valB) 10 tb
      let uH0 := subRen (← unfoldCore envH (expand predH valH) 10 th1)
      let uB ← if te?.isSome then reduceGround bSet uB0 else pure uB0
      let uH ← if te?.isSome then reduceGround hSet uH0 else pure uH0
      withSubjects uB uH fun vfs subj ab ah => do
        if (ab.getUsedConstants ++ ah.getUsedConstants).any chD.contains ||
            ah.getUsedConstants.any (!envB.contains ·) then
          return { kind := "SPEC_CHANGED", dir := "unknown", unf := unf, wit := none, clauses := #[] }
        let (fwd0, bwd0) ← proveImpl te? hasBv vfs ab ah
        let (fwd, bwd) := (allowFwd && fwd0, allowBwd && bwd0)
        if (uB.getUsedConstants ++ uH.getUsedConstants).any chD.contains && (!fwd || bwd) then
          return { kind := "SPEC_CHANGED", dir := "unknown", unf := unf, wit := none, clauses := #[] }
        if fwd && bwd then do
          let clauses ← safeClauses vfs subj ab ah "equivalent"
          return { kind := "REFACTOR_ONLY", dir := "equivalent", unf := unf, wit := none, clauses := clauses }
        let wk := fwd && !bwd
        let w ← if weakWitOnly && !wk then pure none else do
          let ls := extractLits ab ++ extractLits ah
          let vfIds := vfs.map Expr.fvarId!
          let hasVf (e : Expr) := (e.find? fun s => s.isFVar && vfIds.contains s.fvarId!).isSome
          peelMatch ab ah fun dxs pb cb ph ch => do
            if dxs.isEmpty then return none
            for (p1, p2, tag) in #[
              (pb, ph, "precondition="),
              (Expr.forallE .anonymous pb cb .default, Expr.forallE .anonymous ph ch .default, "")
            ] do
              if !hasVf p1 && !hasVf p2 then
                if let some x ← searchWitPref dxs ls fun tup => do
                  match ← evalProp te? (p1.replaceFVars dxs tup), ← evalProp te? (p2.replaceFVars dxs tup) with
                  | some b, some h => return if b != h then some (s!"{tag}{b}", s!"{tag}{h}") else none
                  | _, _ => return none then return some x
            return none
        let dir := if wk then "weaker" else if !fwd && bwd then "stronger" else "incomparable"
        let clauses ← safeClauses vfs subj ab ah (dirOverride.getD dir)
        return {
          kind := if wk then "SILENT_WEAKENING" else "SPEC_CHANGED",
          dir := dir, unf := unf, wit := w, clauses := clauses }
    if canonEq envB envH psB psH tb0 th && chD.isEmpty then
      let clauses ←
        if hasConjConclusion tb || hasConjConclusion th1 then
          try (do let r ← compare false (some "equivalent"); pure r.clauses)
          catch _ => pure #[]
        else pure #[]
      return { kind := "REFACTOR_ONLY", dir := "equivalent", unf := #[], wit := none, clauses := clauses }
    let result ← compare false
    if result.dir == "unknown" && chD.any (fun d => valB.contains d || valH.contains d) then
      let concrete ← compare true
      if concrete.dir == "weaker" then return concrete
    return result
  let mut preserved : NameSet := {}
  for t in hThms do
    if !bThms.contains t || flagged.contains t then continue
    if let (some (.thmInfo tb), some (.thmInfo th)) := (envB.find? t, envH.find? t) then
      let (dB, dH) := (transDeps envB bSet false t, transDeps envH hSet false t)
      let thSub := subRen th.type
      let sameSig := canonEq envB envH tb.levelParams th.levelParams tb.type thSub
      if sameSig && Expr.eqv tb.value th.value && !(dB.toList ++ dH.toList).any ch.contains then
        preserved := preserved.insert t; continue
      let orig := some (if sameSig then "propagated" else "direct")
      let cs := if sameSig then causesOf eqD (dH.foldl (init := dB) NameSet.insert) else #[]
      if (dB.toList ++ dH.toList).any chT.contains then
        let hasPropF (ty : Expr) : MetaM Bool := forallTelescope ty fun xs _ => xs.anyM fun x => do isProp (← inferType x)
        let mut launder := false
        for c in dH.toList do
          if !bSet.contains c && chT.contains c then
            if let some (.inductInfo ind) := envH.find? c then
              for cn in ind.ctors do
                if let some (.ctorInfo ci) := envH.find? cn then
                  if ← hasPropF ci.type then launder := true
        let (k, dir, msg) := if launder then ("SILENT_WEAKENING", "weaker", "parameter-laundered assumption via new structure")
          else ("UNCOVERED_CHANGE", "incomparable", "type changed")
        if keep t then fs := fs.push (mkF t.toString "theorem" k dir msg #[] #[] none none orig cs)
        continue
      let dH' := dH.foldl (init := ({} : NameSet)) fun acc n => acc.insert (renDef.find? n |>.getD n)
      let cr ← cmpThm tb.levelParams th.levelParams tb.type thSub dB dH' false
      let (k, dir, unf, w) := (cr.kind, cr.dir, cr.unf, cr.wit)
      if k == "REFACTOR_ONLY" || dir == "stronger" then preserved := preserved.insert t
      let msg := if k == "REFACTOR_ONLY" then "theorem equivalent"
        else if k == "SILENT_WEAKENING" then
          if unf.isEmpty then "head weaker than base" else s!"weakened via {String.intercalate ", " unf.toList}"
        else if dir == "stronger" then "head stronger than base" else "theorem diverged"
      if keep t then fs := fs.push (mkF t.toString "theorem" k dir msg #[] unf w none orig (if k == "REFACTOR_ONLY" then #[] else cs) cr.clauses)
  let addT := hThms.filter fun t => !bThms.contains t && !flagged.contains t
  let missing := bThms.filter fun t => !hThms.contains t && !flagged.contains t &&
    !(hSet.contains t && (envH.find? t matches some (.opaqueInfo _) | some (.axiomInfo _)))
  let missingMeta : Array MissMeta := missing.filterMap fun t =>
    match envB.find? t with
    | some (.thmInfo tb) =>
      let deps := transDeps envB bSet false t
      let hasChDep := deps.toList.any fun d => ch.contains d && !eqD.contains d
      let hasSubj := deps.toList.any subjectsB.contains
      let canonKey := if hasChDep then none else (canonExpr envB tb.levelParams tb.type true).map fun s => s!"{tb.levelParams.length}:{s}"
      some { name := t, val := tb, deps, hasChDep, hasSubj, canonKey }
    | _ => none
  let addMeta : Array AddMeta := addT.filterMap fun n =>
    match envH.find? n with
    | some (.thmInfo th) =>
      let thSub := subRen th.type
      let target := transDeps envH hSet false n
      let target' := target.foldl (init := ({} : NameSet)) fun acc x => acc.insert (renDef.find? x |>.getD x)
      let hasChDep := target'.toList.any fun d => ch.contains d && !eqD.contains d
      let canonKey := if hasChDep then none else (canonExpr envH th.levelParams thSub true).map fun s => s!"{th.levelParams.length}:{s}"
      some { name := n, val := th, thSub, target', hasChDep, canonKey }
    | _ => none
  let evalPair (m : MissMeta) (a : AddMeta) : MetaM (Option (Name × Name × String × Json)) := do
    let cr ← cmpThm m.val.levelParams a.val.levelParams m.val.type a.thSub m.deps a.target' true
    let (k, d, unf, w) := (cr.kind, cr.dir, cr.unf, cr.wit)
    if d == "weaker" && m.hasSubj &&
        !m.deps.toList.any (fun s => subjectsB.contains s && a.target'.contains s) then return none
    let proof ← match d with
      | "equivalent" => pure "base and head imply each other"
      | "stronger" => pure "head implies base"
      | "weaker" => pure "base implies head"
      | _ => return none
    return some (m.name, a.name, d, mkF m.name.toString "theorem" k d proof #[] unf w (some a.name) (some "direct") #[] cr.clauses)
  let mut resolved : NameSet := {}
  let mut taken : NameSet := {}
  let resolveCands (cands : Array (Name × Name × String × Json)) (ms : Array Name)
      (res0 tak0 pres0 : NameSet) (fs0 : Array Json) : NameSet × NameSet × NameSet × Array Json := Id.run do
    let mut res := res0
    let mut tak := tak0
    let mut pres := pres0
    let mut out := fs0
    for direction in #["equivalent", "stronger", "weaker"] do
      let edges := cands.filter fun (t, n, d, _) => d == direction && !res.contains t && !tak.contains n
      for t in ms do
        let matchesFor := edges.filter (·.1 == t)
        if matchesFor.isEmpty then continue
        res := res.insert t
        for (_, n, _, _) in matchesFor do tak := tak.insert n
        if let #[(_, n, d, finding)] := matchesFor then
          if !(edges.any fun (other, dest, _, _) => dest == n && other != t) then
            if d == "equivalent" || d == "stronger" then pres := pres.insert t
            if keep t || keep n then out := out.push finding
            continue
        let names := (matchesFor.map (·.2.1.toString)).qsort (· < ·)
        if keep t then out := out.push (mkF t.toString "theorem" "SPEC_CHANGED" "unknown" s!"ambiguous rename: {String.intercalate ", " names.toList}")
    return (res, tak, pres, out)
  if missing.size * addT.size <= 36 then
    let mut candidates : Array (Name × Name × String × Json) := #[]
    for m in missingMeta do
      for a in addMeta do
        if !isPrivateName m.name && isPrivateName a.name then continue
        if let some cand ← evalPair m a then
          candidates := candidates.push cand
    let visCands := candidates.filter fun (t, n, _, _) => isVisMove t n
    let (r0, t0, p0, f0) := resolveCands visCands missing resolved taken preserved fs
    let (r1, t1, p1, f1) := resolveCands candidates missing r0 t0 p0 f0
    resolved := r1; taken := t1; preserved := p1; fs := f1
  else
    let mut addByVis : Std.HashMap Name (Array AddMeta) := {}
    for a in addMeta do
      let k := privateToUserName a.name
      addByVis := addByVis.insert k ((addByVis.getD k #[]).push a)
    let mut visCandidates : Array (Name × Name × String × Json) := #[]
    for m in missingMeta do
      if !isPrivateName m.name || resolved.contains m.name then continue
      let u := privateToUserName m.name
      let pm := privMod m.name
      let mut visCands := addByVis.getD u #[]
      if pm != .anonymous && (pm ++ u) != u then
        visCands := visCands ++ addByVis.getD (pm ++ u) #[]
      for a in visCands do
        if isVisMove m.name a.name then
          if let some cand ← evalPair m a then
            visCandidates := visCandidates.push cand
    let (r0, t0, p0, f0) := resolveCands visCandidates (missingMeta.map (·.name)) resolved taken preserved fs
    resolved := r0; taken := t0; preserved := p0; fs := f0
    let mut addByKey : Std.HashMap String (Array AddMeta) := {}
    for a in addMeta do
      if taken.contains a.name then continue
      if let some k := a.canonKey then
        addByKey := addByKey.insert k ((addByKey.getD k #[]).push a)
    let mut missCounts : Std.HashMap String (Nat × Nat) := {}
    for m in missingMeta do
      if resolved.contains m.name then continue
      if let some k := m.canonKey then
        let (pu, pr) := missCounts.getD k (0, 0)
        missCounts := missCounts.insert k (if isPrivateName m.name then (pu, pr + 1) else (pu + 1, pr))
    for m in missingMeta do
      if resolved.contains m.name then continue
      if let some k := m.canonKey then
        let matchesFor := (addByKey.getD k #[]).filter fun a => isPrivateName m.name || !isPrivateName a.name
        if matchesFor.isEmpty then continue
        resolved := resolved.insert m.name
        for a in matchesFor do taken := taken.insert a.name
        let (pu, pr) := missCounts.getD k (0, 0)
        if let #[a] := matchesFor then
          let inDeg := if isPrivateName a.name then pr else pu + pr
          if inDeg == 1 then
            preserved := preserved.insert m.name
            if keep m.name || keep a.name then
              fs := fs.push (mkF m.name.toString "theorem" "REFACTOR_ONLY" "equivalent" "base and head imply each other" #[] #[] none (some a.name))
            continue
        let names := (matchesFor.map (·.name.toString)).qsort (· < ·)
        if keep m.name then fs := fs.push (mkF m.name.toString "theorem" "SPEC_CHANGED" "unknown" s!"ambiguous rename: {String.intercalate ", " names.toList}")
    let remMissing := missingMeta.filter fun m => !resolved.contains m.name
    let remAddT := addMeta.filter fun a => !taken.contains a.name
    if remMissing.size * remAddT.size <= 36 then
      let mut candidates : Array (Name × Name × String × Json) := #[]
      for m in remMissing do
        for a in remAddT do
          if !isPrivateName m.name && isPrivateName a.name then continue
          if let some cand ← evalPair m a then
            candidates := candidates.push cand
      let (r1, t1, p1, f1) := resolveCands candidates (remMissing.map (·.name)) resolved taken preserved fs
      resolved := r1; taken := t1; preserved := p1; fs := f1
  for t in missing do
    if !resolved.contains t && keep t then fs := fs.push (mkF t.toString "theorem" "SILENT_WEAKENING" "removed" "theorem removed")
  for t in addT do
    if !taken.contains t && keep t then fs := fs.push (mkF t.toString "theorem" "SPEC_CHANGED" "added" "new theorem")
  for d in remDefs do
    if matchedRem.contains d || isPrivateName d || !keep d then continue
    let bCov := bCovM.find? d |>.getD #[]
    if (predB.contains d || typesB.contains d) && !bCov.isEmpty && bCov.all preserved.contains then continue
    fs := fs.push (mkF d.toString "def" (if bCov.isEmpty then "UNCOVERED_CHANGE" else "SPEC_CHANGED") "removed" "definition removed" (bCov.map toString))
  for d in addDefs do
    if matchedAdd.contains d || isPrivateName d || !keep d then continue
    fs := fs.push (mkF d.toString "def" "REFACTOR_ONLY" "added" "new definition")
  for t in bAux do
    if (!hSet.contains t || ch0.contains t) && keep t then
      fs := fs.push (mkF t.toString "theorem" "SILENT_WEAKENING" "incomparable" "auxiliary theorem changed")
  for n in hN do
    if (envH.find? n matches some (.inductInfo _)) && bSet.contains n && chT.contains n && !isGenAux envH extM n && keep n then
      let isDir := chT0.contains n; let orig := some (if isDir then "direct" else "propagated")
      let cs := if isDir then #[] else causesOf eqD (transDeps envH hSet true n)
      fs := fs.push (mkF n.toString "inductive" "UNCOVERED_CHANGE" "incomparable" "type changed" #[] #[] none none orig cs)
    if bSet.contains n && ch0.contains n && isGenAux envH extM n && keep n &&
        (!isGenAux envB extM n || (!isProofAux envH n && !hasCompSeg (privateToUserName n) &&
          !ch.contains n.getPrefix && !ch.contains (auxOwner envB n))) then
      fs := fs.push (mkF n.toString "def" "SILENT_WEAKENING" "weaker" "generated aux changed")
  return fs
def isBvName : Name → Bool
  | .str .anonymous s =>
    s == "BitVec" || s == "Bool" || s == "UInt8" || s == "UInt16" || s == "UInt32" ||
      s == "UInt64" || s == "USize" || s == "Int8" || s == "Int16" || s == "Int32" ||
      s == "Int64" || s == "ISize"
  | .str (.str .anonymous "Std") "Sat" => true
  | .str (.str (.str .anonymous "Std") "Tactic") "BVDecide" => true
  | .str p _ => isBvName p
  | _ => false
def envNeedsBv (env : Environment) (ns : Array Name) : Bool := Id.run do
  let exprHasBv (e : Expr) : Bool := e.getUsedConstants.any isBvName
  for n in ns do
    if isBvName n then return true
    if let some ci := env.find? n then
      if exprHasBv ci.type then return true
      for c in ci.type.getUsedConstants do
        if let some dep := env.find? c then if exprHasBv dep.type then return true
      if let .defnInfo d := ci then
        if exprHasBv d.value then return true
        for c in d.value.getUsedConstants do
          if let some dep := env.find? c then if exprHasBv dep.type then return true
  return false

