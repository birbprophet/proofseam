def analyze (envB envH : Environment) (te? : Option Environment) (extM hasBv : Bool) (bSet hSet ch chT ch0 chT0 : NameSet) (bDefs hDefs bThms hThms bAux hN : Array Name)
    (covM : NameMap (Array String)) (bCovM : NameMap (Array Name)) (sActive : Bool) (scope flagged : NameSet) (initial : Array Json) : MetaM (Array Json) := do
  let mut eqD : NameSet := {}
  let mut fs := initial
  let keep (n : Name) : Bool := !sActive || scope.contains n
  let causesOf (eqS deps : NameSet) : Array String := let raw := deps.toList.filter fun x => ch0.contains x && !eqS.contains x && !isCompName envH x && !isIndAux envH x && !isProofAux envH x; (raw.eraseDups.toArray.map toString).qsort (· < ·)
  let pDef (env : Environment) (ls : NameSet) (n : Name) := ls.contains n && !isRecDef env ls n && match env.find? n with | some (.defnInfo _) => true | _ => false
  let classify (env : Environment) (ls : NameSet) (defs : Array Name) := withEnv env do
    let mut predicates : NameSet := {}; let mut values : NameSet := {}; let mut subjects : NameSet := {}; let mut types : NameSet := {}
    for n in defs do
      let ty := (← getConstInfo n).type; let (isPred, isType) ← forallTelescopeReducing ty fun _ r => do let r ← whnf r; pure (r.isProp, r.isSort)
      if isPred && pDef env ls n then predicates := predicates.insert n
      else if isType then types := types.insert n
      else if !env.isProjectionFn n then
        subjects := subjects.insert n
        if !(← whnf ty).isForall && pDef env ls n then values := values.insert n
    return (predicates, values, subjects, types)
  let (predB, valB, subjectsB, typesB) ← classify envB bSet bDefs; let (predH, valH, _, _) ← classify envH hSet hDefs
  let withSubjects {α : Type} [Inhabited α] (b h : Expr) (k : Array Expr → Array Expr → Expr → Expr → MetaM α) : MetaM α := do
    let collect : StateRefT (Array Expr) MetaM Unit := do
      for e in #[b, h] do
        e.forEach fun c => do
          if let .const n _ := c then
            if subjectsB.contains n && !(← get).contains c then modify (·.push c)
    let (_, subjects) ← collect.run #[]; withLocalDeclsD (subjects.map fun c => (c.constName!, fun _ => inferType c)) fun vs => do
      let sub (e : Expr) := e.replace fun c => do guard c.isConst; vs[← subjects.idxOf? c]?
      k vs subjects (sub b) (sub h)
  let baseTacs := if hasBv then tacs else tacsNoBv
  let cmpBody (pred fast : Bool) (ty uB uH : Expr) : MetaM (Bool × Bool) :=
    forallTelescopeReducing ty fun xs _ => do
      let (eB, eH) := (← Core.betaReduce (mkAppN uB xs), ← Core.betaReduce (mkAppN uH xs))
      if pred then withSubjects eB eH fun vs _ b h => do proveImpl te? hasBv vs (← mkForallFVars xs b) (← mkForallFVars xs h)
      else
        let eq ← tryTacs te? (← mkForallFVars xs (← mkEq eB eH)) (if fast then baseTacs.take 5 else baseTacs)
        return (eq, eq)
  let remDefs := bDefs.filter fun d => !hDefs.contains d && !flagged.contains d &&
    !(hSet.contains d && (isGenAux envH extM d || (envH.find? d matches some (.opaqueInfo _) | some (.axiomInfo _))))
  let addDefs := hDefs.filter fun d => !bDefs.contains d && !flagged.contains d
  let mut renDef : NameMap Name := {}
  let mut matchedRem : NameSet := {}
  let mut matchedAdd : NameSet := {}
  let cmpPair (bd hd : Name) (db dh : DefinitionVal) (fast : Bool) := do
    if !canonEq envB envH db.levelParams dh.levelParams db.type dh.type || db.levelParams != [] ||
        isRecDef envB bSet bd || isRecDef envH hSet hd then return none
    let pred := predB.contains bd
    let uB0 ← unfoldCore envB (if pred then predB.contains else pDef envB bSet) 10 db.value
    let uH0 ← unfoldCore envH (if pred then predH.contains else pDef envH hSet) 10 dh.value
    if uH0.getUsedConstants.any fun c => !envB.contains c || (ch.contains c && !eqD.contains c) then return none
    let uB ← if te?.isSome then reduceGround bSet uB0 else pure uB0
    let uH ← if te?.isSome then reduceGround hSet uH0 else pure uH0
    some <$> cmpBody pred fast db.type uB uH
  let mut eqPairs : Array (Name × Name) := #[]
  for bd in remDefs do
    if let some (.defnInfo db) := envB.find? bd then
      for hd in addDefs do
        if matchedRem.contains bd || matchedAdd.contains hd then continue
        if let some (.defnInfo dh) := envH.find? hd then
          if isVisMove bd hd then
            let cov := covM.find? hd |>.getD #[]; let uk := if cov.isEmpty then "UNCOVERED_CHANGE" else "SPEC_CHANGED"
            matchedRem := matchedRem.insert bd; matchedAdd := matchedAdd.insert hd
            match ← cmpPair bd hd db dh false with
            | some (true, true) =>
              renDef := renDef.insert hd bd; eqD := eqD.insert bd
              if keep bd || keep hd then fs := fs.push (mkF bd.toString "def" "REFACTOR_ONLY" "equivalent" "def equivalent" cov #[] none (some hd))
            | r =>
              let (k, dir, msg) := match r with
                | some (true, false) => ("SILENT_WEAKENING", "weaker", "def changed")
                | some (false, true) => (uk, "stronger", "def changed")
                | some _ => (uk, "incomparable", "def changed") | none => (uk, "incomparable", "definition changed")
              if keep bd || keep hd then fs := fs.push (mkF bd.toString "def" k dir msg cov #[] none (some hd))
          else if (isPrivateName bd || !isPrivateName hd) && remDefs.size * addDefs.size <= 36 then
            if (← cmpPair bd hd db dh true) == some (true, true) then
              eqPairs := eqPairs.push (bd, hd)
  for (bd, hd) in eqPairs do
    if matchedRem.contains bd || matchedAdd.contains hd ||
        eqPairs.any (fun (b2, h2) => (b2 == bd && h2 != hd) || (h2 == hd && b2 != bd)) then continue
    matchedRem := matchedRem.insert bd; matchedAdd := matchedAdd.insert hd; renDef := renDef.insert hd bd; eqD := eqD.insert bd
    if keep bd || keep hd then
      fs := fs.push (mkF bd.toString "def" "REFACTOR_ONLY" "equivalent" "def equivalent" (covM.find? hd |>.getD #[]) #[] none (some hd))
  let subRen (e : Expr) : Expr :=
    if renDef.isEmpty then e else e.replace fun | .const n ls => (renDef.find? n).map (mkConst · ls) | _ => none
  let changed := hDefs.filter fun d => ch.contains d && !flagged.contains d && bDefs.contains d
  let pending := changed.foldl NameSet.insert {}
  let deps (n : Name) := (transDeps envH hSet true n).toList.filter pending.contains
  for d in (SCC.scc changed.toList deps).flatten do
    let cov := covM.find? d |>.getD #[]
    let uk := if cov.isEmpty then "UNCOVERED_CHANGE" else "SPEC_CHANGED"
    if let (some (.defnInfo db), some (.defnInfo dh)) := (envB.find? d, envH.find? d) then
      let (dhT, dhV) := (subRen dh.type, subRen dh.value)
      let isDir := ch0.contains d && !(canonEq envB envH db.levelParams dh.levelParams db.type dhT &&
        canonEq envB envH db.levelParams dh.levelParams db.value dhV)
      let orig := some (if isDir then "direct" else "propagated")
      let badC (c : Name) := !renDef.contains c && (!envB.contains c || (ch.contains c && !eqD.contains c))
      if !isDir && !(transDeps envH hSet true d).toList.any badC then
        eqD := eqD.insert d
        if keep d then fs := fs.push (mkF d.toString "def" "REFACTOR_ONLY" "equivalent" "def equivalent" cov #[] none none orig)
        continue
      let cs := if isDir then #[] else causesOf eqD (transDeps envH hSet true d)
      if !canonEq envB envH db.levelParams dh.levelParams db.type dhT || db.levelParams != [] ||
          chT.contains d || isRecDef envB bSet d || isRecDef envH hSet d then
        if keep d then fs := fs.push (mkF d.toString "def" uk "incomparable" "definition changed" cov #[] none none orig cs)
        continue
      if dhT.getUsedConstants.any badC then
        let expand env ls n := !eqD.contains n && pDef env ls n
        let tb ← unfoldCore envB (expand envB bSet) 10 db.type
        let th := subRen (← unfoldCore envH (expand envH hSet) 10 dhT)
        if !(← if th.getUsedConstants.any badC then pure false else isDefEq tb th) then
          if keep d then fs := fs.push (mkF d.toString "def" uk "incomparable" "signature changed" cov #[] none none orig cs)
          continue
      let pred := predB.contains d
      let uB0 ← unfoldCore envB (if pred then predB.contains else pDef envB bSet) 10 db.value
      let uH0 := subRen (← unfoldCore envH (if pred then predH.contains else pDef envH hSet) 10 dhV)
      if uH0.getUsedConstants.any badC then
        if keep d then fs := fs.push (mkF d.toString "def" uk "incomparable" "definition changed" cov #[] none none orig cs)
        continue
      let uB ← if te?.isSome then reduceGround bSet uB0 else pure uB0
      let uH ← if te?.isSome then reduceGround hSet uH0 else pure uH0
      let (fwd, bwd) ← cmpBody pred false db.type uB uH
      if fwd && bwd then
        eqD := eqD.insert d
        if keep d then fs := fs.push (mkF d.toString "def" "REFACTOR_ONLY" "equivalent" "def equivalent" cov #[] none none orig)
      else
        let ls := extractLits uB ++ extractLits uH ++ extractLits db.type
        let wit ← if db.safety != .safe || dh.safety != .safe then pure none
          else if !(← whnf db.type).isForall then
            (·.map fun (b, h) => ("()", b, h)) <$> evalDiff te? uB uH true
          else forallTelescopeReducing db.type fun xs _ => do
            if ← xs.anyM fun x => do isProp (← inferType x) then return none
            searchWitPref xs ls fun tup => do
              evalDiff te? (← Core.betaReduce (mkAppN uB tup)) (← Core.betaReduce (mkAppN uH tup))
        let (k, dir) := if fwd && !bwd then ("SILENT_WEAKENING", "weaker")
          else (uk, if !fwd && bwd then "stronger" else "incomparable")
        if keep d then fs := fs.push (mkF d.toString "def" k dir "def changed" cov #[] wit none orig cs)
  let unsubst (vfs subj : Array Expr) (e : Expr) : Expr :=
    if vfs.isEmpty then e else
      let pairs := vfs.zip subj
      e.replace fun s =>
        match s with
        | .fvar fv =>
          match pairs.find? (fun (v, _) => v.fvarId! == fv) with
          | some (_, c) => some c
          | none => none
        | _ => none
  let ppFlat (e : Expr) : MetaM String := do
    let s := (← ppExpr e).pretty.replace "\n" " "
    let s := String.intercalate "" (s.splitOn "_root_.")
    return s.trimAscii.toString
  let impA (a b : Expr) : Expr := .forallE .anonymous a b .default
  let mkImpHyps (hs : Array Expr) (c : Expr) : Expr := hs.foldr (fun h acc => impA h acc) c
  let hypsEq (a b : Array Expr) : Bool := a.size == b.size && (a.zip b).all fun (x, y) => Expr.eqv x y
  let clauseTacs := ["intros; assumption", "intros; rfl", "intros; omega", "intros; decide", "intros; grind", "intros; simp_all; first | rfl | omega | decide | grind"] ++ (if hasBv then ["intros; bv_decide"] else [])
  let proveClauseGoal (g : Expr) : MetaM Bool := tryTacs te? g clauseTacs
  let clauseImp (vfs : Array Expr) (dxs : Array Expr) (hS hD : Array Expr) (cS cD : Expr) (oOb dOb : Expr) : MetaM Bool := do
    if hypsEq hS hD && Expr.eqv cS cD then return true
    if ← proveClauseGoal (← mkForallFVars vfs (impA oOb dOb)) then return true
    let mut hypsOk := true
    for h in hS do
      if hypsOk && !(← proveClauseGoal (← mkForallFVars vfs (← mkForallFVars dxs (mkImpHyps hD h)))) then hypsOk := false
    if hypsOk && (← proveClauseGoal (← mkForallFVars vfs (← mkForallFVars dxs (mkImpHyps hD (impA cS cD))))) then return true
    proveClauseGoal (← mkForallFVars vfs (← mkForallFVars dxs (mkImpHyps hD cD)))
  let clauseDir (vfs : Array Expr) (dxs : Array Expr) (hB hH : Array Expr) (bc hc : Expr) : MetaM (String × Expr × Expr) := do
    let bOb ← mkForallFVars dxs (mkImpHyps hB bc)
    let hOb ← mkForallFVars dxs (mkImpHyps hH hc)
    if hypsEq hB hH && Expr.eqv bc hc then return ("equivalent", bOb, hOb)
    let fwd ← clauseImp vfs dxs hB hH bc hc bOb hOb
    let bwd ← clauseImp vfs dxs hH hB hc bc hOb bOb
    return (if fwd && bwd then "equivalent" else if fwd then "weaker" else if bwd then "stronger" else "incomparable", bOb, hOb)
  let cmpClause (vfs subj : Array Expr) (dxs : Array Expr) (hB hH : Array Expr) (bc hc : Expr) : MetaM (String × Option (String × String × String)) := do
    let (dir, _, _) ← clauseDir vfs dxs hB hH bc hc
    if dir != "weaker" then return (dir, none)
    let ub (e : Expr) := unsubst vfs subj e
    let bHs ← hB.mapM fun h => unfoldCore envB (pDef envB bSet) 10 (ub h)
    let hHs ← hH.mapM fun h => unfoldCore envH (pDef envH hSet) 10 (ub h)
    let bC ← unfoldCore envB (pDef envB bSet) 10 (ub bc)
    let hC ← unfoldCore envH (pDef envH hSet) 10 (ub hc)
    let ls := extractLits bc ++ extractLits hc ++ bHs.foldl (fun a h => a ++ extractLits h) #[] ++ hHs.foldl (fun a h => a ++ extractLits h) #[]
    let allTrue (hs : Array Expr) (tup : Array Expr) : MetaM (Option Bool) := do
      let mut ok := true
      for h in hs do
        match ← evalProp te? (h.replaceFVars dxs tup) with
        | some true => pure ()
        | some false => ok := false
        | none => return none
      return some ok
    let w ← searchWitPref dxs ls fun tup => do
      match ← allTrue bHs tup, ← allTrue hHs tup with
      | some true, some true =>
        match ← evalProp te? (bC.replaceFVars dxs tup), ← evalProp te? (hC.replaceFVars dxs tup) with
        | some bO, some hO => return if bO != hO then some (toString bO, toString hO) else none
        | _, _ => return none
      | _, _ => return none
    return (dir, w)
  let cmpClauses (vfs subj : Array Expr) (ab ah : Expr) (wholeDir : String) : MetaM (Array Json) := do
    peelClauseBinders ab ah #[] #[] #[] fun dxs hB cb hH ch => do
      let bs := andParts cb
      let hs := andParts ch
      if (bs.size < 2 && hs.size < 2) || max bs.size hs.size > 16 then return #[]
      let hypsSame := hypsEq hB hH
      let mut headFor : Array (Option Nat) := Array.replicate bs.size none
      let mut knownFor : Array (Option String) := Array.replicate bs.size none
      let mut usedH : Array Nat := #[]
      for i in [:bs.size] do
        let mut found := false
        for j in [:hs.size] do
          if !found && !usedH.contains j && Expr.eqv bs[i]! hs[j]! then
            headFor := headFor.set! i (some j); knownFor := knownFor.set! i (if hypsSame then some "equivalent" else none); usedH := usedH.push j; found := true
      if bs.size * hs.size <= 100 then
        for i in [:bs.size] do
          if (headFor[i]!).isNone then
            let mut found := false
            for j in [:hs.size] do
              if !found && !usedH.contains j then
                let (dir, _, _) ← clauseDir vfs dxs hB hH bs[i]! hs[j]!
                if dir == "equivalent" then
                  headFor := headFor.set! i (some j); knownFor := knownFor.set! i (some "equivalent"); usedH := usedH.push j; found := true
      let mut remH : Array Nat := #[]
      for j in [:hs.size] do
        if !usedH.contains j then remH := remH.push j
      let mut out : Array Json := #[]
      let mut dirs : Array String := #[]
      let mut idx := 0
      let mut rIdx := 0
      let mkPair (i : Nat) (bC hC : Expr) (known : Option String) : MetaM (Json × String) := do
        let (dir, w) ← match known with | some d => pure (d, (none : Option (String × String × String))) | none => cmpClause vfs subj dxs hB hH bC hC
        let bs0 ← ppFlat (unsubst vfs subj bC)
        let hs0 ← ppFlat (unsubst vfs subj hC)
        return (mkClause i dir bs0 hs0 w, dir)
      for i in [:bs.size] do
        match headFor[i]! with
        | some j =>
          let (item, dir) ← mkPair idx bs[i]! hs[j]! knownFor[i]!
          out := out.push item; dirs := dirs.push dir; idx := idx + 1
        | none =>
          let hC ← if rIdx < remH.size then do let j := remH[rIdx]!; rIdx := rIdx + 1; pure hs[j]! else pure (mkConst ``True)
          let (item, dir) ← mkPair idx bs[i]! hC none
          out := out.push item; dirs := dirs.push dir; idx := idx + 1
      for k in [:remH.size] do
        if k >= rIdx then
          let (item, dir) ← mkPair idx (mkConst ``True) hs[remH[k]!]! none
          out := out.push item; dirs := dirs.push dir; idx := idx + 1
      let agrees := match wholeDir with
        | "equivalent" => dirs.all fun d => d == "equivalent"
        | "weaker" => dirs.any fun d => d == "weaker" || d == "incomparable"
        | "stronger" => dirs.any fun d => d == "stronger" || d == "incomparable"
        | _ => dirs.any fun d => d != "equivalent"
      return if agrees then out else #[]
  let safeClauses (vfs subj : Array Expr) (ab ah : Expr) (dir : String) : MetaM (Array Json) :=
    try (cmpClauses vfs subj ab ah dir) catch _ => pure #[]
