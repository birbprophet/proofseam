export const UNIVERSALITY = `partial def countAndsM (e : Expr) : Meta.MetaM Nat := Meta.forallTelescopeReducing e fun _ b => do
  let b ← Meta.whnf b; if b.isAppOfArity \`And 2 then return (← countAndsM b.appFn!.appArg!) + (← countAndsM b.appArg!) else pure 1
def propParams (t : Expr) : Meta.MetaM Nat := Meta.forallTelescopeReducing t fun xs _ => do
  let mut n := 0
  for i in [:xs.size] do
    let bt ← Meta.whnf (← Meta.inferType xs[i]!); let dep := (xs.extract 0 i).any fun p => bt.containsFVar p.fvarId!
    if (← Meta.forallTelescopeReducing bt fun _ b => return (← Meta.whnf b) == .sort .zero) || ((← Meta.isProp bt) && (!dep || bt.isForall)) then n := n + 1
  return n
partial def normExpr (self : Name) : Expr → String
  | .bvar i => s!"B{i}"
  | .sort u => s!"S({u})"
  | .const n ls => s!"C({if n == self then \`_self else n},{ls})"
  | .app f a => s!"A({normExpr self f},{normExpr self a})"
  | .lam _ t b _ => s!"L({normExpr self t},{normExpr self b})"
  | .forallE _ t b _ => s!"F({normExpr self t},{normExpr self b})"
  | .letE _ t v b _ => s!"E({normExpr self t},{normExpr self v},{normExpr self b})"
  | .lit (.natVal n) => s!"N{n}"
  | .lit (.strVal s) => s!"Q{s.toUTF8.toList}"
  | .mdata _ e => normExpr self e
  | .proj n i e => s!"P({n},{i},{normExpr self e})"
  | _ => "?"
def parentIsInstance (env : Environment) : Name → Bool
  | .str p _ => Meta.isInstanceCore env p
  | _ => false
def isDerivedDecl (env : Environment) (cs : Array Name) (c : Name) : Bool :=
  match declRangeExt.find? env c with
  | none => true
  | some r => cs.any fun p =>
    match env.find? p, declRangeExt.find? env p with
    | some (.inductInfo _), some q =>
      Position.lt q.range.pos r.range.pos && !Position.lt q.range.endPos r.range.endPos
    | _, _ => false
def survivingPremises (env : Environment) (cSet : Std.HashSet Name) (type : Expr) : Meta.MetaM Json := do
  let mut seen : Std.HashSet String := {}
  let mut rows : Array Json := #[]
  for (part, branch, places) in ← conclusionTypes type do
    let found ← premiseTelescope part fun _ _ all claims => do
      let mut found : Array (String × String × String) := #[]
      for xs in ← premiseSets all claims do
        for x in xs do
          let xt ← instantiateMVars (← Meta.inferType x)
          if ← isKnownInhabited env cSet xt then continue
          let some i := all.findIdx? (· == x) | throwError "unplaced premise"
          let closed ← Meta.mkForallFVars (all.extract 0 i) xt
          if closed.hasFVar || closed.hasMVar then throwError "unresolved premise"
          let binder := (← x.fvarId!.getUserName).eraseMacroScopes.toString
          found := found.push (binder, (← Meta.ppExpr xt).pretty 100000, s!"{places.getD i s!"{branch}{i}"}:{normExpr .anonymous closed}")
      return found
    for (binder, text, raw) in found do
      if seen.contains raw then continue
      seen := seen.insert raw
      rows := rows.push (.arr #[binder, text, raw])
  return .arr rows
def usesAnyFVar (s : Std.HashSet FVarId) (e : Expr) : Bool :=
  e.hasFVar && e.hasAnyFVar s.contains
def withOpaqueProjectKeep (opaqueSet : Std.HashSet Name) (x : Meta.MetaM α) : Meta.MetaM α :=
  Meta.withDefault <|
    Meta.withCanUnfoldPred
      (fun cfg ci => if opaqueSet.contains ci.name then pure false else Meta.canUnfoldDefault cfg ci)
      x
def withOpaqueProject (opaqueSet : Std.HashSet Name) (x : Meta.MetaM α) : Meta.MetaM α :=
  Meta.withFreshCache (withOpaqueProjectKeep opaqueSet x)
def defEqOpaque (opaqueSet : Std.HashSet Name) (a b : Expr) : Meta.MetaM Bool :=
  withOpaqueProjectKeep opaqueSet <| Meta.withNewMCtxDepth <|
    withHeartbeatCap 400000 (Meta.isDefEq a b)
def whnfOpaque (opaqueSet : Std.HashSet Name) (e : Expr) : Meta.MetaM Expr :=
  withOpaqueProjectKeep opaqueSet <| Meta.whnf e.consumeMData
partial def reduceOpaque (opaqueSet : Std.HashSet Name) (e : Expr) : Meta.MetaM Expr :=
  if !e.hasFVar then pure e else
  withOpaqueProjectKeep opaqueSet <| withHeartbeatCap 3500000 <|
    let rec visit (e : Expr) : MonadCacheT Expr Expr Meta.MetaM Expr :=
      checkCache e fun _ => Core.withIncRecDepth do
        if ← Meta.isProof e then
          return e
        if (← Meta.isType e) && !(e.find? fun x => match x with | .const n _ => opaqueSet.contains n | _ => false).isSome then
          return e
        let e ← Meta.whnf e
        match e with
        | .app .. =>
          let f ← visit e.getAppFn
          let mut args := e.getAppArgs
          let finfo ← Meta.getFunInfoNArgs f args.size
          for i in [:args.size] do
            let skip :=
              if h : i < finfo.paramInfo.size then
                !finfo.paramInfo[i].isExplicit && !(args[i]!.find? fun x => match x with | .const n _ => opaqueSet.contains n | _ => false).isSome
              else
                false
            if !skip then
              args ← args.modifyM i visit
          if f.isConstOf \`Nat.succ && args.size == 1 && args[0]!.isRawNatLit then
            return mkRawNatLit (args[0]!.rawNatLit?.get! + 1)
          else
            return mkAppN f args
        | .lam .. => Meta.lambdaTelescope e fun xs b => do Meta.mkLambdaFVars xs (← visit b)
        | .forallE .. => Meta.forallTelescope e fun xs b => do Meta.mkForallFVars xs (← visit b)
        | .proj n i s => return mkProj n i (← visit s)
        | _ => return e
    (visit e).run
def isNegatedArrow (e : Expr) : Option Expr :=
  if e.isAppOfArity \`Not 1 then some (e.getArg! 0)
  else if e.isForall && !e.bindingBody!.hasLooseBVars && e.bindingBody!.isConstOf \`False then some e.bindingDomain!
  else none
partial def isTrivialConclusion (opaqueVal : Std.HashSet Name) (e : Expr) : Meta.MetaM Bool := do
  let e ← whnfOpaque opaqueVal e
  if e.isConstOf \`True then return true
  if let some inner := isNegatedArrow e then
    return (← whnfOpaque opaqueVal inner).isConstOf \`False
  if e.isAppOfArity \`Eq 3 then
    let l := e.getArg! 1
    let r := e.getArg! 2
    if ← defEqOpaque opaqueVal l r then return true
    let lw ← whnfOpaque opaqueVal l
    let rw ← whnfOpaque opaqueVal r
    if rw.isConstOf \`Bool.true then
      if l.isAppOfArity \`BEq.beq 4 then
        if ← defEqOpaque opaqueVal (l.getArg! 2) (l.getArg! 3) then return true
      if lw.isAppOfArity \`BEq.beq 4 then
        if ← defEqOpaque opaqueVal (lw.getArg! 2) (lw.getArg! 3) then return true
      if lw.isAppOfArity \`Nat.beq 2 || lw.isAppOfArity \`Bool.beq 2 || lw.isAppOfArity \`String.beq 2 then
        if ← defEqOpaque opaqueVal (lw.getArg! 0) (lw.getArg! 1) then return true
    if lw.isConstOf \`Bool.true then
      if r.isAppOfArity \`BEq.beq 4 then
        if ← defEqOpaque opaqueVal (r.getArg! 2) (r.getArg! 3) then return true
      if rw.isAppOfArity \`BEq.beq 4 then
        if ← defEqOpaque opaqueVal (rw.getArg! 2) (rw.getArg! 3) then return true
      if rw.isAppOfArity \`Nat.beq 2 || rw.isAppOfArity \`Bool.beq 2 || rw.isAppOfArity \`String.beq 2 then
        if ← defEqOpaque opaqueVal (rw.getArg! 0) (rw.getArg! 1) then return true
    return false
  if e.isAppOfArity \`HEq 4 then
    return ← defEqOpaque opaqueVal (e.getArg! 1) (e.getArg! 3)
  if e.isAppOfArity \`Iff 2 then
    let l := e.getArg! 0
    let r := e.getArg! 1
    if ← defEqOpaque opaqueVal l r then return true
    return (← isTrivialConclusion opaqueVal l) && (← isTrivialConclusion opaqueVal r)
  if e.isAppOfArity \`LE.le 4 || e.isAppOfArity \`GE.ge 4 then
    return ← defEqOpaque opaqueVal (e.getArg! 2) (e.getArg! 3)
  if e.isAppOfArity \`Nat.le 2 || e.isAppOfArity \`Int.le 2 then
    return ← defEqOpaque opaqueVal (e.getArg! 0) (e.getArg! 1)
  if e.isAppOfArity \`And 2 then
    return (← isTrivialConclusion opaqueVal (e.getArg! 0)) && (← isTrivialConclusion opaqueVal (e.getArg! 1))
  if e.isAppOfArity \`Or 2 then
    return (← isTrivialConclusion opaqueVal (e.getArg! 0)) || (← isTrivialConclusion opaqueVal (e.getArg! 1))
  return false
partial def atomsEquivOpaque (opaqueVal : Std.HashSet Name) (a b : Expr) : Meta.MetaM Bool := do
  if ← defEqOpaque opaqueVal a b then return true
  let aw ← whnfOpaque opaqueVal a
  let bw ← whnfOpaque opaqueVal b
  if aw.isAppOfArity \`Eq 3 && bw.isAppOfArity \`Eq 3 then
    if (← defEqOpaque opaqueVal (aw.getArg! 1) (bw.getArg! 2)) &&
        (← defEqOpaque opaqueVal (aw.getArg! 2) (bw.getArg! 1)) then
      return true
  match isNegatedArrow aw, isNegatedArrow bw with
  | some na, some nb => atomsEquivOpaque opaqueVal na nb
  | _, _ => return false
partial def hypImpliesAtom (opaqueVal : Std.HashSet Name) (h target : Expr) : Meta.MetaM Bool := do
  if ← atomsEquivOpaque opaqueVal h target then return true
  let hw ← whnfOpaque opaqueVal h
  if hw.isConstOf \`False then return true
  if hw.isAppOfArity \`And 2 then
    if ← hypImpliesAtom opaqueVal (hw.getArg! 0) target then return true
    return ← hypImpliesAtom opaqueVal (hw.getArg! 1) target
  return false
def hypsContradict (opaqueVal : Std.HashSet Name) (hyps : Array Expr) : Meta.MetaM Bool := do
  let f := mkConst \`False
  for i in [:hyps.size] do
    let hi := hyps[i]!
    if ← hypImpliesAtom opaqueVal hi f then return true
    for j in [:hyps.size] do
      if i == j then continue
      if ← hypImpliesAtom opaqueVal hi (mkApp (mkConst \`Not) hyps[j]!) then return true
  return false
inductive UStat where | bad | trivial | neutral | genuine
deriving BEq
def UStat.join (disj : Bool) (a b : UStat) : UStat :=
  if a == .bad || b == .bad then .bad
  else if disj then
    if a == .genuine && b == .genuine then .genuine
    else if a == .neutral && b == .neutral then .neutral
    else .bad
  else if a == .trivial || b == .trivial then .trivial
  else if a == .neutral || b == .neutral then .neutral
  else .genuine
def isAuthoredInstance (env : Environment) (cSet derivedSet : Std.HashSet Name) (c : Name) : Bool :=
  cSet.contains c && Meta.isInstanceCore env c && !isGenAux env c && !derivedSet.contains c && (declRangeExt.find? env c).isSome
def isProjectHead (env : Environment) (cSet derivedSet : Std.HashSet Name) (c : Name) : Bool :=
  cSet.contains c && match env.find? c with
    | some (.defnInfo _) =>
      !isGenAux env c && (declRangeExt.find? env c).isSome &&
        (!Meta.isInstanceCore env c || !derivedSet.contains c)
    | some (.inductInfo i) => i.type.getForallBody.isProp
    | _ => false
partial def survives (univ : Std.HashSet FVarId) (e : Expr) : Meta.MetaM Bool := do
  if !usesAnyFVar univ e then return false
  if e.hasLooseBVars || e.consumeMData.isFVar then return true
  let e ← withHeartbeatCap 400000 (Meta.whnf e)
  if let some c := e.getAppFn.constName? then
    if let some (.ctorInfo ci) := (← getEnv).find? c then
      return ← (e.getAppArgs.extract ci.numParams e.getAppNumArgs).anyM (survives univ)
  return usesAnyFVar univ e
partial def callsOnBound (env : Environment) (cSet derivedSet : Std.HashSet Name) : Expr → Bool
  | .lam _ _ b _ =>
    callsOnBound env cSet derivedSet b || (b.find? fun x =>
      x.isApp && x.getAppFn.constName?.any (isProjectHead env cSet derivedSet) && x.getAppArgs.any (·.hasLooseBVars)).isSome
  | .mdata _ e => callsOnBound env cSet derivedSet e
  | _ => false
partial def isProjectFn (env : Environment) (cSet derivedSet : Std.HashSet Name) (e : Expr) : Bool :=
  match e with
  | .mdata _ b | .proj _ _ b => isProjectFn env cSet derivedSet b
  | _ =>
    callsOnBound env cSet derivedSet e || match e.getAppFn.constName? with
      | some c =>
        if isAuthoredInstance env cSet derivedSet c then true
        else isProjectHead env cSet derivedSet c && match env.find? c with
          | some ci => e.getAppNumArgs < ci.type.getForallBinderNames.length
          | none => false
      | none => false
def mentionsProject (env : Environment) (cSet derivedSet : Std.HashSet Name) (e : Expr) : Bool :=
  (e.find? fun x => match x with | .const n _ => isProjectHead env cSet derivedSet n | _ => false).isSome
partial def bindsProject (env : Environment) (cSet derivedSet : Std.HashSet Name) (univ : Std.HashSet FVarId) (e : Expr) : Meta.MetaM Bool := do
  if !usesAnyFVar univ e then return false
  if !e.hasLooseBVars then
    if ← Meta.isProof e then return false
  match e with
  | .mdata _ b | .proj _ _ b => bindsProject env cSet derivedSet univ b
  | .lam _ t b _ | .forallE _ t b _ => return (← bindsProject env cSet derivedSet univ t) || (← bindsProject env cSet derivedSet univ b)
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let applied :=
      fn.constName?.any (isProjectHead env cSet derivedSet) ||
      isProjectFn env cSet derivedSet fn ||
      args.any (isProjectFn env cSet derivedSet)
    if applied && (← args.anyM (survives univ)) then return true
    if ← bindsProject env cSet derivedSet univ fn then return true
    args.anyM (bindsProject env cSet derivedSet univ)
  | _ => return false
def atomStatus (env : Environment) (cSet derivedSet opaqueVal : Std.HashSet Name)
    (univ : Std.HashSet FVarId) (e0 eRed : Expr) : Meta.MetaM UStat := do
  let headProj ← withOpaqueProjectKeep opaqueVal do
    if e0.getAppFn.constName?.any (isProjectHead env cSet derivedSet) then
      e0.getAppArgs.anyM (survives univ)
    else
      pure false
  if headProj || (← withOpaqueProjectKeep opaqueVal (bindsProject env cSet derivedSet univ eRed)) then return .genuine
  return if !mentionsProject env cSet derivedSet eRed then .neutral else .bad
partial def negatedStatus (env : Environment) (cSet derivedSet opaqueVal opaqueAll : Std.HashSet Name) (univ : Std.HashSet FVarId) (hyps : Array Expr) (e : Expr) (checkHyp : Bool := true) : Meta.MetaM UStat := do
  let e0 ← withOpaqueProject opaqueAll (Meta.whnf e.consumeMData)
  let e1 ← whnfOpaque opaqueVal e0
  if checkHyp then if ← hyps.anyM (fun h => hypImpliesAtom opaqueVal h (mkApp (mkConst \`Not) e1)) then return .bad
  if e1.isAppOfArity \`And 2 || e1.isAppOfArity \`Or 2 then
    return .join true (← negatedStatus env cSet derivedSet opaqueVal opaqueAll univ hyps (e1.getArg! 0)) (← negatedStatus env cSet derivedSet opaqueVal opaqueAll univ hyps (e1.getArg! 1))
  if ← isTrivialConclusion opaqueVal e1 then return .bad
  let eRed ← reduceOpaque opaqueVal e1
  if !usesAnyFVar univ eRed then return .bad
  return ← atomStatus env cSet derivedSet opaqueVal univ e0 eRed
partial def universalStatus (env : Environment) (cSet derivedSet opaqueVal opaqueAll : Std.HashSet Name) (univ : Std.HashSet FVarId) (hyps : Array Expr) (e : Expr) : Meta.MetaM UStat := do
  let e0 ← Meta.whnfR e.consumeMData
  if e0.isAppOfArity \`Not 1 then
    if ← hyps.anyM (fun h => hypImpliesAtom opaqueVal h e0) then return .trivial
    return ← negatedStatus env cSet derivedSet opaqueVal opaqueAll univ hyps (e0.getArg! 0) false
  if e0.isForall then
    return ← Meta.withReducible <| Meta.forallTelescopeReducing e0 fun xs body => do
      let mut u := univ
      let mut hs := hyps
      for x in xs do
        let xt ← Meta.inferType x
        if ← Meta.isProp xt then hs := hs.push xt
        else if !(← Meta.whnfR xt).isSort && (← Meta.isClass? xt).isNone then u := u.insert x.fvarId!
      Meta.withDefault <| universalStatus env cSet derivedSet opaqueVal opaqueAll u hs body
  let e1 ← whnfOpaque opaqueVal e0
  if e1.isForall then
    if let some inner := isNegatedArrow e1 then
      if ← hyps.anyM (fun h => hypImpliesAtom opaqueVal h e1) then return .trivial
      return ← negatedStatus env cSet derivedSet opaqueVal opaqueAll univ hyps inner
    return ← universalStatus env cSet derivedSet opaqueVal opaqueAll univ hyps e1
  if e1.isAppOfArity \`And 2 || e1.isAppOfArity \`Or 2 then
    return .join (e1.isAppOfArity \`Or 2)
      (← universalStatus env cSet derivedSet opaqueVal opaqueAll univ hyps (e1.getArg! 0))
      (← universalStatus env cSet derivedSet opaqueVal opaqueAll univ hyps (e1.getArg! 1))
  if e1.isConstOf \`False then
    if ← hypsContradict opaqueVal hyps then return .trivial
    return ← match hyps.back? with
      | some h => negatedStatus env cSet derivedSet opaqueVal opaqueAll univ hyps.pop h
      | none => pure .bad
  if (← isTrivialConclusion opaqueVal e1) || (← hyps.anyM (fun h => hypImpliesAtom opaqueVal h e1)) then return .trivial
  let eRed ← reduceOpaque opaqueVal e1
  if !usesAnyFVar univ eRed then return .bad
  let eHead ← withOpaqueProject opaqueAll (Meta.whnf e0.consumeMData)
  return ← atomStatus env cSet derivedSet opaqueVal univ eHead eRed
def hasGenuineUniversal (env : Environment) (cSet derivedSet opaqueVal opaqueAll : Std.HashSet Name) (e : Expr) : Meta.MetaM Bool := do
  match ← Meta.withFreshCache (tryCatchRuntimeEx (withHeartbeatCap 20000000 (universalStatus env cSet derivedSet opaqueVal opaqueAll {} #[] e)) (fun _ => pure .bad)) with
  | .genuine => return true
  | .neutral => return !mentionsProject env cSet derivedSet e
  | _ => return false`;
