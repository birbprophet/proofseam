import * as C from "../../contract/index.ts";

export const DRV_MAIN_SRC = `partial def countAndsM (e : Expr) : Meta.MetaM Nat := Meta.forallTelescopeReducing e fun _ b => do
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
  | _ => return false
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
