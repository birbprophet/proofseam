export const PREMISES = `def literalFalse (e : Expr) : CoreM Bool := do
  let mut cur := e.consumeMData.headBeta
  while let some next ← Meta.delta? cur do cur := next.consumeMData.headBeta
  return cur.isConstOf \`False
partial def refutedPremises (todo : List Expr) (xs : Array Expr) (claims : Array FVarId) (k : Array Expr → Array FVarId → Meta.MetaM α) : Meta.MetaM α := do
  let q :: rest := todo | k xs claims
  let w ← Meta.whnf q
  if w.isAppOfArity \`And 2 then
    refutedPremises (w.getArg! 0 :: w.getArg! 1 :: rest) xs claims k
  else if w.isAppOfArity \`Exists 2 then
    let dom := w.getArg! 0
    let isClaim ← if ← Meta.isProp dom then (! ·) <$> literalFalse dom else pure false
    Meta.withLocalDeclD \`x dom fun x =>
      refutedPremises ((w.getArg! 1).beta #[x] :: rest) (xs.push x) (if isClaim then claims.push x.fvarId! else claims) k
  else
    let isFalse ← literalFalse q
    Meta.withLocalDeclD \`h q fun h =>
      refutedPremises rest (xs.push h) (if isFalse then claims else claims.push h.fvarId!) k
def premiseHead (type : Expr) (unfold : Bool := true) : Meta.MetaM Expr :=
  if !unfold then Meta.whnfR type.consumeMData else Meta.whnfHeadPred type fun e => return !(e.isAppOfArity \`Not 1 || e.isAppOfArity \`Ne 3)
partial def premiseTelescope (type : Expr) (k : Expr → Nat → Array Expr → Array FVarId → Meta.MetaM α) (xs : Array Expr := #[]) (unfold : Bool := true) : Meta.MetaM α := do
  let t ← premiseHead type unfold
  match t with
  | .forallE n d b bi => Meta.withLocalDecl n bi d fun x => premiseTelescope (b.instantiate1 x) k (xs.push x) unfold
  | _ =>
    let k := fun a c => Meta.withDefault (k t xs.size a c)
    let run := if t.isAppOfArity \`Not 1 then refutedPremises [t.getArg! 0] xs #[] k else k xs #[]; if unfold then run else Meta.withReducible run
def withoutClaim (xs : Array Expr) (claim : FVarId) : Meta.MetaM (Array Expr) := do
  let mut dropped : Array FVarId := #[claim]
  let mut kept : Array Expr := #[]
  for x in xs do
    if x.fvarId! == claim then continue
    let xt ← instantiateMVars (← Meta.inferType x)
    if dropped.any xt.containsFVar then dropped := dropped.push x.fvarId! else kept := kept.push x
  return kept
def premiseSets (xs : Array Expr) (claims : Array FVarId) : Meta.MetaM (List (Array Expr)) :=
  if claims.isEmpty then pure [xs] else claims.toList.mapM (withoutClaim xs)
def soleConstructor? (ty : Expr) (unfold : Bool := true) : Meta.MetaM (Option (Expr × Expr)) := do
  let w ← if unfold then Meta.whnf ty else Meta.whnfR ty
  let .const n us := w.getAppFn | return none
  if n == \`Iff then return none
  let some (.inductInfo ind) := (← getEnv).find? n | return none
  let [ctorName] := ind.ctors | return none
  if ind.isRec || ind.numNested != 0 then return none
  let ctor ← getConstInfoCtor ctorName
  let args := w.getAppArgs
  if ctor.numFields == 0 || args.size != ind.numParams then return none
  let fn := mkAppN (mkConst ctorName us) args
  return some (fn, ← Meta.inferType fn)
partial def fieldPremises (env : Environment) (cSet : Std.HashSet Name) (fields : Expr) (xs : Array Expr) (claims : Array FVarId) (unfold : Bool := true) (k : Array Expr → Array FVarId → Meta.MetaM α) : Meta.MetaM α := do
  let .forallE n d b _ := fields | k xs claims
  let q := d.headBeta
  let isClaim ← Meta.isProp q
  let isIdle := !b.hasLooseBVars
  let isOpen ← if isClaim then pure true else if isIdle then (! ·) <$> isKnownInhabited env cSet q (strict := true) else pure false
  if isOpen then
    if let some (fn, inner) ← soleConstructor? q unfold then
      let curried ← Meta.forallTelescope inner fun ys _ => Meta.mkForallFVars ys (b.instantiate1 (mkAppN fn ys))
      return ← fieldPremises env cSet curried xs claims unfold k
  let absurd ← if isClaim then literalFalse q else pure false
  Meta.withLocalDeclD n (if absurd then mkConst \`False else q) fun x =>
    fieldPremises env cSet (b.instantiate1 x) (xs.push x) (if isOpen && !absurd then claims.push x.fvarId! else claims) unfold k
def withFieldSets (env : Environment) (cSet : Std.HashSet Name) (conclusion : Expr) (ambientCount : Nat) (all : Array Expr) (claims : Array FVarId) (unfold : Bool := true) (k : List (Array Expr) → Meta.MetaM α) : Meta.MetaM α := do
  let splits ← claims.anyM fun c => return (← soleConstructor? (← c.getType) unfold).isSome
  if !splits then return ← k []
  let start := (all.findIdx? fun x => claims.contains x.fvarId!).getD all.size
  let fields ← instantiateMVars (← Meta.mkForallFVars (all.extract start all.size) (mkConst \`False))
  let mut needed := #[conclusion, fields]
  let mut ambient : Array Expr := #[]
  for (x, i) in (all.extract 0 start).zipIdx.reverse do
    let xt ← instantiateMVars (← Meta.inferType x)
    if i ≥ ambientCount || needed.any (·.containsFVar x.fvarId!) then
      needed := needed.push xt
      ambient := ambient.push x
  fieldPremises env cSet fields ambient.reverse #[] unfold fun xs claims => do k (← premiseSets xs claims)
partial def conclusionTypes (type : Expr) (branch : String := "") (xs : Array Expr := #[]) (places : Array String := #[]) : Meta.MetaM (List (Expr × String × Array String)) := do
  let t ← premiseHead type (!branch.startsWith ".")
  match t with
  | .forallE n d b bi => Meta.withLocalDecl n bi d fun x => conclusionTypes (b.instantiate1 x) branch (xs.push x) (places.push s!"{branch}{xs.size}")
  | _ =>
    if t.isAppOfArity \`Exists 2 then
      return ← Meta.withLocalDeclD \`x (t.getArg! 0) fun x =>
        conclusionTypes ((t.getArg! 1).beta #[x]) s!"{branch}E" (xs.push x) (places.push s!"{branch}E{xs.size}")
    if t.isAppOfArity \`Or 2 || t.isAppOfArity \`Iff 2 then
      return ← conclusionTypes (mkApp2 (mkConst \`And) (t.getArg! 0) (t.getArg! 1)) branch xs places
    if t.isAppOfArity \`And 2 then
      return (← conclusionTypes (t.getArg! 0) s!"{branch}L" xs places) ++ (← conclusionTypes (t.getArg! 1) s!"{branch}R" xs places)
    return [(← Meta.mkForallFVars xs type, branch, places)]
def isVacuous (env : Environment) (cSet : Std.HashSet Name) (goal : Expr) : Meta.MetaM Bool := do
  let budget ← IO.mkRef 32
  withHeartbeatCap 200_000_000 <| Meta.withLCtx {} #[] do
    let m ← Meta.mkFreshExprMVar goal
    let (_, g) ← m.mvarId!.intros
    let ok ← splitAndRefute env cSet budget {} {} 10 g
    if !ok then return false
    let prf ← instantiateMVars m
    return !prf.hasSorry && !prf.hasExprMVar
def buildWitnessType (xs : Array Expr) (hypIdxs : Array Nat) : Meta.MetaM Expr := do
  let lastIdx := hypIdxs.back!
  let lastT ← Meta.inferType xs[lastIdx]!
  let mut acc ← if (← Meta.isProp lastT) then pure lastT else Meta.mkAppM \`Nonempty #[lastT]
  let mut i := lastIdx
  while i > 0 do
    i := i - 1
    let x := xs[i]!
    let xt ← Meta.inferType x
    if acc.containsFVar x.fvarId! then
      acc ← Meta.mkAppM \`Exists #[← Meta.mkLambdaFVars #[x] acc]
    else if hypIdxs.contains i then
      let h ← if ← Meta.isProp xt then pure xt else Meta.mkAppM \`Nonempty #[xt]
      acc ← Meta.mkAppM \`And #[h, acc]
  return acc
def checkVacuity (env : Environment) (cSet : Std.HashSet Name) (c : Name) (ci : ConstantInfo) : Meta.MetaM (Nat × String × String) := do
  let mut result := (0, "unconditioned", "")
  for (part, branch, _) in ← conclusionTypes ci.type "." do
    let outcome ← premiseTelescope part (unfold := branch == ".") fun conclusion ambientCount all claims => withFieldSets env cSet conclusion ambientCount all claims (unfold := branch == ".") fun fieldSets => do
      let mut hCount := 0
      let mut witnesses : List Expr := []
      let mut goals : List Expr := []
      for xs in (← premiseSets all claims) ++ fieldSets do
        let mut hIdxs : Array Nat := #[]
        for i in [:xs.size] do
          let xt ← Meta.inferType xs[i]!
          if !(← isKnownInhabited env cSet xt) then hIdxs := hIdxs.push i
        if hIdxs.isEmpty then continue
        hCount := max hCount hIdxs.size
        witnesses := witnesses ++ [← buildWitnessType xs hIdxs]
        goals := goals ++ [← Meta.mkForallFVars xs (mkConst \`False)]
      let wt :: more := witnesses | return (0, "unconditioned", "")
      let wt ← more.foldlM (fun acc w => Meta.mkAppM \`And #[acc, w]) wt
      let mut cands := [c.appendAfter "_nonvacuous", c.str "nonvacuous"]
      if let some pInfo := env.getProjectionFnInfo? c then
        if let some (.ctorInfo ctor) := env.find? pInfo.ctorName then
          cands := cands ++ [ctor.induct.appendAfter "_nonvacuous", ctor.induct.str "nonvacuous"]
      for wName in cands do
        unless cSet.contains wName do continue
        let some (.thmInfo wi) := env.find? wName | continue
        unless wi.levelParams.length == ci.levelParams.length && proofUsesOnlyStd env cSet wi.value do continue
        let candidate := wi.type.instantiateLevelParams wi.levelParams (ci.levelParams.map Level.param)
        if ← Meta.withNewMCtxDepth (Meta.isDefEq candidate wt) then return (hCount, "witnessed", wName.toString)
      let vac ← goals.anyM (isVacuous env cSet)
      return (hCount, if vac then "vacuous" else "unwitnessed", "")
    if outcome.2.1 == "vacuous" then return (outcome.1, "vacuous", (branch.drop 1).toString)
    let count := max result.1 outcome.1
    let weakest := if outcome.2.1 == "unwitnessed" || result.2.1 == "unconditioned" then outcome else result
    result := (count, weakest.2)
  return result`;
