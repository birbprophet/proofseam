export const DRV_VACUITY_SRC = `open Lean Elab
def metaRoots : List Name := []
private local instance : MonadEnv (ReaderT Environment IO) := ⟨read, fun _ => pure ()⟩
def isMetaModule (m : Name) : Bool := metaRoots.any (·.isPrefixOf m)
def isToolchainModule (m : Name) : Bool := [\`Init, \`Std, \`Lean].any (·.isPrefixOf m)
def metaImportOk (m : Name) : Bool := !metaRoots.isEmpty && isToolchainModule m
elab "import_state% " n:ident : term => Term.mkConst (mkPrivateNameCore \`Lean.Environment n.getId)
def inertEntry (entry : Name × Array EnvExtensionEntry) : Bool :=
  entry.1 == \`Lean.Meta.instanceExtension ||
    allowedEntries.contains entry.1 && !(\`Lean.IR).isPrefixOf entry.1 &&
      !(privateToUserName entry.1).toString.startsWith "Lean.Compiler."
def withoutLibraryCode (s : ImportState) : ImportState :=
  if metaRoots.isEmpty then s else
  let strip (name : Name) (m : import_state% Lean.ImportedModule) : import_state% Lean.ImportedModule :=
    if isToolchainModule name then m else
    let parts := (import_state% Lean.ImportedModule.parts) m
    let inert := parts.map fun (d, region) => ({ d with entries := d.entries.filter inertEntry }, region)
    (import_state% Lean.ImportedModule.mk) ((import_state% Lean.ImportedModule.toEffectiveImport) m)
      (if isMetaModule name then inert else parts) #[] ((import_state% Lean.ImportedModule.needsIRTrans) m)
  (import_state% Lean.ImportState.mk) (((import_state% Lean.ImportState.moduleNameMap) s).map strip)
    ((import_state% Lean.ImportState.moduleNames) s)
def finalizeAudit (s : ImportState) (mods : List String) (loadExts : Bool) : IO Environment :=
  withImporting do
    let imports := mods.toArray.map fun m => { module := m.toName, importAll := true }
    return (← finalizeImport s imports {} (leakEnv := false) (loadExts := loadExts)).setExporting false
def isPlainName : Name → Bool
  | .anonymous => true
  | .num p _ => isPlainName p
  | .str p s => !s.isEmpty && !s.any (fun (c : Char) => c.isWhitespace || c.val < 32 || ",:.«»".contains c) && isPlainName p
def declTag (d : Syntax) : String := match d.getKind with
  | \`Lean.Parser.Command.definition => "def" | \`Lean.Parser.Command.structure => (match d[0]! with | .atom _ v => if v.trimAscii.toString == "class" then "class" else "structure" | _ => "structure")
  | .str _ tag => if tag == "classInductive" then "inductive" else tag | _ => "def"
partial def chkCmd (ic : Parser.InputContext) (c : Syntax) (st : Std.HashSet Nat × Array String) : IO (Std.HashSet Nat × Array String) := do
  let ks := c.getKind.toString
  if ks == "Lean.Parser.Command.in" then chkCmd ic c[2]! (← chkCmd ic c[0]! (← chk ic c[1]! st.1, st.2))
  else if ks == "Lean.Parser.Command.mutual" then c[1]!.getArgs.foldlM (fun m d => chkCmd ic d m) (← chk ic c[2]! (← chk ic c[0]! st.1), st.2)
  else if !ks.startsWith "Lean.Parser.Command." || !K.1.contains (ks.drop 20).toString then die s!"forbidden command {ks}"
  else return (← chk ic c st.1, if ks == "Lean.Parser.Command.declaration" then st.2.push (declTag c[1]!) else st.2)
def isIndAux (env : Environment) : Name → Bool
  | .str p s =>
    ("noConfusionType ctorIdx ctorElimType elim ofNat mk inj injEq sizeOf_spec _sizeOf_1 _sizeOf_inst _flat_ctor".splitOn " ").contains s &&
      match env.find? p with
      | some (.inductInfo _) | some (.ctorInfo _) => true
      | _ => false
  | _ => false
def isGenAux (env : Environment) (c : Name) : Bool :=
  Meta.isMatcherCore env c || isAuxRecursor env c || env.isProjectionFn c ||
  isNoConfusion env c ||
  ((declRangeExt.find? env c).isNone &&
    (isIndAux env c ||
      match privateToUserName c with
      | .str p "splitter" => Meta.isMatcherCore env p
      | .str p "_impl" => isIndAux env p
      | .str p s =>
        (["_sunfold", "_unsafe_rec", "_f"].contains s) &&
          env.constants.map₂.contains p &&
            match env.find? p with
              | some (.defnInfo _) => true
              | some (.thmInfo _) => s == "_f"
              | _ => false
      | _ => false))
def isVacuityExempt (env : Environment) (c : Name) : Meta.MetaM Bool := do
  if c.hasMacroScopes || Meta.isMatcherCore env c || isAuxRecursor env c || isNoConfusion env c then return true
  if env.isProjectionFn c || (← Meta.isEqnThm c) then return true
  let parent := c.getPrefix
  let some ci := env.find? parent | return false
  let nested := ci.getUsedConstantsAsSet.contains c
  if nested && (Meta.isInstanceCore env parent || isAuxRecursor env parent) then return true
  return isReservedName env c && (← getConstInfo c).type.getUsedConstantsAsSet.contains parent
def generatedHelpers (ind : InductiveVal) : Meta.MetaM NameSet := do
  let env ← getEnv
  let (cloned, _) ← cloneInductive ind
  let probes := ind.all.map cloned
  for n in probes do
    for build in [mkCasesOn, mkRecOn, mkCtorIdx, mkCtorElim, mkNoConfusion, mkBelow] do build n
  for n in probes do mkBRecOn n
  Meta.mkSizeOfInstances probes.head!
  Meta.IndPredBelow.mkBelow probes.head!
  for n in probes do Meta.mkInjectiveTheorems n
  let original := fun (n : Name) => n.replacePrefix \`_proofseam .anonymous
  let restore := fun (e : Expr) => e.replace fun
    | .const n us => some (.const (original n) us)
    | _ => none
  let mut generated : NameSet := {}
  if ← isEnumType ind.name then
    let us := ind.levelParams.map Level.param
    let ty := mkConst ind.name us
    let table := ind.name.str "ofNat"
    let value ← Meta.withLocalDeclD \`n (mkConst \`Nat) fun n => do
      Meta.mkLambdaFVars #[n] (← mkNatLookupTable n ty (ind.ctors.toArray.map (mkConst · us)))
    if let some (.defnInfo d) := env.find? table then
      if d.value == value && d.type == (← mkArrow (mkConst \`Nat) ty) then
        generated := generated.insert table
        let fact := ind.name.str "ofNat_ctorIdx"
        let lhs := mkApp (mkConst table us) (mkApp (mkConst (mkCtorIdxName ind.name) us) (mkBVar 0))
        if let some (.thmInfo h) := env.find? fact then
          if h.type == mkForall \`x .default ty (mkApp3 (mkConst \`Eq [← Meta.getLevel ty]) ty lhs (mkBVar 0)) then
            generated := generated.insert fact
  for (n, built) in (← getEnv).constants.map₂.toList do
    unless (\`_proofseam).isPrefixOf n do continue
    let some stored := env.find? (original n) | continue
    if stored.levelParams.length != built.levelParams.length then continue
    let align := fun (e : Expr) => (restore e).instantiateLevelParams built.levelParams (stored.levelParams.map Level.param)
    if stored.type == align built.type && stored.value? true == (built.value? true).map align then
      generated := generated.insert stored.name
  return generated
def unresolved (what : String) : Meta.MetaM α := throw <| Exception.error .missing <| .tagged \`runtime.maxHeartbeats m!"{what} unresolved"
def withHeartbeatCap (cap : Nat) (m : Meta.MetaM α) : Meta.MetaM α :=
  withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := cap }) m
def takeBudget (budget : IO.Ref Nat) : IO Bool := do
  let rem ← budget.get
  if rem == 0 then return false
  budget.set (rem - 1)
  return true
def runMeta (env : Environment) (m : Meta.MetaM α) : IO α := do
  match ← (((withCurrHeartbeats m).run {} {}).run { fileName := "", fileMap := default } { env }).toIO' with
  | .ok ((v, _), _) => pure v
  | .error e => die (← e.toMessageData.toString)
def allowedVacuityAxioms : List Name := [\`propext, \`Classical.choice, \`Quot.sound]
def proofUsesOnlyStd (env : Environment) (cSet : Std.HashSet Name) (e : Expr) : Bool := Id.run do
  if e.hasSorry || e.hasExprMVar then return false
  let mut seen : NameSet := {}
  let mut todo := e.getUsedConstantsAsSet.toList
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some (.axiomInfo _) =>
      unless allowedVacuityAxioms.contains n do return false
    | some ci =>
      let refs :=
        if cSet.contains n then ci.getUsedConstantsAsSet
        else match ci with
          | .thmInfo th => th.type.getUsedConstantsAsSet
          | _ => ci.getUsedConstantsAsSet
      todo := refs.toList ++ todo
    | none => return false
  return true
def isKnownInhabited (env : Environment) (cSet : Std.HashSet Name) (xt : Expr) (strict : Bool := false) : Meta.MetaM Bool := do
  let attempt (m : Meta.MetaM Bool) : Meta.MetaM Bool :=
    if strict then m else try m catch _ => unresolved "inhabitation instance search"
  let hasInstance (cls : Name) : Meta.MetaM Bool := do
    let .some prf ← Meta.trySynthInstance (← Meta.mkAppM cls #[xt]) | return false
    return proofUsesOnlyStd env cSet (← instantiateMVars prf)
  let check : Meta.MetaM Bool := withHeartbeatCap 20_000_000 do
    if (← Meta.whnf xt).isSort then return true
    if (← Meta.isProp xt) then return false
    let lctx ← getLCtx
    let scope := if strict then lctx else lctx.foldl (init := ({} : LocalContext)) fun acc d =>
      if d.isImplementationDetail then acc
      else if d.type.isSort then acc.addDecl d
      else acc
    let isScoped := strict || !xt.hasAnyFVar (!scope.contains ·)
    Meta.withLCtx (if isScoped then scope else lctx) #[] do
      if ← attempt (hasInstance \`Inhabited) then return true
      if ← attempt (hasInstance \`Nonempty) then return true
      if let some indName := xt.getAppFn.constName? then
        if let some (.inductInfo ind) := env.find? indName then
          if xt.getAppArgs.size == ind.numParams then
            let hasNullary := ind.ctors.any fun ctor =>
              match env.find? ctor with
              | some (.ctorInfo ci) => ci.numFields == 0
              | _ => false
            if hasNullary then return true
      return false
  if strict then check else tryCatchRuntimeEx check (fun _ => unresolved "inhabitation check")
partial def isStructOrEmpty (env : Environment) (cSet : Std.HashSet Name) (ty : Expr) : Meta.MetaM Bool := do
  if ← isKnownInhabited env cSet ty then return false
  let some indName := ty.getAppFn.constName? | return false
  let some (.inductInfo ind) := env.find? indName | return false
  if ind.ctors.isEmpty then return true
  if ind.ctors.length == 1 && ind.name != \`Nat && ind.name != \`Int && ind.name != \`Fin then
    return indName == \`And || indName == \`Exists || indName == \`Subtype || indName == \`Prod || indName == \`Sigma || indName == \`PSigma || indName == \`PLift || indName == \`ULift || (getStructureInfo? env indName).isSome
  if ind.ctors.length <= 8 then
    let args := ty.getAppArgs
    if args.size < ind.numParams then return false
    let params := args.extract 0 ind.numParams
    return ← ind.ctors.allM fun ctor => do
      let cty ← Meta.inferType (mkAppN (mkConst ctor ty.getAppFn.constLevels!) params)
      Meta.forallTelescopeReducing cty fun fields _ =>
        fields.anyM fun f => do return !(← isKnownInhabited env cSet (← Meta.inferType f))
  return false
def vacFacts (g : MVarId) : Meta.MetaM (List Expr) := g.withContext do
  let mut fs : List Expr := []
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    if (← Meta.isProp decl.type) then fs := decl.toExpr :: fs
  return fs.reverse
partial def splitAndRefute (env : Environment) (cSet : Std.HashSet Name) (budget : IO.Ref Nat) (used : Std.HashSet FVarId) (unfolded : Std.HashSet FVarId) (depth : Nat) (g : MVarId) : Meta.MetaM Bool := do
  if !(← takeBudget budget) then return false
  let saved ← saveState
  try g.contradiction; return true catch _ => saved.restore
  let facts ← vacFacts g
  let saved2 ← saveState
  try Elab.Tactic.Omega.omega facts g; return true catch _ => saved2.restore
  if depth == 0 then return false
  let lctx ← g.withContext getLCtx
  for decl in lctx do
    if (← budget.get) == 0 then return false
    if decl.isImplementationDetail || used.contains decl.fvarId then continue
    let used' := used.insert decl.fvarId
    let rawTy := decl.type
    if rawTy.isAppOfArity \`Not 1 && (rawTy.getArg! 0).isConstOf \`True then
      let savedN ← saveState
      try g.assign (mkApp decl.toExpr (mkConst \`True.intro)); return true catch _ => savedN.restore
    if let .forallE _ d b _ := rawTy then
      if d.isConstOf \`True && b.isConstOf \`False then
        let savedN ← saveState
        try g.assign (mkApp decl.toExpr (mkConst \`True.intro)); return true catch _ => savedN.restore
      else if !(← g.withContext do Meta.isProp rawTy) && !b.hasLooseBVars then
        let okB ← g.withContext do isKnownInhabited env cSet b
        if !okB then
          let savedA ← saveState
          try
            let okD ← g.withContext do isKnownInhabited env cSet d
            if okD then
              let inhTy ← g.withContext do Meta.mkAppM \`Inhabited #[d]
              let synth : Meta.MetaM (LOption Expr) := try Meta.trySynthInstance inhTy catch _ => unresolved "default value instance search"
              if let .some inhInst ← g.withContext synth then
                let inhInst ← instantiateMVars inhInst
                if proofUsesOnlyStd env cSet inhInst then
                  let dVal ← g.withContext do Meta.mkAppOptM \`Inhabited.default #[some d, some inhInst]
                  let res := mkApp decl.toExpr dVal
                  let g' ← g.assert \`_app_res b res
                  let (_, g'') ← g'.intro1
                  if ← splitAndRefute env cSet budget used' unfolded (depth - 1) g'' then return true
            savedA.restore
          catch _ => savedA.restore
    let ty ← g.withContext do Meta.whnfD rawTy
    if ty.isAppOfArity \`Fin 1 then
      let savedF ← saveState
      try
        let ltProof ← g.withContext do Meta.mkAppM \`Fin.isLt #[decl.toExpr]
        let ltTy ← g.withContext do Meta.inferType ltProof
        let g' ← g.assert \`_fin_lt ltTy ltProof
        let (_, g'') ← g'.intro1
        if ← splitAndRefute env cSet budget used' unfolded (depth - 1) g'' then return true
        savedF.restore
      catch _ => savedF.restore
    if ty.isAppOfArity \`Quot 2 then
      let savedQ ← saveState
      try
        let qArg := ty.getArg! 0
        let indTerm ← g.withContext do
          let motive ← Meta.mkLambdaFVars #[decl.toExpr] (mkConst \`False)
          let step ← Meta.mkFreshExprMVar (mkForall \`_ .default qArg (mkConst \`False))
          return (step, ← Meta.mkAppOptM \`Quot.ind #[qArg, ty.getArg! 1, some motive, some step, some decl.toExpr])
        g.assign indTerm.2
        let (_, g'') ← indTerm.1.mvarId!.intro1
        if ← splitAndRefute env cSet budget used' unfolded (depth - 1) g'' then return true
        savedQ.restore
      catch _ => savedQ.restore
    let doCases ← g.withContext do
      if ty.isAppOfArity \`And 2 || ty.isAppOfArity \`Exists 2 || ty.isAppOfArity \`Or 2 then return true
      isStructOrEmpty env cSet ty
    if doCases then
      let saved3 ← saveState
      try
        let subs ← g.cases decl.fvarId
        if ← subs.toList.allM (fun s => splitAndRefute env cSet budget used' unfolded (depth - 1) s.mvarId) then return true
        saved3.restore
        return false
      catch _ => saved3.restore
    if ty.isAppOfArity \`Eq 3 && (ty.getArg! 1).isFVar then
      let savedE ← saveState
      try
        let g' ← Meta.subst g decl.fvarId
        if ← splitAndRefute env cSet budget used' unfolded (depth - 1) g' then return true
        savedE.restore
      catch _ => savedE.restore
  if (← budget.get) == 0 then return false
  let mut changed := false
  let mut unfolded' := unfolded
  let mut g' := g
  for decl in lctx do
    if decl.isImplementationDetail || unfolded'.contains decl.fvarId then continue
    let ty := decl.type
    if let some fn := ty.getAppFn.constName? then
      if cSet.contains fn then
        if let some ty' ← g'.withContext do Meta.unfoldDefinition? ty then
          if ty' != ty then
            let savedU ← saveState
            try
              g' ← g'.replaceLocalDeclDefEq decl.fvarId ty'
              unfolded' := unfolded'.insert decl.fvarId
              changed := true
            catch _ => savedU.restore
  if changed then
    let saved5 ← saveState
    try
      if ← splitAndRefute env cSet budget used unfolded' (depth - 1) g' then return true
      saved5.restore
    catch _ => saved5.restore
  return false
def literalFalse (e : Expr) : CoreM Bool := do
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
