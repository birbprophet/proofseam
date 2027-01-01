def isMatchAux (env : Environment) (c : Name) : Bool :=
  (declRangeExt.find? env c).isNone &&
    (Meta.isMatcherCore env c ||
      match privateToUserName c with
      | .str _ s => (s.startsWith "match_" && isDigits (s.drop 6)) ||
          (s.startsWith "_sparseCasesOn_" && isDigits (s.drop 15))
      | _ => false)
def isInternSigName (env : Environment) (c : Name) : Bool :=
  isPrivateName c || isMatchAux env c || isProofAux env c
def ciTag : ConstantInfo → Nat
  | .axiomInfo _ => 0 | .defnInfo _ => 1 | .thmInfo _ => 2 | .opaqueInfo _ => 3
  | .quotInfo _ => 4 | .inductInfo _ => 5 | .ctorInfo _ => 6 | .recInfo _ => 7
def buildVisRen (envB envH : Environment) (bN hN : Array Name) (bSet hSet : NameSet) : NameMap Name := Id.run do
  let bOnly := bN.filter fun b => !hSet.contains b && isPrivateName b && !isMatchAux envB b && !isProofAux envB b
  let hOnly := hN.filter fun h => !bSet.contains h && !isMatchAux envH h && !isProofAux envH h
  let mut byUser : Std.HashMap Name (Array Name) := {}
  for h in hOnly do
    let u := privateToUserName h
    byUser := byUser.insert u ((byUser.getD u #[]).push h)
  let mut cands : Array (Name × Name) := #[]
  for b in bOnly do
    let some ciB := envB.find? b | continue
    let u := privateToUserName b
    let pm := privMod b
    let mut hs := byUser.getD u #[]
    if pm != .anonymous && (pm ++ u) != u then
      hs := hs ++ byUser.getD (pm ++ u) #[]
    for h in hs do
      if isVisMove b h then
        if let some ciH := envH.find? h then
          if ciTag ciB == ciTag ciH then
            cands := cands.push (b, h)
  let mut bCnt : NameMap Nat := {}
  let mut hCnt : NameMap Nat := {}
  for (b, h) in cands do
    bCnt := bCnt.insert b ((bCnt.find? b |>.getD 0) + 1)
    hCnt := hCnt.insert h ((hCnt.find? h |>.getD 0) + 1)
  let mut ren : NameMap Name := {}
  for (b, h) in cands do
    if bCnt.find? b == some 1 && hCnt.find? h == some 1 then
      ren := ren.insert h b
  return ren
structure SigState where
  ids : NameMap Nat := {}
  queue : Array Name := #[]
  mMemo : NameMap Nat := {}
  mBySig : Std.HashMap String Nat := {}
  mDefs : Array String := #[]
  mVis : NameSet := {}
def internOf (isInt : Name → Bool) (c : Name) : StateM SigState (Option Nat) := do
  if !isInt c then return none
  let st ← get
  match st.ids.find? c with
  | some idx => return some idx
  | none =>
    let idx := st.queue.size
    set ({ st with ids := st.ids.insert c idx, queue := st.queue.push c } : SigState)
    return some idx
mutual
partial def normExprSig (env : Environment) (isMatch isInt : Name → Bool) (e : Expr) : StateM SigState Expr := do
  match e with
  | .const n ls =>
    if isMatch n then
      match ← matchOf env isMatch isInt n with
      | some idx => return .const (Name.num `_ps_m idx) ls
      | none =>
        match ← internOf isInt n with
        | some idx => return .const (Name.num `_ps_i idx) ls
        | none => return e
    else
      match ← internOf isInt n with
      | some idx => return .const (Name.num `_ps_i idx) ls
      | none => return e
  | .proj n i s =>
    let n' ← match ← internOf isInt n with
      | some idx => pure (Name.num `_ps_i idx)
      | none => pure n
    return .proj n' i (← normExprSig env isMatch isInt s)
  | .app f a => return .app (← normExprSig env isMatch isInt f) (← normExprSig env isMatch isInt a)
  | .lam nm t b bi => return .lam nm (← normExprSig env isMatch isInt t) (← normExprSig env isMatch isInt b) bi
  | .forallE nm t b bi => return .forallE nm (← normExprSig env isMatch isInt t) (← normExprSig env isMatch isInt b) bi
  | .letE nm t v b nd => return .letE nm (← normExprSig env isMatch isInt t) (← normExprSig env isMatch isInt v) (← normExprSig env isMatch isInt b) nd
  | .mdata _ b => normExprSig env isMatch isInt b
  | _ => return e
partial def canonExprSigM (env : Environment) (isMatch isInt : Name → Bool) (ps : List Name) (e : Expr) :
    StateT Nat (StateM SigState) (Option String) := do
  let f ← get
  if f == 0 then return none
  set (f - 1)
  match e with
  | .bvar i => return some s!"B{i}"
  | .fvar i => return some s!"F({i.name})"
  | .mvar i => return some s!"M({i.name})"
  | .sort l => return some s!"U({canonLvl ps l})"
  | .app fn a =>
    let some sf ← canonExprSigM env isMatch isInt ps fn | return none
    let some sa ← canonExprSigM env isMatch isInt ps a | return none
    return some s!"A({sf},{sa})"
  | .lam _ t b _ =>
    let some st ← canonExprSigM env isMatch isInt ps t | return none
    let some sb ← canonExprSigM env isMatch isInt ps b | return none
    return some s!"L({st},{sb})"
  | .forallE _ t b _ =>
    let some st ← canonExprSigM env isMatch isInt ps t | return none
    let some sb ← canonExprSigM env isMatch isInt ps b | return none
    return some s!"P({st},{sb})"
  | .letE _ t v b _ =>
    let some st ← canonExprSigM env isMatch isInt ps t | return none
    let some sv ← canonExprSigM env isMatch isInt ps v | return none
    let some sb ← canonExprSigM env isMatch isInt ps b | return none
    return some s!"E({st},{sv},{sb})"
  | .const n ls =>
    let lvls := String.intercalate "," (ls.map (canonLvl ps))
    if isMatch n then
      match ← liftM (matchOf env isMatch isInt n) with
      | some idx => return some s!"M({idx};{lvls})"
      | none =>
        match ← liftM (internOf isInt n) with
        | some idx => return some s!"I({idx};{lvls})"
        | none => return some s!"C({n};{lvls})"
    else
      match ← liftM (internOf isInt n) with
      | some idx => return some s!"I({idx};{lvls})"
      | none => return some s!"C({n};{lvls})"
  | .lit (.natVal n) => return some s!"N({n})"
  | .lit (.strVal s) => return some s!"Q({s.length}:{s})"
  | .mdata _ b => canonExprSigM env isMatch isInt ps b
  | .proj n i s =>
    let lbl ← match ← liftM (internOf isInt n) with
      | some idx => pure s!"I{idx}"
      | none => pure n.toString
    let some ss ← canonExprSigM env isMatch isInt ps s | return none
    return some s!"J({lbl},{i},{ss})"
partial def ceSig (env : Environment) (isMatch isInt : Name → Bool) (ps : List Name) (e : Expr) : StateM SigState String := do
  let st0 ← get
  match ← (canonExprSigM env isMatch isInt ps e).run' 2000 with
  | some s => return s
  | none =>
    set st0
    let e' ← normExprSig env isMatch isInt e
    return s!"H:{e'.hash}"
partial def matchOf (env : Environment) (isMatch isInt : Name → Bool) (c : Name) : StateM SigState (Option Nat) := do
  let st ← get
  if let some idx := st.mMemo.find? c then return some idx
  if st.mVis.contains c then return none
  let some ci := env.find? c | return none
  set ({ st with mVis := st.mVis.insert c } : SigState)
  let sig ← match ci with
    | .defnInfo v =>
      let t ← ceSig env isMatch isInt v.levelParams v.type
      let val ← ceSig env isMatch isInt v.levelParams v.value
      pure s!"{v.levelParams.length}:{t}:{val}"
    | _ =>
      let t ← ceSig env isMatch isInt ci.levelParams ci.type
      pure s!"{ci.levelParams.length}:{t}"
  let st2 ← get
  let (idx, mBySig', mDefs') := match st2.mBySig[sig]? with
    | some idx => (idx, st2.mBySig, st2.mDefs)
    | none =>
      let idx := st2.mDefs.size
      (idx, st2.mBySig.insert sig idx, st2.mDefs.push sig)
  set ({ st2 with mVis := st2.mVis.erase c, mMemo := st2.mMemo.insert c idx, mBySig := mBySig', mDefs := mDefs' } : SigState)
  return some idx
end
def thmSig (env : Environment) (ls : NameSet) (ren : NameMap Name) (n : Name) : Option String :=
  match env.find? n with
  | some (.thmInfo ti) =>
    let deps := transDeps env ls false n
    let eff (c : Name) : Name := ren.find? c |>.getD c
    let isMatch (c : Name) : Bool := deps.contains c && (isMatchAux env c || isProofAux env c)
    let isInt (c : Name) : Bool := deps.contains c && (isInternSigName env c || isPrivateName (eff c))
    let go : StateM SigState String := do
      let thmTy ← ceSig env isMatch isInt ti.levelParams ti.type
      let fmtDep (lbl : String) (d : Name) : StateM SigState String := do
        match env.find? d with
        | some (.defnInfo v) =>
          let t ← ceSig env isMatch isInt v.levelParams v.type
          let val ← ceSig env isMatch isInt v.levelParams v.value
          return s!"{lbl}:{t}:{val}"
        | some (.inductInfo v) =>
          let t ← ceSig env isMatch isInt v.levelParams v.type
          let cs ← v.ctors.mapM fun c => do
            match env.find? c with
            | some ci => ceSig env isMatch isInt v.levelParams ci.type
            | none => return ""
          return s!"{lbl}:{t}:{cs}"
        | some ci =>
          let t ← ceSig env isMatch isInt ci.levelParams ci.type
          return s!"{lbl}:{t}"
        | none => return lbl
      let mut out : Array String := #[]
      for d in deps.toList do
        if !isInt d then
          out := out.push (← fmtDep d.toString d)
      let mut idx := 0
      while idx < (← get).queue.size do
        let d := (← get).queue[idx]!
        out := out.push (← fmtDep s!"I{idx}" d)
        idx := idx + 1
      let stEnd ← get
      for i in [:stEnd.mDefs.size] do
        out := out.push s!"M{i}:{stEnd.mDefs[i]!}"
      return s!"{ti.levelParams.length}:{thmTy}|{out.toList}"
    some (go.run' ({} : SigState))
  | _ => none
def thmMap (env : Environment) (ls : Array Name) (ren : NameMap Name) (ns : Array Name) : Json :=
  let s := ls.foldl NameSet.insert {}
  .mkObj (ns.toList.filterMap fun n =>
    (thmSig env s ren n).map fun sg => ((ren.find? n |>.getD n).toString, .str sg))
def isRecDef (env : Environment) (ls : NameSet) (n : Name) : Bool :=
  (transDeps env ls true n).contains n || match env.find? n with
    | some (.defnInfo d) => d.value.getUsedConstants.any fun c => c == ``WellFounded.fix || match c with
        | .str p s => (s == "brecOn" || s == "rec" || s == "recOn") && match env.find? p with | some (.inductInfo iv) => iv.isRec | _ => false
        | _ => false
    | _ => false
def exprBig (lim : Nat) (e : Expr) : Bool :=
  let rec go (fuel : Nat) (st : List Expr) (n : Nat) : Bool :=
    if n > lim then true
    else match fuel, st with
      | 0, _ | _, [] => false
      | f + 1, x :: xs =>
        match x with
        | .app a b | .lam _ a b _ | .forallE _ a b _ => go f (a :: b :: xs) (n + 1)
        | .letE _ t v b _ => go f (t :: v :: b :: xs) (n + 1)
        | .mdata _ b | .proj _ _ b => go f (b :: xs) (n + 1)
        | _ => go f xs (n + 1)
  go (lim + 2) [e] 0
partial def unfoldCore (env : Environment) (p : Name → Bool) (d : Nat) (e : Expr) :
    CoreM Expr := do
  if d == 0 || exprBig 3000 e then return e
  let e' := e.replace fun
    | .const n ls => if !p n then none else match env.find? n with
      | some (.defnInfo i) =>
        if i.levelParams.length == ls.length && !exprBig 600 i.value then
          some (i.value.instantiateLevelParams i.levelParams ls)
        else none
      | _ => none
    | _ => none
  if exprBig 4000 e' then return e
  let e'' ← try
      withCurrHeartbeats <| withOptions (fun o => maxHeartbeats.set o 30000) <| Core.betaReduce e'
    catch _ => pure e'
  if Expr.eqv e'' e then return e'' else unfoldCore env p (d - 1) e''
partial def extractLits (x : Expr) (a : Array Nat := #[]) : Array Nat :=
  match x with
  | .lit (.natVal n) => if n <= 1000000000 && !a.contains n then a.push n else a
  | .app f y => extractLits y (extractLits f a)
  | .lam _ t b _ | .forallE _ t b _ => extractLits b (extractLits t a)
  | .letE _ t v b _ => extractLits b (extractLits v (extractLits t a))
  | .mdata _ b | .proj _ _ b => extractLits b a
  | _ => a
def tryPfRaw (goal : Expr) (tac : String) : MetaM (Option Expr) := do
  let env ← getEnv
  let sv := (← getThe Core.State).messages
  Core.resetMessageLog
  let res ← match Parser.runParserCategory env `term s!"by {tac}" with
    | .error _ => pure none
    | .ok stx => try
        withCurrHeartbeats <| withOptions (fun o => maxHeartbeats.set o 60000) do
          let pf ← Term.TermElabM.run' do
            let e ← Term.elabTermEnsuringType stx (some goal)
            Term.synthesizeSyntheticMVarsNoPostponing
            instantiateMVars e
          if pf.hasSorry || pf.hasExprMVar then pure none
          else if ← isDefEq (← inferType pf) goal then pure (some pf) else pure none
      catch _ => pure none
  modifyThe Core.State fun s => { s with messages := sv }
  return res
partial def liftForTac (te : Environment) (goal : Expr) : MetaM (Option Expr) := do
  let okC (e : Expr) := e.getUsedConstants.all te.contains
  if okC goal && !goal.hasFVar then return some goal
  let rec peel (e : Expr) (xs : Array Expr) : MetaM (Option Expr) := do
    if let .forallE n t b bi := e then
      if !(← isProp t) then
        return ← withLocalDecl n bi t fun fv => peel (b.instantiate1 fv) (xs.push fv)
    let rec collect (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
      if e.isLambda || e.isLet then return acc
      if let .forallE _ t b _ := e then
        if !b.hasLooseBVars then return ← collect b (← collect t acc) else return acc
      let badFn ← match e.getAppFn with
        | .const c _ => pure (!te.contains c)
        | .fvar fv => pure !(okC (← inferType (mkFVar fv)))
        | _ => pure false
      if badFn && !e.hasLooseBVars then
        let ty ← inferType e
        if okC ty && !ty.hasFVar then
          return if acc.any (Expr.eqv · e) then acc else acc.push e
      match e with
      | .app f a => collect a (← collect f acc)
      | .proj _ _ s => collect s acc
      | .mdata _ b => collect b acc
      | _ => return acc
    let terms ← collect e #[]
    let rec go (i : Nat) (b : Expr) (gxs : Array Expr) : MetaM (Option Expr) := do
      if i >= terms.size then
        let keep := xs.filter fun x => b.containsFVar x.fvarId!
        if ← keep.anyM fun x => return !(okC (← inferType x)) then return none
        let full ← mkForallFVars (keep ++ gxs) b
        return if okC full && !full.hasFVar then some full else none
      let t := terms[i]!
      withLocalDeclD (Name.mkSimple s!"_g{i}") (← inferType t) fun gx =>
        go (i + 1) (b.replace fun s => if Expr.eqv s t then some gx else none) (gxs.push gx)
    go 0 e #[]
  peel goal #[]
def tryPf (te? : Option Environment) (goal : Expr) (tac : String) : MetaM (Option Expr) := do
  match te? with
  | none => tryPfRaw goal tac
  | some te =>
    match ← liftForTac te goal with
    | none => pure none
    | some g => return (← runC te (tryPfRaw g tac).run').1
def tryTacs (te? : Option Environment) (g : Expr) (ts : List String := tacs) : MetaM Bool := do
  for t in ts do if (← tryPf te? g t).isSome then return true
  return false
def reduceGround (locals : NameSet) (x : Expr) : MetaM Expr :=
  try
    withCurrHeartbeats <| withOptions (fun o => maxHeartbeats.set o 30000) <|
      Meta.transform x (pre := fun e => do
        if !e.hasLooseBVars && !e.hasFVar && e.isApp && !e.isAppOf ``HPow.hPow &&
            !e.getUsedConstants.any locals.contains then
          try
            let ty ← inferType e
            if ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isConstOf ``Bool then
              let r ← withCurrHeartbeats <| withOptions (fun o => maxHeartbeats.set o 3000) <|
                withTransparency .all <| whnf e
              if r.rawNatLit?.isSome || r.isConstOf ``Bool.true || r.isConstOf ``Bool.false ||
                  r.isAppOfArity ``Int.ofNat 1 || r.isAppOfArity ``Int.negSucc 1 then
                return .done r
          catch _ => pure ()
        return .continue)
  catch _ => pure x
partial def genVals (ty : Expr) (ls : Array Nat) (d : Nat := 2) : MetaM (Array Expr) := do
  let ty ← whnf ty
  let ns := ls.foldl (init := #[0, 1, 2, 3, 5, 7, 10, 100]) fun a n =>
    #[n - 1, n, n + 1].foldl (fun b v => if !b.contains v && b.size < 22 then b.push v else b) a
  if ty.isConstOf ``Nat then return ns.map mkNatLit
  if ty.isConstOf ``Bool then return #[mkConst ``Bool.false, mkConst ``Bool.true]
  if ty.isConstOf ``String then return #[mkStrLit "", mkStrLit "a"]
  if ty.isConstOf ``Int then
    return (ns.extract 0 10).foldl (init := #[]) fun a n =>
      let a := a.push (mkApp (mkConst ``Int.ofNat) (mkNatLit n))
      if n > 0 then a.push (mkApp (mkConst ``Int.negSucc) (mkNatLit (n - 1))) else a
  for (nm, mk, mx) in #[(``UInt8, ``UInt8.ofNat, 255), (``UInt16, ``UInt16.ofNat, 65535),
      (``UInt32, ``UInt32.ofNat, 4294967295), (``UInt64, ``UInt64.ofNat, 18446744073709551615),
      (``USize, ``USize.ofNat, 65535)] do
    if ty.isConstOf nm then
      return ((ns.push mx |>.push (mx - 1)).extract 0 14).map (mkApp (mkConst mk) ∘ mkNatLit)
  if ty.isAppOfArity ``BitVec 1 then
    if let some w := (← whnf ty.appArg!).rawNatLit? then
      let cap := if w >= 64 then 18446744073709551615 else (1 <<< w) - 1
      return ((ns.push cap).extract 0 12).map fun v =>
        mkApp2 (mkConst ``BitVec.ofNat) ty.appArg! (mkNatLit (if cap == 0 then 0 else min v cap))
  if d == 0 then return #[]
  if ty.isAppOfArity ``Option 1 then
    let inn ← genVals ty.appArg! ls (d - 1)
    return #[mkApp (mkConst ``Option.none [0]) ty.appArg!] ++
      (inn.extract 0 4).map (mkApp2 (mkConst ``Option.some [0]) ty.appArg!)
  if ty.isAppOfArity ``List 1 then
    let inn ← genVals ty.appArg! ls (d - 1)
    let z := mkApp (mkConst ``List.nil [0]) ty.appArg!
    if let some v0 := inn[1]? <|> inn[0]? then
      return #[z, mkApp3 (mkConst ``List.cons [0]) ty.appArg! v0 z]
    return #[z]
  if let .const indN lvls := ty.getAppFn then
    if let some (.inductInfo ind) := (← getEnv).find? indN then
      let ps := ty.getAppArgs.extract 0 ind.numParams
      let mut out : Array Expr := #[]
      for cN in ind.ctors.take 4 do
        if let some (.ctorInfo ci) := (← getEnv).find? cN then
          let mut ct := ci.type.instantiateLevelParams ci.levelParams lvls
          let mut ok := true
          for p in ps do
            match ct with | .forallE _ _ b _ => ct := b.instantiate1 p | _ => ok := false
          if !ok then continue
          match ct with
          | .forallE _ dom b _ =>
            if !b.isForall && !(← isProp dom) then
              for v in (← genVals dom ls (d - 1)).extract 0 6 do
                out := out.push (mkAppN (mkConst cN lvls) (ps.push v))
          | _ => out := out.push (mkAppN (mkConst cN lvls) ps)
      return out.extract 0 16
  return #[]
def evalProp (te? : Option Environment) (p : Expr) : MetaM (Option Bool) := do
  if te?.isNone then
    try
      let b ← unsafe Meta.evalExpr Bool (mkConst ``Bool) (← mkDecide p)
      let goal := if b then p else mkApp (mkConst ``Not) p
      match ← tryPfRaw goal "decide" with
      | some pf => if ((← getEnv).toKernelEnv.addDeclCore 100000 10000 (.thmDecl { name := `_psw_boundary_cert, levelParams := [], type := goal, value := pf }) none matches .ok _) then return some b
      | none => pure ()
    catch _ => pure ()
  if ← tryTacs te? p ["decide", "omega", "grind"] then return some true
  if ← tryTacs te? (mkApp (mkConst ``Not) p) ["decide", "omega", "grind"] then return some false
  return none
def evalDiff (te? : Option Environment) (eb eh : Expr) (full : Bool := false) :
    MetaM (Option (String × String)) := do
  if ← isProp eb then
    match ← evalProp te? eb, ← evalProp te? eh with
    | some b, some h => return if b != h then some (toString b, toString h) else none
    | _, _ => return none
  if te?.isNone then
    try
      let sb ← unsafe Meta.evalExpr String (mkConst ``String) (← mkAppM ``reprStr #[eb])
      let sh ← unsafe Meta.evalExpr String (mkConst ``String) (← mkAppM ``reprStr #[eh])
      return if sb != sh then some (sb, sh) else none
    catch _ => pure ()
  try
    let runR := do pure (← Meta.reduce eb false true true, ← Meta.reduce eh false true true)
    let (rb, rh) ← withCurrHeartbeats <| withOptions (fun o => maxHeartbeats.set o 20000) <|
      if full then withTransparency .all runR else runR
    if !(← isDefEq rb rh) then
      let sb := (← ppExpr rb).pretty.replace "\n" " "
      let sh := (← ppExpr rh).pretty.replace "\n" " "
      if sb.length <= 200 && sh.length <= 200 then return some (sb, sh)
    return none
  catch _ => return none
def searchWit (xs : Array Expr) (ls : Array Nat)
    (chk : Array Expr → MetaM (Option (String × String))) (boundary : Bool := false) :
    MetaM (Option (String × String × String)) := do
  let cols ← xs.mapM fun x => do
    let vs ← genVals (← inferType x) ls
    return if boundary then vs.extract 0 3 else vs
  if cols.any Array.isEmpty then return none
  let tups : Array (Array Expr) := if cols.isEmpty then #[#[]] else Id.run do
    let b := cols.map (·[0]!)
    let mut out := #[b]
    for i in [:cols.size] do
      for j in [1:cols[i]!.size] do if out.size < 48 then out := out.push (b.set! i cols[i]![j]!)
    for i in [:cols.size] do
      for k in [i + 1:cols.size] do
        for v1 in cols[i]!.extract 1 (min 4 cols[i]!.size) do
          for v2 in cols[k]!.extract 1 (min 4 cols[k]!.size) do
            if out.size < 48 then out := out.push ((b.set! i v1).set! k v2)
    return out
  let ns ← xs.mapM fun x => return (← x.fvarId!.getUserName).toString
  for tup in tups do
    if let some (b, h) ← chk tup then
      let ps ← (ns.zip tup).mapM fun (n, v) =>
        return s!"{n} = {(← ppExpr v).pretty.replace "\n" " "}"
      return some (if ps.isEmpty then "()" else String.intercalate ", " ps.toList, b, h)
  return none
def searchWitPref (xs : Array Expr) (ls : Array Nat)
    (chk : Array Expr → MetaM (Option (String × String))) :
    MetaM (Option (String × String × String)) := do
  match ← searchWit xs ls chk true with
  | some r => return some r
  | none => searchWit xs ls chk
