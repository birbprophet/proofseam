import Lean.Elab.Command
import Lean.Elab.Frontend
import Lean.Elab.Tactic.Basic
import Lean.Elab.Do.Basic
import Lean.Elab.Tactic.Try
import Lean.Elab.Tactic.Grind.Basic
import Lean.Meta.Eval
import Lean.Meta.Reduce
import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.SCC
open Lean Elab Meta
def stdAx : List Name := [`propext, `Classical.choice, `Quot.sound]
def badAx : List Name := [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]
def tacs : List String := [
  "intros; rfl", "decide", "intros; omega", "intros; decide", "grind", "intros; bv_decide",
  "intros; split <;> first | rfl | omega | decide | grind | bv_decide",
  "intros; simp_all; first | rfl | omega | decide | grind | bv_decide",
  "intro x; cases x <;> first | rfl | omega | decide | grind | bv_decide"
]
def tacsNoBv : List String :=
  (tacs.erase "intros; bv_decide").map (·.replace " | bv_decide" "")
def badExts : List String :=
  ("regularInitAttr builtinInitAttr commandElabAttribute tacticElabAttribute " ++
   "termElabAttribute macroAttribute parserExtension simprocExtension dsimprocExtension " ++
   "sevalSimprocExtension delabAttribute appUnexpanderAttribute externAttr exportAttr " ++
   "metaExt Widget widget Formatter Parenthesizer derivingHandlers lintersExt").splitOn " "
def runC (env : Environment) (m : CoreM α) : IO (α × Core.State) :=
  m.toIO { fileName := "w", fileMap := default, maxHeartbeats := 0 } { env }
def cAx (env : Environment) (n : Name) : IO (Array Name) :=
  (·.1) <$> runC env (Lean.collectAxioms (m := CoreM) n)
def isDigits (s : String.Slice) : Bool := !s.isEmpty && s.all Char.isDigit
def isDigU (s : String.Slice) : Bool := !s.isEmpty && s.all fun ch => ch.isDigit || ch == '_'
def compSfxs : List String := ("eq_def eq_unfold congr_simp splitter sizeOf_spec noConfusion noConfusionType recOn casesOn below brecOn binductionOn ctorIdx toCtorIdx ctorElim ctorElimType inj injEq _sizeOf_1 _sizeOf_inst _flat_ctor _sunfold _unsafe_rec _f _impl").splitOn " "
def hasCompSeg : Name → Bool
  | .str p s => (s.startsWith "_proof_" && isDigU (s.drop 7)) || (s.startsWith "_simp_" && isDigU (s.drop 6)) || (s.startsWith "match_" && isDigits (s.drop 6)) || hasCompSeg p
  | _ => false
def isIndAux (env : Environment) (c : Name) : Bool := match c with
  | .str p s => (compSfxs.contains s || ["elim", "ofNat", "mk"].contains s) && (env.find? p matches some (.inductInfo _) | some (.ctorInfo _))
  | _ => false
def isProofAux (env : Environment) (c : Name) : Bool :=
  (declRangeExt.find? env c).isNone && (env.find? c matches some (.thmInfo _)) && match privateToUserName c with
  | .str _ s => (s.startsWith "_proof_" && isDigU (s.drop 7)) || (s.startsWith "_simp_" && isDigU (s.drop 6)) | _ => false
def isCompName (env : Environment) (c : Name) : Bool :=
  let u := privateToUserName c
  u.isInternalDetail || hasCompSeg u || match u with
  | .str p s => compSfxs.contains s || (s.startsWith "eq_" && isDigits (s.drop 3)) || (s.startsWith "congr_eq_" && isDigits (s.drop 9)) || ((s == "go" || s == "eq") && (isAuxRecursor env p || (p matches .str _ "brecOn")))
  | _ => false
def canonLvl (ps : List Name) : Level → String
  | .zero => "0" | .succ l => s!"S({canonLvl ps l})" | .max a b => s!"M({canonLvl ps a},{canonLvl ps b})" | .imax a b => s!"I({canonLvl ps a},{canonLvl ps b})" | .param n => s!"P{ps.idxOf n}" | .mvar n => s!"V({n.name})"
partial def canonExprM (env : Environment) (ps : List Name) (e : Expr) (normPr : Bool) : StateT Nat Option String := do
  let f ← get; if f == 0 then failure else set (f - 1)
  match e with
  | .bvar i => pure s!"B{i}" | .fvar i => pure s!"F({i.name})" | .mvar i => pure s!"M({i.name})" | .sort l => pure s!"U({canonLvl ps l})" | .app f a => return s!"A({← canonExprM env ps f normPr},{← canonExprM env ps a normPr})" | .lam _ t b _ => return s!"L({← canonExprM env ps t normPr},{← canonExprM env ps b normPr})" | .forallE _ t b _ => return s!"P({← canonExprM env ps t normPr},{← canonExprM env ps b normPr})" | .letE _ t v b _ => return s!"E({← canonExprM env ps t normPr},{← canonExprM env ps v normPr},{← canonExprM env ps b normPr})"
  | .const n ls =>
    if normPr && isProofAux env n then match env.find? n with
      | some (.thmInfo ti) => return s!"PR({← canonExprM env ti.levelParams ti.type false})" | _ => pure s!"C({n};{String.intercalate "," (ls.map (canonLvl ps))})"
    else pure s!"C({n};{String.intercalate "," (ls.map (canonLvl ps))})"
  | .lit (.natVal n) => pure s!"N({n})" | .lit (.strVal s) => pure s!"Q({s.length}:{s})" | .mdata _ b => canonExprM env ps b normPr | .proj n i s => return s!"J({n},{i},{← canonExprM env ps s normPr})"
def canonExpr (env : Environment) (ps : List Name) (e : Expr) (normPr : Bool := false) (fuel : Nat := 2000) : Option String := (canonExprM env ps e normPr).run' fuel
def canonEq (envB envH : Environment) (psB psH : List Name) (eB eH : Expr) : Bool :=
  psB.length == psH.length && ((psB == psH && Expr.eqv eB eH) || match canonExpr envB psB eB true, canonExpr envH psH eH true with | some sB, some sH => sB == sH | _, _ => false)
def isExtMatch (env : Environment) (c : Name) : Bool := match privateToUserName c with
  | .str p s => s.startsWith "match_" && isDigits (s.drop 6) && (env.find? p matches some (.defnInfo _) | some (.thmInfo _)) | _ => false
def isGenAux (env : Environment) (extM : Bool) (c : Name) : Bool := (declRangeExt.find? env c).isNone && (Meta.isMatcherCore env c || (extM && isExtMatch env c) || isAuxRecursor env c || env.isProjectionFn c || isNoConfusion env c || isIndAux env c || isCompName env c)
def auxOwner (env : Environment) (n : Name) : Name :=
  let rec go : Nat → Name → Name
    | f + 1, .str p _ => if (declRangeExt.find? env p).isSome then p else go f p
    | f + 1, .num p _ => go f p | _, _ => .anonymous
  let o := go 8 n; if o == .anonymous then go 8 (privateToUserName n) else o
def proofOwner (env : Environment) (ls : NameSet) (n : Name) : Name :=
  let rec go : Nat → Name → Name
    | f + 1, .str p _ => if ls.contains p && !isProofAux env p then p else go f p
    | f + 1, .num p _ => go f p | _, _ => .anonymous
  let o := go 8 n; if o == .anonymous then go 8 (privateToUserName n) else o
def privMod : Name → Name
  | .num p _ => let rec s : Name → Name
      | .str .anonymous "_private" => .anonymous | .str q k => .str (s q) k | .num q k => .num (s q) k | .anonymous => .anonymous
    s p
  | .str p _ => privMod p | .anonymous => .anonymous
def isVisMove (a b : Name) : Bool := a != b && match isPrivateName a, isPrivateName b with
  | true, true => privateToUserName a == privateToUserName b
  | true, false => let (u, m) := (privateToUserName a, privMod a); u == b || (m != .anonymous && (m ++ u) == b)
  | false, _ => false
def ciEqv (envB envH : Environment) : ConstantInfo → ConstantInfo → Bool
  | .defnInfo x, .defnInfo y | .opaqueInfo x, .opaqueInfo y => canonEq envB envH x.levelParams y.levelParams x.type y.type && canonEq envB envH x.levelParams y.levelParams x.value y.value
  | .thmInfo x, .thmInfo y | .axiomInfo x, .axiomInfo y | .ctorInfo x, .ctorInfo y | .recInfo x, .recInfo y => canonEq envB envH x.levelParams y.levelParams x.type y.type
  | .inductInfo x, .inductInfo y => canonEq envB envH x.levelParams y.levelParams x.type y.type && x.ctors == y.ctors
  | _, _ => false
def localDeps (env : Environment) (ls : NameSet) (wv : Bool) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some ci =>
    let vs := if wv then ci.value?.map Expr.getUsedConstants |>.getD #[] else #[]
    (ci.type.getUsedConstants ++ vs).filter ls.contains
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
def thmSig (env : Environment) (ls : NameSet) (n : Name) : Option String :=
  let ce (ps : List Name) (e : Expr) := (canonExpr env ps e).getD s!"H:{e.hash}"
  let cs (ps : List Name) (c : Name) := ((env.find? c).map (ce ps ·.type)).getD ""
  let dep (d : Name) := match env.find? d with
    | some (.defnInfo v) => s!"{d}:{ce v.levelParams v.type}:{ce v.levelParams v.value}" | some (.inductInfo v) => s!"{d}:{ce v.levelParams v.type}:{v.ctors.map (cs v.levelParams)}"
    | some ci => s!"{d}:{ce ci.levelParams ci.type}" | none => d.toString
  match env.find? n with
  | some (.thmInfo ti) => some s!"{ti.levelParams.length}:{ce ti.levelParams ti.type}|{(transDeps env ls false n).toList.map dep}"
  | _ => none
def thmMap (env : Environment) (ls : Array Name) (ns : Array Name) : Json :=
  let s := ls.foldl NameSet.insert {}
  .mkObj (ns.toList.filterMap fun n => (thmSig env s n).map fun sg => (n.toString, .str sg))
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
partial def peelMatch (b h : Expr)
    (k : Array Expr → Expr → Expr → Expr → Expr → MetaM α) : MetaM α := do
  let rec hypotheses (e acc : Expr) : MetaM (Expr × Expr) := do
    if let .forallE _ t body _ := e then
      if !body.hasLooseBVars && (← isProp t) then
        let next := if acc.isConstOf ``True then t else mkApp2 (mkConst ``And) acc t
        return ← hypotheses body next
    return (acc, e)
  let rec go (be he pb ph : Expr) (dxs : Array Expr) : MetaM α := do
    let (pb, cb) ← hypotheses be pb
    let (ph, ch) ← hypotheses he ph
    if let (.forallE nb tb bb _, .forallE _ th bh _) := (cb, ch) then
      if !(← isProp tb) then
        if !(← isProp th) then
          if ← isDefEq tb th then
            return ← withLocalDeclD nb tb fun x =>
              go (bb.instantiate1 x) (bh.instantiate1 x) pb ph (dxs.push x)
    k dxs pb cb ph ch
  go b h (mkConst ``True) (mkConst ``True) #[]
partial def peelClauseBinders {α : Type} (b h : Expr) (dxs hB hH : Array Expr)
    (k : Array Expr → Array Expr → Expr → Array Expr → Expr → MetaM α) : MetaM α := do
  match b, h with
  | .forallE nb tb bb _, .forallE _ th bh _ =>
    if ← isDefEq tb th then
      withLocalDeclD nb tb fun x => do
        if ← isProp tb then
          peelClauseBinders (bb.instantiate1 x) (bh.instantiate1 x) dxs (hB.push tb) (hH.push th) k
        else
          peelClauseBinders (bb.instantiate1 x) (bh.instantiate1 x) (dxs.push x) hB hH k
    else if ← isProp tb then
      withLocalDeclD nb tb fun x => peelClauseBinders (bb.instantiate1 x) h dxs (hB.push tb) hH k
    else if ← isProp th then
      withLocalDeclD nb th fun x => peelClauseBinders b (bh.instantiate1 x) dxs hB (hH.push th) k
    else k dxs hB b hH h
  | .forallE nb tb bb _, _ =>
    if ← isProp tb then
      withLocalDeclD nb tb fun x => peelClauseBinders (bb.instantiate1 x) h dxs (hB.push tb) hH k
    else k dxs hB b hH h
  | _, .forallE nb tb bb _ =>
    if ← isProp tb then
      withLocalDeclD nb tb fun x => peelClauseBinders b (bb.instantiate1 x) dxs hB (hH.push tb) k
    else k dxs hB b hH h
  | _, _ => k dxs hB b hH h
def usesHyp : Nat → Expr → Bool
  | k, .mdata _ b => usesHyp k b | 0, .lam _ _ b _ => b.hasLooseBVar 0 | k + 1, .lam _ _ b _ => usesHyp k b | _, _ => false
def proveImpl (te? : Option Environment) (hasBv : Bool) (vfs : Array Expr) (uB uH : Expr) : MetaM (Bool × Bool) := do
  let imp (a b : Expr) : Expr := .forallE .anonymous a b .default
  let ts := if hasBv then tacs.take 6 ++ [tacs[7]!, "intros; solve_by_elim"]
    else tacsNoBv.take 5 ++ [tacsNoBv[6]!, "intros; solve_by_elim"]
  let chkGen (src dst : Expr) : MetaM Bool := do
    if vfs.any fun f => dst.containsFVar f.fvarId! && !src.containsFVar f.fvarId! then return false
    let g ← mkForallFVars vfs (imp src dst); let triv := tryTacs te? (← mkForallFVars vfs dst) ["intros; rfl", "intros; omega", "intros; grind"]
    if te?.isNone then
      if (← tryPf none g "intros; solve_by_elim").any (usesHyp vfs.size) then return true
      if vfs.isEmpty then return false
      if ← triv then return false
      return (← tryPf none g "intros; grind").any (usesHyp vfs.size)
    if ← triv then return false
    return (← tryPf te? g "intros; solve_by_elim").isSome
  let chk (src dst : Expr) : MetaM Bool := do
    if Expr.eqv src dst then return true
    let direct ← peelMatch src dst fun dxs ps cs pd cd => do
      let implies (a b : Expr) : MetaM Bool := do
        if Expr.eqv a b || b.isConstOf ``True then return true
        tryTacs te? (← mkForallFVars (vfs ++ dxs) (imp a b)) ts
      if !(← implies pd ps) then return false
      if Expr.eqv cs cd then return true
      if let .forallE _ dom _ _ := cd then if !(← isProp dom) then return false
      if vfs.any fun f => cd.containsFVar f.fvarId! && !cs.containsFVar f.fvarId! then return false
      if pd.isConstOf ``True then return ← implies cs cd
      if ← implies pd cd then return ← implies cs cd
      implies pd (imp cs cd)
    if direct then return true else chkGen src dst
  return (← chk uB uH, ← chk uH uB)
def mkF (nm dk k d msg : String) (cov unf : Array String := #[]) (w : Option (String × String × String) := none) (target : Option Name := none)
    (orig : Option String := some "direct") (causes : Array String := #[]) (clauses : Array Json := #[]) : Json :=
  let b : List (String × Json) := [
    ("name", .str nm), ("declKind", .str dk), ("kind", .str k), ("direction", .str d),
    ("coveringTheorems", .arr (cov.map .str)), ("unfoldedDeps", .arr (unf.map .str)),
    ("detail", .str msg), ("unmentioned", .bool false)]
  let b := match target with | some n => ("renamedTo", .str n.toString) :: b | none => b
  let b := match orig with | some o => ("origin", .str o) :: b | none => b
  let b := if causes.isEmpty then b else ("causedBy", .arr (causes.map .str)) :: b
  let b := if clauses.isEmpty then b else ("clauses", .arr clauses) :: b
  match w with
  | none => .mkObj b
  | some (i, bo, ho) => .mkObj (b ++ [("witness", .mkObj [("input", .str i), ("baseOutcome", .str bo), ("headOutcome", .str ho)])])
partial def andParts (e : Expr) : Array Expr :=
  match e with
  | .app (.app (.const ``And _) a) b => andParts a ++ andParts b
  | .mdata _ b => andParts b
  | _ => #[e]
partial def hasConjConclusion (e : Expr) : Bool :=
  match e with
  | .forallE _ _ b _ => hasConjConclusion b
  | .mdata _ b => hasConjConclusion b
  | .app (.app (.const ``And _) _) _ => true
  | _ => false
def mkClause (idx : Nat) (dir base head : String)
    (w : Option (String × String × String) := none) : Json :=
  let b : List (String × Json) := [
    ("index", (idx : Json)), ("direction", .str dir),
    ("base", .str base), ("head", .str head)]
  match w with
  | none => .mkObj b
  | some (i, bo, ho) => .mkObj (b ++ [("witness", .mkObj [("input", .str i), ("baseOutcome", .str bo), ("headOutcome", .str ho)])])
structure CmpOut where
  kind : String
  dir : String
  unf : Array String
  wit : Option (String × String × String)
  clauses : Array Json
  deriving Inhabited
def isObjTag : Expr → Bool
  | .lam _ _ b _ => isObjTag b | .app (.app (.const `getObjTagNat _) _) (.bvar 0) => true | _ => false
def enumImpl (env : Environment) (md : ModuleData) (d : DefinitionVal) : Name → Bool
  | n@(.str (.str p "ctorIdx") "_impl") => (declRangeExt.find? env n).isNone && Compiler.getImplementedBy? env n.getPrefix == some n && md.constNames.contains p && isObjTag d.value && match env.find? p with
      | some (.inductInfo iv) => iv.ctors.length >= 2 | _ => false
  | _ => false
def stagePfx (tDir : String) : String := match (System.FilePath.mk tDir).parent with
  | some par => s!"{par}{System.FilePath.pathSeparator}" | none => s!"{tDir}{System.FilePath.pathSeparator}"
def parseMods (s : String) : Array Name :=
  (s.splitOn ",").toArray.filterMap fun x => let t := x.trimAscii.toString; if t.isEmpty then none else some ((t.splitOn ".").foldl Name.str .anonymous)
def collectDecls (sp : SearchPath) (tDir : String) (ms : Array Name)
    (env : Environment) : IO (Array Name) := do
  searchPathRef.set ([System.FilePath.mk tDir] ++ sp)
  let tPfx := stagePfx tDir
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let p : String ← try pure (← findOLean m).toString catch _ => pure ""
    if ms.contains m || p.startsWith tPfx then
      for n in env.header.moduleData[i]!.constNames do
        if !seen.contains n then
          seen := seen.insert n
          out := out.push n
  return out
def collectScope (sMs : Array Name) (env : Environment) : NameSet := Id.run do
  let mut out : NameSet := {}; if sMs.isEmpty then return out
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!; let hitM := sMs.any (·.isPrefixOf m)
    for n in env.header.moduleData[i]!.constNames do if hitM || sMs.any (fun p => p.isPrefixOf n || p.isPrefixOf (privateToUserName n)) then out := out.insert n
  return out
partial def tgtImps (sp : SearchPath) (tDir : String) (seen : NameSet) (ms : Array Name) : IO (Array Import) := do
  searchPathRef.set ([System.FilePath.mk tDir] ++ sp)
  let tPfx := stagePfx tDir
  let uPfx := s!"{tPfx}u{System.FilePath.pathSeparator}"
  let vis ← IO.mkRef ({} : NameSet)
  let ord ← IO.mkRef (#[] : Array (Name × Array Import))
  let rec go (m : Name) : IO Unit := do
    if (← vis.get).contains m then return
    vis.modify (·.insert m)
    let p := (← findOLean m).toString
    if !p.startsWith tPfx || (p.startsWith uPfx && seen.contains m) then return
    let (md, _) ← readModuleData p
    for x in md.imports do go x.module
    ord.modify (·.push (m, md.imports))
  for m in ms do go m
  let ts := (← ord.get).foldl (fun a (m, _) => a.insert m) ({} : NameSet)
  let mut imps : Array Import := #[]
  let mut impS : NameSet := {}
  for (_, is) in ← ord.get do
    for x in is do
      if !ts.contains x.module && !impS.contains x.module then
        impS := impS.insert x.module
        imps := imps.push { x with importAll := true }
  return imps
def closed (env : Environment) (rs : Array Import) : Bool := Id.run do
  let ns := env.header.moduleNames
  let mut ix : NameMap Nat := {}
  for i in [:ns.size] do ix := ix.insert ns[i]! i
  let mut vis : NameSet := {}
  let mut q := rs.map (·.module)
  while !q.isEmpty do
    let m := q.back!; q := q.pop
    if vis.contains m then continue
    vis := vis.insert m
    match ix.find? m with
    | some i => q := q ++ env.header.moduleData[i]!.imports.map (·.module)
    | none => return false
  return vis.size == ns.size
def auditRaw (sysLib : String) (sp : SearchPath) (tDir : String) (doneU : NameSet)
    (env : Environment) (pre : Option (Array Import × Environment)) : IO (Option String × Bool × NameSet × Bool) := do
  searchPathRef.set ([System.FilePath.mk tDir] ++ sp)
  let tPfx := stagePfx tDir
  let uPfx := s!"{tPfx}u{System.FilePath.pathSeparator}"
  let badE (n : Name) := badExts.any fun k => (n.toString.splitOn k).length > 1
  let mut extM := false
  let mut hasExt := false
  let mut seenU := doneU
  let mut tgtSet : NameSet := {}
  let mut tgtIdxs : Array Nat := #[]
  let mut uNew : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let p : String ← try pure (← findOLean m).toString catch _ => pure ""
    let isStd := p.startsWith sysLib && ((`Init).isPrefixOf m || (`Std).isPrefixOf m ||
      (`Lean).isPrefixOf m || (`Lake).isPrefixOf m)
    if isStd || (p.startsWith uPfx && seenU.contains m) then continue
    let isTgt := p.startsWith tPfx
    if !isTgt then hasExt := true
    let md := env.header.moduleData[i]!
    let bad? : Option String :=
      (md.entries.findSome? fun (en, _) =>
        if badE en then some s!"untrusted extension {en} in {m}" else none) <|>
      md.constNames.findSome? fun n =>
        if isExtern env n then some s!"extern declaration {n}"
        else match env.find? n with
          | some (.defnInfo d) =>
            if d.safety == .unsafe && !enumImpl env md d n then some s!"unsafe def {n}" else none
          | some (.opaqueInfo o) => if o.isUnsafe then some s!"unsafe opaque {n}" else none
          | _ => none
    if let some msg := bad? then
      if isTgt then return (some msg, extM, seenU, hasExt) else extM := true
    if isTgt then
      tgtSet := tgtSet.insert m
      tgtIdxs := tgtIdxs.push i
      if p.startsWith uPfx then uNew := uNew.push m
  if !tgtIdxs.isEmpty then
    let ok ← try
      let mut imps : Array Import := #[]
      let mut impS : NameSet := {}
      let mut nc : Std.HashMap Name ConstantInfo := {}
      let mut szOk := true
      for i in tgtIdxs do
        let md := env.header.moduleData[i]!
        if md.constNames.size != md.constants.size then szOk := false
        for x in md.imports do
          if !tgtSet.contains x.module && !impS.contains x.module then
            impS := impS.insert x.module
            imps := imps.push { x with importAll := true }
        for n in md.constNames, ci in md.constants do nc := nc.insert n ci
      let e0 ← match pre with
        | some (ds, e) => if ds == imps then pure e else importModules imps {} (loadExts := false)
        | none => importModules imps {} (loadExts := false)
      discard <| e0.toKernelEnv.replay nc
      pure szOk
    catch _ => pure false
    if !ok then return (some "kernel replay failed", extM, seenU, hasExt)
    for m in uNew do seenU := seenU.insert m
  return (none, extM, seenU, hasExt)
structure MissMeta where
  name : Name
  val : TheoremVal
  deps : NameSet
  hasChDep : Bool
  hasSubj : Bool
  canonKey : Option String
structure AddMeta where
  name : Name
  val : TheoremVal
  thSub : Expr
  target' : NameSet
  hasChDep : Bool
  canonKey : Option String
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
    emit findings uses (thmMap bR bN (bThms.filter keep)) (thmMap hR hN (hThms.filter keep))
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

def gTok : List String := "native_decide run_tac run_meta run_elab run_cmd by_elab include_str".splitOn " "
def gKinds : List Name := [`Lean.byElab, `Lean.includeStr, `Lean.runCmd, `Lean.runElab, `Lean.runMeta,
  `Lean.Parser.Tactic.runTac, `Lean.Parser.Tactic.nativeDecide, `Lean.Parser.Command.eval, `Lean.Parser.Command.evalBang,
  `Lean.Parser.Command.initialize, `Lean.Parser.Command.elab, `Lean.Parser.Command.elab_rules, `Lean.Parser.Term.unsafe,
  `Lean.Parser.Term.privateDecl]
def gQuot : List Name := [`Lean.Parser.Term.quot, `Lean.Parser.Term.precheckedQuot, `Lean.Parser.Term.dynamicQuot,
  `Lean.Parser.Command.quot, `Lean.Parser.Tactic.quot, `Lean.Parser.Tactic.quotSeq]
def gScope : List String := "open set_option variable include omit universe".splitOn " "
def gAnti : Name → Bool
  | .str _ a => (a.splitOn "antiquot").length > 1
  | _ => false
def gScopeOk : Name → Bool
  | .str `Lean.Parser.Command x => gScope.contains x
  | _ => false
def gAuto (c : Name) : Bool := match c with
  | .str _ s => s.startsWith "_auto"
  | _ => false
def gCmds : List String := ("declaration namespace section end open variable universe attribute moduleDoc eoi " ++
  "noncomputableSection set_option check check_failure reduce export include omit notation mixfix deriving").splitOn " "
def gAttrs : List String := "simp instance ext deprecated specialize grind".splitOn " "
def gSimple : List String := ("inline noinline macro_inline reducible irreducible semireducible match_pattern expose " ++
  "induction_eliminator cases_eliminator elab_as_elim refl symm trans default_instance nolint norm_cast push_cast coe simps " ++
  "step discriminant global_simps rust_loop rust_loop_body rust_trait_impl").splitOn " "
def gOpts : List String := ("maxHeartbeats maxRecDepth maxSynthPendingDepth synthInstance pp trace linter autoImplicit " ++
  "relaxedAutoImplicit tactic simprocs diagnostics profiler backward warningAsError exponentiation grind match").splitOn " "
def gRoot : Name → String
  | .str .anonymous s => s
  | .str p _ => gRoot p
  | .num p _ => gRoot p
  | .anonymous => ""
partial def gHead : Syntax → Option String
  | .atom _ v => some v.trimAscii.toString
  | .node _ _ cs => cs.findSome? gHead
  | _ => none
def gOut (n tag : String) (ic : Parser.InputContext) (p : String.Pos.Raw) (t : String) : IO α := do
  IO.println s!"{n}:GATE:{tag}:{(ic.fileMap.toPosition p).line}:{t}"
  (← IO.getStdout).flush
  IO.Process.exit 0
def gBad (n : String) (ic : Parser.InputContext) (s : Syntax) (t : String) : IO α :=
  gOut n "BAD" ic (s.getPos?.getD 0) t
def gAeneasAttrs : List Name := [`Aeneas.Discriminant.readDiscriminant, `Aeneas.Extract.rustType, `Aeneas.Extract.rustTraitDecl, `Aeneas.Extract.rustFun, `Aeneas.Extract.rustTraitImpl, `Aeneas.Extract.rustConst]
def gAttrOk (a : Syntax) : Bool := match a.getKind with
  | .str `Lean.Parser.Attr "simple" => a[0]!.isIdent && gSimple.contains a[0]!.getId.toString
  | .str `Lean.Parser.Attr nm => gAttrs.contains nm
  | k => gAeneasAttrs.contains k
def gOptOk (o : Syntax) : Bool :=
  o.isIdent && gOpts.contains (gRoot o.getId.eraseMacroScopes) && !(`trace.profiler).isPrefixOf o.getId.eraseMacroScopes
partial def gScan (src raw : Bool) (s : Syntax) : Option (Syntax × String) := match s with
  | .node _ k cs =>
    if k == `Lean.Parser.Command.docComment || k == `Lean.Parser.Command.moduleDoc then
      if cs[1]!.getKind == `Lean.Parser.Command.commentBody then none else some (s, "structured docstring")
    else if gKinds.contains k then some (s, k.toString)
    else if raw && k == `Lean.Parser.Command.unsafe then some (s, "unsafe")
    else if raw && (gQuot.contains k || gAnti k) then some (s, "quotation")
    else if src && k == `Lean.Parser.Term.attrInstance && !gAttrOk cs[1]! then
      some (s, s!"attribute {if cs[1]![0]!.isIdent then cs[1]![0]!.getId.toString else (gHead cs[1]!).getD ""}")
    else if raw && ((k matches .str _ "valConfigItem") || k == `Lean.Parser.Tactic.config) then some (s, "config")
    else if ((k matches .str _ "set_option") || (k matches .str _ "setOption")) && !gOptOk cs[1]! then some (s, s!"set_option {cs[1]!.getId}")
    else cs.findSome? (gScan src raw)
  | .atom _ v => let t := v.trimAscii.toString; if gTok.contains t then some (s, t) else none
  | .ident _ _ v _ =>
    if v.components.contains `native then some (s, "native")
    else if raw && v.components.any gAuto then some (s, "auto name")
    else if raw && v.components.contains `autoParam then some (s, "autoParam")
    else none
  | .missing => if src then some (s, "missing syntax") else none
def gChk (n : String) (ic : Parser.InputContext) (s : Syntax) : IO Unit := match gScan true true s with
  | some (x, t) => gBad n ic x t
  | none => pure ()
def gCmdOk : Name → Bool
  | .str `Lean.Parser.Command s => gCmds.contains s || s == "in" || s == "mutual"
  | .str .anonymous "lemma" => true
  | _ => false
partial def gCmd (n : String) (ic : Parser.InputContext) (c : Syntax) : IO Unit := do
  let k := c.getKind
  if k == `Lean.Parser.Command.in then
    if !gScopeOk c[0]!.getKind then gBad n ic c "in"
    gCmd n ic c[0]!
    gCmd n ic c[2]!
  else if k == `Lean.Parser.Command.mutual then
    c[1]!.getArgs.forM (gCmd n ic)
  else
    if !gCmdOk k then gBad n ic c ((gHead c).getD k.toString)
    gChk n ic c
def gReviewed : List Name := [`Mathlib.Tactic.Ring.ring1, `Mathlib.Tactic.RingNF.ringNF, `Mathlib.Tactic.linarith,
  `Mathlib.Tactic.nlinarith, `Mathlib.Tactic.Positivity.positivity, `Mathlib.Tactic.normNum, `Mathlib.Tactic.normNum1,
  `Mathlib.Tactic.GCongr.gcongr]
def gTrap (n : String) (ln : IO.Ref Nat) (t : String) : IO α := do
  IO.println s!"{n}:GATE:BAD:{← ln.get}:{t}"
  (← IO.getStdout).flush
  IO.Process.exit 0
unsafe def gTrapU (n : String) (ln : IO.Ref Nat) (t : String) : Syntax :=
  match unsafeIO (gTrap n ln t : IO Syntax) with
  | .ok x => x
  | .error _ => .missing
@[implemented_by gTrapU] opaque gTrapP (n : String) (ln : IO.Ref Nat) (t : String) : Syntax
def gWrap (attr : KeyedDeclsAttribute γ) (w : KeyedDeclsAttribute.AttributeEntry γ → γ) (env : Environment) : Environment :=
  let f := fun (e : KeyedDeclsAttribute.AttributeEntry γ) => { e with value := w e }
  attr.ext.ext.modifyState env fun ss =>
    { ss with
      stateStack := ss.stateStack.map fun st =>
        { st with state := { st.state with table := st.state.table.fold (fun t k es => t.insert k (es.map f)) {} } }
      scopedEntries := { map := ss.scopedEntries.map.fold (fun m ns bs => m.insert ns (bs.map f)) {} } }
partial def gCmdBad (ck : NameSet) (s : Syntax) : Option String := match s with
  | .node _ k cs =>
    if ck.contains k && !gCmdOk k then some k.toString
    else if k == `Lean.Parser.Command.in && !gScopeOk cs[0]!.getKind then some "in"
    else cs.findSome? (gCmdBad ck)
  | _ => none
def gStub (n : String) (ln : IO.Ref Nat) (env : Environment) : IO Environment := do
  let lib := (← IO.FS.realPath ((← findSysroot) / "lib" / "lean")).toString ++ "/"
  let tc ← env.header.moduleNames.mapM fun m => return (← IO.FS.realPath (← findOLean m)).toString.startsWith lib
  let ck : NameSet := match (Parser.parserExtension.getState env).categories.find? `command with
    | some c => c.kinds.foldl (fun s k _ => s.insert k) {}
    | none => {}
  let core : {γ : Type} → KeyedDeclsAttribute.AttributeEntry γ → Bool := fun e =>
    e.isBuiltin ||
      match env.getModuleIdxFor? e.declName with
      | some i => tc[i.toNat]!
      | none => true
  let ok : {γ : Type} → KeyedDeclsAttribute.AttributeEntry γ → Bool := fun e => core e || gReviewed.contains e.key
  let dep := fun (k : Name) => s!"dependency elaborator {k}"
  let chk : Bool → Name → Syntax → IO Unit := fun src k stx => match gScan src false stx with
    | some (_, t) => gTrap n ln s!"{t} in {k}"
    | none => pure ()
  let mac := fun (k : Name) (out : Syntax) => match gScan true true out, gCmdBad ck out with
    | some (_, t), _ => gTrapP n ln s!"{t} via {k}"
    | none, some t => gTrapP n ln s!"{t} via {k}"
    | none, none => out
  return env
    |> gWrap Term.termElabAttribute (fun e => if ok e then fun s t => do chk true e.key s; e.value s t
        else fun _ _ => gTrap n ln (dep e.key))
    |> gWrap Tactic.tacticElabAttribute (fun e => if ok e then fun s => do chk true e.key s; e.value s
        else fun _ => gTrap n ln (dep e.key))
    |> gWrap Command.commandElabAttribute (fun e => if ok e then fun s => do chk false e.key s; e.value s
        else fun _ => gTrap n ln (dep e.key))
    |> gWrap Do.doElemElabAttribute (fun e => if ok e then fun s c => do chk true e.key s; e.value s c
        else fun _ _ => gTrap n ln (dep e.key))
    |> gWrap Tactic.Try.tryTacticElabAttribute (fun e => if ok e then fun s => do chk true e.key s; e.value s
        else fun _ => gTrap n ln (dep e.key))
    |> gWrap Tactic.Grind.grindTacElabAttribute (fun e => if ok e then fun s => do chk true e.key s; e.value s
        else fun _ => gTrap n ln (dep e.key))
    |> gWrap macroAttribute (fun e => if core e then e.value else fun s => do return mac e.key (← e.value s))
def gate (n f m : String) (ds : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut opts := Options.empty.setBool `Elab.async false
  for d in ds do
    match (d.drop 2).toString.splitOn "=" with
    | k :: v :: r =>
      let nm := k.toName
      let val := "=".intercalate (v :: r)
      opts ← match (← getOptionDecls).find? nm with
        | some decl => Language.Lean.setOption opts decl nm val
        | none => pure (opts.set nm val)
    | _ => throw <| IO.userError s!"bad option {d}"
  let ic := Parser.mkInputContext (← IO.FS.readFile f) f
  let (hdr, ps, msgs) ← Parser.parseHeader ic
  if msgs.hasErrors || ps.recovering then gOut n "PARSE" ic ps.pos "header"
  gChk n ic hdr.raw
  unsafe enableInitializersExecution
  let (env, msgs) ← processHeader hdr opts msgs ic (leakEnv := true) (mainModule := m.toName)
  if msgs.hasErrors then throw <| IO.userError s!"gate import error: {String.intercalate "; " (← msgs.toList.mapM fun m => do return s!"{m.pos.line}: {← m.data.toString}")}"
  let ln ← IO.mkRef 0
  let cd ← compileDeclsRef.get
  compileDeclsRef.set fun ds o => do
    for d in ds do
      if let some ci := (← getEnv).find? d then
        if ci.type.isConstOf ``Lean.Syntax && !gAuto d then gTrap n ln s!"Syntax constant {d}"
    cd ds o
  let mut cs := Command.mkState (← gStub n ln env) msgs opts
  let mut ps := ps
  repeat
    let sc := cs.scopes.head!
    let cpos := ps.pos
    let ctx := { env := cs.env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls }
    let (cmd, ps', msgs') := Parser.parseCommand ic ctx ps cs.messages
    if ps'.recovering || msgs'.toList.length != cs.messages.toList.length then gOut n "PARSE" ic cpos "command"
    gCmd n ic cmd
    ps := ps'
    if cmd.isOfKind `Lean.Parser.Command.eoi then break
    ln.set (ic.fileMap.toPosition cpos).line
    let cctx := { cmdPos := cpos, fileName := f, fileMap := ic.fileMap, snap? := none, cancelTk? := none }
    match ← EIO.toIO' ((Command.elabCommandTopLevel cmd cctx).run cs) with
    | .error _ => throw <| IO.userError "gate elaboration exception"
    | .ok (_, cs') => cs := cs'
    if let some e := cs.messages.toList.find? (·.severity == .error) then
      IO.println s!"{n}:GATE:ELAB:{e.pos.line}:{(← e.data.toString).replace "\n" " "}"
      (← IO.getStdout).flush
      IO.Process.exit 0
    match cs.env.constants.map₂.foldl (fun r c ci => r <|> if ci.type.isConstOf ``Lean.Syntax && !gAuto c then some c else none) none with
    | some c => gBad n ic cmd s!"Syntax constant {c}"
    | none => pure ()
  IO.println s!"{n}:GATE:OK"

def main (args : List String) : IO Unit := do
  match args with
  | "gate" :: n :: f :: m :: ds => gate n f m ds
  | ["lp", m] => IO.println s!"PSW_LP:{m}:{(← IO.getEnv "LEAN_PATH").getD ""}"
  | [bD, hD] => runMain false bD hD
  | ["--hashes", bD, hD] => runMain true bD hD
  | _ => throw <| IO.userError "expected baseDir headDir"
