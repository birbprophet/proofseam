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
