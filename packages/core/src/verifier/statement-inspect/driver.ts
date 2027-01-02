import * as Arr from "effect/Array";

import { MAX_STATEMENT_CLOSURE_CONSTS } from "./schema.ts";

export const buildStatementInspectorSource = (
  stdAllowedPrefixes: ReadonlyArray<string>
): string => {
  const stdList = Arr.join(
    Arr.map(stdAllowedPrefixes, (p) => `\`${p}`),
    ", "
  );
  return `import Lean.Environment
import Lean.PrettyPrinter
open Lean Meta

private local instance : MonadEnv (ReaderT Environment IO) := ⟨read, fun _ => pure ()⟩

def stdOk (m : Name) : Bool :=
  (\`Init).isPrefixOf m || ([${stdList}] : List Name).any (·.isPrefixOf m)

def metaRoots : List Name := []
def isMetaModule (m : Name) : Bool := metaRoots.any (·.isPrefixOf m)

def isForbiddenAx (n : Name) : Bool :=
  let s := n.toString
  (n matches .str _ "sorryAx") || s == "Lean.ofReduceBool" || s == "Lean.ofReduceNat" ||
    s == "Lean.trustCompiler" || (s.splitOn ".").contains "_native"

def isIndAux (env : Environment) : Name → Bool
  | .str p s =>
    ("noConfusionType ctorIdx ctorElimType elim ofNat mk inj injEq sizeOf_spec _sizeOf_1 _sizeOf_inst _flat_ctor".splitOn " ").contains s &&
      match env.find? p with
      | some (.inductInfo _) => true
      | some (.ctorInfo _) => true
      | _ => false
  | _ => false

def dieCode {α : Type} (code : String) (msg : String) : IO α :=
  throw <| IO.userError s!"{code} {msg}"

def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc seg => Name.mkStr acc seg) Name.anonymous

def constKind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo di => match di.hints with | .abbrev => "abbrev" | _ => "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

partial def normExprMemo (memo : IO.Ref (ExprMap String)) (e : Expr) : IO (Except String String) := do
  if let some s := (← memo.get)[e]? then return .ok s
  let res ← match e with
    | .bvar i => pure (.ok s!"B{i}")
    | .sort u => pure (.ok s!"S({u})")
    | .const n ls => pure (.ok s!"C({n},{ls})")
    | .app f a => do
      match ← normExprMemo memo f with
      | .error err => pure (.error err)
      | .ok fs =>
        match ← normExprMemo memo a with
        | .error err => pure (.error err)
        | .ok as => pure (.ok s!"A({fs},{as})")
    | .lam _ t b _ => do
      match ← normExprMemo memo t with
      | .error err => pure (.error err)
      | .ok ts =>
        match ← normExprMemo memo b with
        | .error err => pure (.error err)
        | .ok bs => pure (.ok s!"L({ts},{bs})")
    | .forallE _ t b _ => do
      match ← normExprMemo memo t with
      | .error err => pure (.error err)
      | .ok ts =>
        match ← normExprMemo memo b with
        | .error err => pure (.error err)
        | .ok bs => pure (.ok s!"F({ts},{bs})")
    | .letE _ t v b _ => do
      match ← normExprMemo memo t with
      | .error err => pure (.error err)
      | .ok ts =>
        match ← normExprMemo memo v with
        | .error err => pure (.error err)
        | .ok vs =>
          match ← normExprMemo memo b with
          | .error err => pure (.error err)
          | .ok bs => pure (.ok s!"E({ts},{vs},{bs})")
    | .lit (.natVal n) => pure (.ok s!"N{n}")
    | .lit (.strVal s) => pure (.ok s!"Q{s.toUTF8.toList}")
    | .mdata _ inner => normExprMemo memo inner
    | .proj n i inner => do
      match ← normExprMemo memo inner with
      | .error err => pure (.error err)
      | .ok is => pure (.ok s!"P({n},{i},{is})")
    | .fvar _ => pure (.error "unexpected fvar in kernel expression")
    | .mvar _ => pure (.error "unexpected mvar in kernel expression")
  if let .ok s := res then
    memo.modify (·.insert e s)
  return res

def ppExprFull (env : Environment) (e : Expr) : IO String := do
  let opts := Options.empty
    |>.setBool \`pp.all true
    |>.setBool \`pp.notation false
    |>.setBool \`pp.fullNames true
    |>.setBool \`pp.explicit true
    |>.setBool \`pp.universes true
    |>.setBool \`pp.mvars false
    |>.setBool \`pp.unicode.fun false
    |>.setBool \`pp.proofs true
    |>.setBool \`pp.deepTerms true
  let m : MetaM String := do
    let fmt ← ppExpr e
    pure (fmt.pretty 100000)
  match ← ((m.run {} {}).run { fileName := "", fileMap := default, options := opts } { env }).toIO' with
  | .ok ((s, _), _) => pure s
  | .error err => dieCode "process-failed" (← err.toMessageData.toString)

def refsOfMemo (env : Environment) (memo : IO.Ref (Std.HashMap Name (List Name))) (c : Name) (ci : ConstantInfo) : IO (List Name) := do
  if let some rs := (← memo.get)[c]? then return rs
  let addRefs (s : NameSet) (e : Expr) : NameSet :=
    e.getUsedConstantsAsSet.foldl (fun acc n => acc.insert n) s
  let s : NameSet := match ci with
    | .defnInfo di => addRefs (addRefs {} di.type) di.value
    | .inductInfo ii =>
      let s1 := addRefs {} ii.type
      ii.ctors.foldl (fun acc ct =>
        let acc := acc.insert ct
        match env.find? ct with
        | some cti => addRefs acc cti.type
        | none => acc) s1
    | .thmInfo ti => addRefs {} ti.type
    | .opaqueInfo oi => addRefs {} oi.type
    | _ => addRefs {} ci.type
  let rs := s.toList.mergeSort (fun a b => a.toString <= b.toString)
  memo.modify (·.insert c rs)
  return rs

def modOf (env : Environment) (fallback : Name) (c : Name) : String :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]!.toString
  | none => fallback.toString

def toJsonArr (xs : List String) : Json :=
  Json.arr (xs.map Json.str).toArray

structure AxiomMemo where
  done : Std.HashMap Name (Array Name) := {}
  strings : Std.HashMap Name (List String) := {}
  idx : Std.HashMap Name Nat := {}
  low : Std.HashMap Name Nat := {}
  onStack : NameSet := {}
  stack : Array Name := #[]
  partialAx : Array NameSet := #[]
  nextIdx : Nat := 0

def axiomDirectDeps (env : Environment) (c : Name) : NameSet :=
  let add (s : NameSet) (e : Expr) : NameSet :=
    e.getUsedConstantsAsSet.foldl (fun acc n => acc.insert n) s
  match env.find? c with
  | some (.axiomInfo v) => add {} v.type
  | some (.defnInfo v) => add (add {} v.type) v.value
  | some (.thmInfo v) => add (add {} v.type) v.value
  | some (.opaqueInfo v) => add (add {} v.type) v.value
  | some (.quotInfo _) => {}
  | some (.ctorInfo v) => add {} v.type
  | some (.recInfo v) => add {} v.type
  | some (.inductInfo v) =>
    v.ctors.foldl (fun acc ct => acc.insert ct) (add {} v.type)
  | none => {}

partial def tarjanAxioms (env : Environment) (memo : IO.Ref AxiomMemo) (c : Name) : IO (Array Name) := do
  let m0 ← memo.get
  if let some axs := m0.done[c]? then return axs
  if m0.onStack.contains c then return #[]
  let myIdx := m0.nextIdx
  let framePos := m0.stack.size
  let myAx : NameSet := match env.find? c with
    | some (.axiomInfo _) => NameSet.empty.insert c
    | _ => {}
  memo.modify fun st => { st with
    idx := st.idx.insert c myIdx
    low := st.low.insert c myIdx
    onStack := st.onStack.insert c
    stack := st.stack.push c
    partialAx := st.partialAx.push myAx
    nextIdx := myIdx + 1
  }
  let deps := axiomDirectDeps env c
  for dep in deps do
    let dDone? ← do
      let st ← memo.get
      pure st.done[dep]?
    if let some dAxs := dDone? then
      memo.modify fun s => { s with
        partialAx := s.partialAx.modify framePos (fun acc => dAxs.foldl (fun a x => a.insert x) acc)
      }
    else
      let depInfo ← do
        let st ← memo.get
        pure (st.idx[dep]?, st.onStack.contains dep)
      match depInfo with
      | (some depIdx, true) =>
        memo.modify fun s =>
          let curLow := s.low[c]?.getD myIdx
          if depIdx < curLow then { s with low := s.low.insert c depIdx } else s
      | (some _, false) => pure ()
      | (none, _) =>
        let _ ← tarjanAxioms env memo dep
        let dDone2? ← do
          let st ← memo.get
          pure st.done[dep]?
        if let some dAxs := dDone2? then
          memo.modify fun s => { s with
            partialAx := s.partialAx.modify framePos (fun acc => dAxs.foldl (fun a x => a.insert x) acc)
          }
        else
          memo.modify fun s =>
            let depLow := s.low[dep]?.getD myIdx
            let curLow := s.low[c]?.getD myIdx
            if depLow < curLow then { s with low := s.low.insert c depLow } else s
  let stFinal ← memo.get
  let myLow := stFinal.low[c]?.getD myIdx
  if myLow == myIdx then
    let mut sccMembers : List Name := []
    let mut found : NameSet := {}
    let mut stPop := stFinal
    repeat
      let some v := stPop.stack.back? | break
      let va := stPop.partialAx.back?.getD {}
      stPop := { stPop with
        stack := stPop.stack.pop
        partialAx := stPop.partialAx.pop
        onStack := stPop.onStack.erase v
      }
      sccMembers := v :: sccMembers
      found := va.foldl (fun a x => a.insert x) found
      if v == c then break
    let axs := found.toArray.qsort Name.lt
    let done := sccMembers.foldl (fun d n => d.insert n axs) stPop.done
    memo.set { stPop with done }
    return axs
  return #[]

def axiomsOf (env : Environment) (memo : IO.Ref AxiomMemo) (c : Name) : IO (Array Name) :=
  tarjanAxioms env memo c

def collectAxMemo (env : Environment) (memo : IO.Ref AxiomMemo) (c : Name) : IO (List String) := do
  let axs ← axiomsOf env memo c
  for ax in axs do
    if isForbiddenAx ax then
      dieCode "unexpected-axiom" s!"{c} depends on forbidden axiom {ax}"
  if let some cached := (← memo.get).strings[c]? then return cached
  let out := (axs.toList.map toString).eraseDups.mergeSort (· <= ·)
  memo.modify fun m => { m with strings := m.strings.insert c out }
  pure out

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let nonce :: targetStr :: modCountStr :: rest := args
    | dieCode "invalid-input" "bad inspector arguments"
  let some modCount := modCountStr.toNat?
    | dieCode "invalid-input" "bad module count"
  if rest.length < modCount then
    dieCode "invalid-input" "truncated module list"
  let mods := rest.take modCount
  let withImports := rest.drop modCount == ["--imports"]
  let requested := if withImports then [] else rest.drop modCount
  let targetMod := parseName targetStr
  let env := (← importModules (mods.toArray.map fun m => { module := parseName m, importAll := true }) {} (loadExts := false)).setExporting false
  let modSet : NameSet := mods.foldl (fun s m => s.insert (parseName m)) {}
  for m in env.header.moduleNames do
    if !stdOk m && !modSet.contains m then
      dieCode "unaudited-import" s!"unaudited module {m}"
  for ms in mods do
    let mn := parseName ms
    if isMetaModule mn then continue
    let some idx := env.getModuleIdx? mn | dieCode "spoofing" s!"missing module {ms}"
    for c in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? c | dieCode "unresolved-dependency" s!"missing local constant {c}"
      match ci with
      | .opaqueInfo _ => dieCode "opaque-declaration" s!"opaque declaration forbidden: {c}"
      | _ => pure ()
      if isExtern env c then
        dieCode "forbidden-syntax" s!"extern declaration forbidden: {c}"
  let some targetIdx := env.getModuleIdx? targetMod
    | dieCode "spoofing" s!"missing target module {targetStr}"
  let targetConsts := env.header.moduleData[targetIdx.toNat]!.constNames
  let targetConstSet : NameSet := targetConsts.foldl (·.insert ·) {}
  let publicTheorems := fun (cs : Array Name) => cs.toList.filter fun c =>
    match env.find? c with
    | some (.thmInfo _) => !c.isInternal && !isPrivateName c && !isIndAux env c
    | _ => false
  let imported : List Name ←
    if withImports then
      let others ← (mods.filter (· != targetStr)).mapM fun ms => do
        let some idx := env.getModuleIdx? (parseName ms) | dieCode "spoofing" s!"missing module {ms}"
        if isMetaModule (parseName ms) then return []
        pure (publicTheorems env.header.moduleData[idx.toNat]!.constNames)
      pure others.flatten
    else pure []
  let targets : List Name ←
    if requested.isEmpty then
      let auto := publicTheorems targetConsts
      if auto.isEmpty && imported.isEmpty then
        dieCode "missing-theorem" s!"no public theorems found in {targetStr}"
      pure (auto ++ imported)
    else
      requested.mapM fun r => do
        let tn := parseName r
        if !targetConstSet.contains tn then
          dieCode "missing-theorem" s!"theorem {r} not found in {targetStr}"
        match env.find? tn with
        | some (.thmInfo _) => pure tn
        | some _ => dieCode "missing-theorem" s!"declaration {r} in {targetStr} is not a theorem"
        | none => dieCode "missing-theorem" s!"theorem {r} missing from environment"
  let targets := targets.eraseDups.mergeSort fun a b => a.toString <= b.toString
  IO.println s!"{nonce}:START:{Lean.versionString}"
  for m in env.header.moduleNames do
    if !(\`Init).isPrefixOf m then
      IO.println s!"{nonce}:MOD:{m}"
  let axMemo ← IO.mkRef ({} : AxiomMemo)
  let refsMemo ← IO.mkRef ({} : Std.HashMap Name (List Name))
  let normMemo ← IO.mkRef ({} : ExprMap String)
  let mut used : NameSet := {}
  for t in targets do
    for ax in ← collectAxMemo env axMemo t do
      used := used.insert (parseName ax)
  let mut declared : List Name := []
  for ms in mods do
    let some idx := env.getModuleIdx? (parseName ms) | dieCode "spoofing" s!"missing module {ms}"
    for c in env.header.moduleData[idx.toNat]!.constNames do
      if let some (.axiomInfo _) := env.find? c then
        if requested.isEmpty || used.contains c then
          declared := c :: declared
  let axioms := declared.eraseDups.mergeSort fun a b => a.toString <= b.toString
  let mut seen : NameSet := {}
  let mut todo : List Name := []
  for (tag, t) in targets.map (("THM", ·)) ++ axioms.map (("AXM", ·)) do
    let some ti := env.find? t | dieCode "missing-theorem" s!"missing statement {t}"
    let axs ← collectAxMemo env axMemo t
    let directRefs := ti.type.getUsedConstantsAsSet.toList.mergeSort fun a b => a.toString <= b.toString
    let raw ← match ← normExprMemo normMemo ti.type with
      | .ok r => pure r
      | .error e => dieCode "spoofing" e
    let pp ← ppExprFull env ti.type
    let j := Json.mkObj [
      ("name", Json.str t.toString),
      ("module", Json.str (modOf env targetMod t)),
      ("levelParams", toJsonArr (ti.levelParams.map toString)),
      ("elaboratedType", Json.str pp),
      ("rawType", Json.str raw),
      ("axioms", toJsonArr axs),
      ("directReferences", toJsonArr (directRefs.map toString))
    ]
    IO.println s!"{nonce}:{tag}:{j.compress}"
    for r in directRefs do
      todo := r :: todo
  let mut count := 0
  while let c :: rest := todo do
    todo := rest
    if seen.contains c then continue
    count := count + 1
    if count > ${String(MAX_STATEMENT_CLOSURE_CONSTS)} then
      dieCode "budget-exceeded" s!"statement transitive closure exceeds ${String(MAX_STATEMENT_CLOSURE_CONSTS)} constants"
    seen := seen.insert c
    let some ci := env.find? c
      | dieCode "unresolved-dependency" s!"missing constant {c} in transitive closure"
    let refs ← refsOfMemo env refsMemo c ci
    for r in refs do
      if !seen.contains r then
        todo := r :: todo
  let ordered := seen.toList.mergeSort fun a b => a.toString <= b.toString
  for c in ordered do
    let some ci := env.find? c
      | dieCode "unresolved-dependency" s!"missing constant {c}"
    let axs ← collectAxMemo env axMemo c
    let refs ← refsOfMemo env refsMemo c ci
    let rawT ← match ← normExprMemo normMemo ci.type with
      | .ok r => pure r
      | .error e => dieCode "spoofing" e
    let ppT ← ppExprFull env ci.type
    let (ppV, rawV) ← match ci with
      | .defnInfo di => do
        let rv ← match ← normExprMemo normMemo di.value with
          | .ok r => pure r
          | .error e => dieCode "spoofing" e
        let pv ← ppExprFull env di.value
        pure (Json.str pv, Json.str rv)
      | _ => pure (Json.null, Json.null)
    let j := Json.mkObj [
      ("name", Json.str c.toString),
      ("module", Json.str (modOf env targetMod c)),
      ("kind", Json.str (constKind ci)),
      ("levelParams", toJsonArr (ci.levelParams.map toString)),
      ("elaboratedType", Json.str ppT),
      ("rawType", Json.str rawT),
      ("elaboratedValue", ppV),
      ("rawValue", rawV),
      ("axioms", toJsonArr axs),
      ("references", toJsonArr (refs.map toString))
    ]
    IO.println s!"{nonce}:DEF:{j.compress}"
  IO.println s!"{nonce}:END"
`;
};
