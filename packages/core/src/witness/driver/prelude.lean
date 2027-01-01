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
