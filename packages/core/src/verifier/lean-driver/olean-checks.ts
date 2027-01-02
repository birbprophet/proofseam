import * as Arr from "effect/Array";

import { OLEAN_ENTRIES } from "./olean-entries.ts";

export const DERIVED_CLASSES = [
  "DecidableEq",
  "Repr",
  "BEq",
  "Inhabited",
  "Hashable",
  "Ord",
  "Nonempty",
  "LawfulBEq",
  "ReflBEq",
  "ToString",
] as const;

export const OLEAN_EXTENSIONS = [
  "Lean.declRangeExt",
  "Lean.docStringExt",
  "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
  "Lean.deprecatedModuleExt",
  "Lean.noncomputableExt",
  "Lean.protectedExt",
  "Lean.auxRecExt",
  "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
  "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
  "Lean.noConfusionExt",
  "Lean.projectionFnInfoExt",
  "_private.Lean.Structure.0.Lean.structureExt",
  "Lean.classExtension",
  "Lean.defeqAttr",
  "Lean.backwardDefeqAttr",
  "Lean.Meta.Match.Extension.extension",
  "Lean.Meta.completionBlackListExt",
  "Lean.Elab.Structural.eqnInfoExt",
  "recExt",
  "reducibilityCore",
  "Lean.IR.declMapExt",
  "Lean.Compiler.inlineAttrs",
  "Lean.Compiler.LCNF.baseExt",
  "Lean.Compiler.LCNF.monoExt",
  "Lean.Compiler.LCNF.monoTypeExt",
  "Lean.Compiler.LCNF.impureSigExt",
  "Lean.Compiler.LCNF.specExtension",
  "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
  "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
  "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
  "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt",
  "_private.Lean.Namespace.0.Lean.namespacesExt",
  "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
  "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
  "_private.Lean.ExtraModUses.0.Lean.extraModUses",
] as const;

const DECIDABLE_CLASSES = [
  "Decidable",
  "DecidableEq",
  "DecidablePred",
  "DecidableRel",
] as const;

export const OLEAN_IMPORTS = `import Lean.ScopedEnvExtension
import Lean.Meta.Instances
import Lean.Meta.Constructions.CasesOn
import Lean.Meta.Constructions.CasesOnSameCtor
import Lean.Meta.Constructions.CtorElim
import Lean.Meta.Constructions.CtorIdx
import Lean.Meta.Tactic.Simp.SimpTheorems
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InlineAttrs
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.NoncomputableAttr
import Lean.Meta.Tactic.Grind.Extension
import Lean.Meta.MethodSpecs
import Lean.Meta.CongrTheorems
import Lean.Meta.Tactic.Ext
import Lean.Elab.PreDefinition.WF.Eqns`;

export const OLEAN_CHECKS = `open Lean
def allowedEntries : NameSet := NameSet.ofList
  (("${Arr.join(OLEAN_EXTENSIONS, " ")}".splitOn " ").map String.toName)

def derivedClasses : List String :=
  "${Arr.join(DERIVED_CLASSES, " ")}".splitOn " "

def unwrapScoped {α : Type} (e : ScopedEnvExtension.Entry α) : α :=
  match e with
  | .global a | .scoped _ a => a

partial def targetType : Expr → Expr
  | .forallE _ _ b _ | .mdata _ b => targetType b
  | e => e

def matchesClassOn (ci : ConstantInfo) (cls indName : Name) (first := false) : Bool :=
  let t := targetType ci.type
  let args := t.getAppArgs
  let arg := if first then args[0]? else args.back?
  t.getAppFn.constName? == some cls && arg.any (·.getAppFn.constName? == some indName)

partial def isInjEqRhs (e : Expr) : Bool :=
  if e.isAppOfArity \`And 2 then
    isInjEqRhs (e.getArg! 0) && isInjEqRhs (e.getArg! 1)
  else if e.isAppOfArity \`Eq 3 then
    (e.getArg! 1).isBVar && (e.getArg! 2).isBVar
  else if e.isAppOfArity \`HEq 4 then
    (e.getArg! 1).isBVar && (e.getArg! 3).isBVar
  else
    false

def isInjEqType (ci : ConstantInfo) (indName : Name) (ctor : Name) : Bool :=
  match ci with
  | .thmInfo _ =>
    let t := targetType ci.type
    t.isAppOfArity \`Eq 3 &&
      t.getArg! 0 == .sort .zero &&
      let lhs := t.getArg! 1
      lhs.isAppOfArity \`Eq 3 &&
        (lhs.getArg! 0).getAppFn.constName? == some indName &&
        (lhs.getArg! 1).getAppFn.constName? == some ctor &&
        (lhs.getArg! 2).getAppFn.constName? == some ctor &&
        isInjEqRhs (t.getArg! 2)
  | _ => false

def isSizeOfSpecType (ci : ConstantInfo) (indName : Name) (ctor : Name) : Bool :=
  match ci with
  | .thmInfo _ =>
    let t := targetType ci.type
    t.isAppOfArity \`Eq 3 &&
      t.getArg! 0 == .const \`Nat [] &&
      let lhs := t.getArg! 1
      lhs.isAppOfArity \`SizeOf.sizeOf 3 &&
        (lhs.getArg! 0).getAppFn.constName? == some indName &&
        (lhs.getArg! 1).getAppFn.constName? == some (indName.str "_sizeOf_inst") &&
        (lhs.getArg! 2).getAppFn.constName? == some ctor
  | _ => false

def isLocalThm (locals : NameMap ConstantInfo) (n : Name) : Bool :=
  match locals.find? n with
  | some (.thmInfo _) => true
  | _ => false

def matchesLocalSimp (locals : NameMap ConstantInfo) (t : Meta.SimpTheorem) (d : Name) : Bool :=
  isLocalThm locals d && !t.keys.isEmpty &&
    match t.proof.constName? with
    | some p => p == d || match p, locals.find? p with
      | .str parent s, some (.thmInfo th) =>
        parent == d && s.startsWith "_simp_" && th.value.getUsedConstants.contains d
      | _, _ => false
    | none => false

def isKeyConst (k : Option Meta.DiscrTree.Key) (nm : Name) : Bool :=
  match k with
  | some (.const c _) => c == nm
  | _ => false

def matchesInstKeys (keys : Array Meta.DiscrTree.Key) (cls : Name) (indName : Name) : Bool :=
  if cls == \`DecidableEq then
    isKeyConst keys[0]? \`Decidable &&
      isKeyConst keys[1]? \`Eq &&
      isKeyConst keys[2]? indName
  else
    isKeyConst keys[0]? cls &&
      isKeyConst keys[1]? indName

def matchesSimpKeys (keys : Array Meta.DiscrTree.Key) (indName : Name) (ctor : Name) (isInjEq : Bool) : Bool :=
  let head := if isInjEq then \`Eq else \`SizeOf.sizeOf
  let need := if isInjEq then 2 else 1
  let ctorCount := keys.foldl (init := 0) fun acc k =>
    match k with
    | .const c _ => if c == ctor then acc + 1 else acc
    | _ => acc
  isKeyConst keys[0]? head &&
    isKeyConst keys[1]? indName &&
    ctorCount >= need

def matchesGrindEntry (t : Meta.Grind.EMatchTheorem) (d : Name) (indName : Name) (ctor : Name) (isInjEq : Bool) : Bool :=
  let head := if isInjEq then \`Eq else \`SizeOf.sizeOf
  let symbolsOk := t.symbols.all fun
    | .const s => s == head || s == indName || s == ctor
    | _ => false
  let patsOk := !t.patterns.isEmpty && t.patterns.all fun pat =>
    if isInjEq then
      pat.isAppOfArity \`Eq 3 &&
        (pat.getArg! 0).consumeMData.getAppFn.constName? == some indName &&
        (pat.getArg! 1).consumeMData.getAppFn.constName? == some ctor &&
        (pat.getArg! 2).consumeMData.getAppFn.constName? == some ctor
    else
      pat.isAppOfArity \`SizeOf.sizeOf 3 &&
        (pat.getArg! 0).consumeMData.getAppFn.constName? == some indName &&
        (pat.getArg! 2).consumeMData.getAppFn.constName? == some ctor
  t.proof.constName? == some d && symbolsOk && patsOk

def matchesWfEqn (locals : NameMap ConstantInfo) (key : Name) (info : Elab.WF.EqnInfo) : Bool :=
  let isLocalDef := fun n => match locals.find? n with
    | some (.defnInfo _) => true
    | _ => false
  match locals.find? key with
  | some (.defnInfo d) =>
    info.declName == key && info.declNames.contains key && info.declNames.all isLocalDef &&
      isLocalDef info.declNameNonRec && info.levelParams == d.levelParams && info.type == d.type
  | _ => false

inductive CongrTransport where
  | eq (lhs rhs hyp : Expr)
  | inst (lhs rhs : Expr)

inductive CongrRhs where
  | exact (e : Expr)
  | cast (target : Expr) (transports : Array CongrTransport)

def findTransport (transports : Array CongrTransport) (start : Nat) (lhs rhs major : Expr) : Option Nat :=
  let matchesStep : CongrTransport → Bool
    | .eq x y eq => lhs == x && rhs == y && major == eq
    | .inst x y =>
      lhs == x && rhs == y &&
        major.isAppOfArity \`Subsingleton.elim 4 &&
        major.getArg! 2 == x && major.getArg! 3 == y
  (transports.extract start transports.size).findIdx? matchesStep |>.map (start + ·)

def isLaterInstRhs (transports : Array CongrTransport) (after : Nat) (e : Expr) : Bool :=
  (transports.extract (after + 1) transports.size).any fun
    | .inst _ y => e == y
    | .eq _ _ _ => false

def peelLams (extra : Array Expr) (minor : Expr) : Option Expr :=
  extra.foldlM (init := minor) fun cur ex =>
    match cur with
    | .lam _ _ b _ => some (b.instantiate1 ex)
    | _ => none

mutual
  partial def matchesCastRhs (transports : Array CongrTransport) (start : Nat) (target : Expr) (e : Expr) : Bool :=
    let fn := e.getAppFn
    let args := e.getAppArgs
    if (fn.constName? == some \`Eq.ndrec || fn.constName? == some \`Eq.rec) && args.size >= 6 then
      match findTransport transports start args[1]! args[4]! args[5]! with
      | none => false
      | some idx =>
        let extra := args.extract 6 args.size
        if extra.all (isLaterInstRhs transports idx) then
          match peelLams extra args[3]! with
          | some inner => matchesCastInner transports (idx + 1) target inner
          | none => false
        else
          false
    else
      false

  partial def matchesCastInner (transports : Array CongrTransport) (start : Nat) (target : Expr) (e : Expr) : Bool :=
    if e == target then
      true
    else
      matchesCastRhs transports start target e
end

partial def matchesCongrShape (parent : Name) (kinds : List Meta.CongrArgKind) (type : Expr) (hetero : Bool)
    (used : Nat := 0) (lhs : Array Expr := #[]) (rhs : Array CongrRhs := #[])
    (transports : Array CongrTransport := #[]) : Bool :=
  let var := fun i => Expr.fvar ⟨.num \`_congr i⟩
  let next := fun (t : Expr) (i : Nat) => match t with
    | .forallE _ d b _ => some (d, b.instantiate1 (var i))
    | _ => none
  let a := var used
  let b := var (used + 1)
  let c := var (used + 2)
  match kinds with
  | [] =>
    let sides := if hetero && type.isAppOfArity \`HEq 4 then some (type.getArg! 1, type.getArg! 3)
      else if !hetero && type.isAppOfArity \`Eq 3 then some (type.getArg! 1, type.getArg! 2)
      else none
    match sides with
    | some (l, r) =>
      l.getAppFn.constName? == some parent && l.getAppFn == r.getAppFn && l.getAppArgs == lhs &&
        r.getAppArgs.size == rhs.size &&
        (r.getAppArgs.zip rhs).all fun (got, want) =>
          match want with
          | .exact e => got == e
          | .cast target ts => matchesCastRhs ts 0 target got
    | none => false
  | kind :: rest =>
    match next type used with
    | none => false
    | some (_, t1) =>
      match kind with
      | .fixed => !hetero && matchesCongrShape parent rest t1 hetero (used + 1) (lhs.push a) (rhs.push (.exact a)) transports
      | .cast => !hetero && matchesCongrShape parent rest t1 hetero (used + 1) (lhs.push a) (rhs.push (.cast a transports)) transports
      | .fixedNoParam => false
      | _ =>
        match next t1 (used + 1) with
        | none => false
        | some (_, t2) =>
          if kind == .subsingletonInst then
            !hetero && matchesCongrShape parent rest t2 hetero (used + 2) (lhs.push a) (rhs.push (.exact b))
              (transports.push (.inst a b))
          else match next t2 (used + 2) with
            | none => false
            | some (h, t3) =>
              let linked := if kind == .eq then
                  h.isAppOfArity \`Eq 3 && h.getArg! 1 == a && h.getArg! 2 == b
                else
                  hetero && h.isAppOfArity \`HEq 4 && h.getArg! 1 == a && h.getArg! 3 == b
              let nextTransports := if kind == .eq then transports.push (.eq a b c) else transports
              linked && matchesCongrShape parent rest t3 hetero (used + 3) (lhs.push a) (rhs.push (.exact b)) nextTransports

def matchesCongrKinds (locals : NameMap ConstantInfo) (key : Name) (kinds : Array Meta.CongrArgKind) : Bool :=
  match key, locals.find? key with
  | .str parent s, some (.thmInfo th) =>
    if s == Meta.congrSimpSuffix then matchesCongrShape parent kinds.toList th.type false
    else s == s!"{Meta.hcongrThmSuffixBasePrefix}{kinds.size}" && matchesCongrShape parent kinds.toList th.type true
  | _, _ => false

def matchesExtEntry (locals : NameMap ConstantInfo) (indNames : NameSet) (e : Meta.Ext.ExtTheorem) : Bool :=
  match locals.find? e.declName with
  | some (.thmInfo th) =>
    let t := targetType th.type
    e.priority == 1000 && t.isAppOfArity \`Eq 3 &&
      match (t.getArg! 0).getAppFn.constName? with
      | some indName => indNames.contains indName && isKeyConst e.keys[0]? indName
      | none => false
  | _ => false

def decidableClasses : List Name :=
  ("${Arr.join(DECIDABLE_CLASSES, " ")}".splitOn " ").map String.toName

def isSafeLocalDef (locals : NameMap ConstantInfo) (n : Name) : Bool :=
  match locals.find? n with
  | some (.defnInfo d) => d.safety == .safe
  | _ => false

def sameCtorParts (n : Name) : Option (Name × Name) :=
  if !n.hasMacroScopes then none
  else match n.eraseMacroScopes with
    | .str (.str ind "match_on_same_ctor") "het" => some (ind, n)
    | .str ind "match_on_same_ctor" => some (ind, n.modifyBase (.str · "het"))
    | _ => none

def matchesSameCtor (locals : NameMap ConstantInfo) (indNames : NameSet) (n : Name) : Bool :=
  match sameCtorParts n with
  | some (ind, _) => indNames.contains ind && isSafeLocalDef locals n
  | none => false

def isSameCtorHet (n : Name) : Bool :=
  (sameCtorParts n).any fun (_, het) => het == n

def matchesDecidableInst (locals : NameMap ConstantInfo) (e : Meta.InstanceEntry) (g : Name) : Bool :=
  match locals.find? g with
  | some ci =>
    isSafeLocalDef locals g && e.attrKind == .global &&
      (targetType ci.type).getAppFn.constName?.any decidableClasses.contains &&
      isKeyConst e.keys[0]? \`Decidable
  | none => false

${OLEAN_ENTRIES}`;
