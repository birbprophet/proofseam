import * as Arr from "effect/Array";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { DRV_STD } from "./types.ts";

const DERIVED_CLASSES = [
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

const SAFE_OPTIONS_OFF = ["autoImplicit", "relaxedAutoImplicit"] as const;
const SAFE_OPTION_FAMILIES = ["linter.", "pp.", "format."] as const;
export const isSafeLeanOption = ({
  name,
  value,
}: {
  readonly name: string;
  readonly value: boolean;
}) =>
  (!value && Arr.some(SAFE_OPTIONS_OFF, (o) => o === name)) ||
  Arr.some(
    SAFE_OPTION_FAMILIES,
    (p) => Str.startsWith(p)(name) && name.length > p.length
  );

const BOUNDED_OPTIONS = [
  { name: "maxHeartbeats", max: 1_000_000 },
  { name: "maxRecDepth", max: 10_000 },
] as const;
export const isBoundedLeanOption = ({
  name,
  digits,
}: {
  readonly name: string;
  readonly digits: string;
}) =>
  /^[1-9][0-9]*$/u.test(digits) &&
  Arr.some(BOUNDED_OPTIONS, (o) => o.name === name && Number(digits) <= o.max);

const DECIDABLE_CLASSES = [
  "Decidable",
  "DecidableEq",
  "DecidablePred",
  "DecidableRel",
] as const;

const OLEAN_IMPORTS = `import Lean.ScopedEnvExtension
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

const OLEAN_CHECKS = `open Lean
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

def refusal (ext : Name) (names : Array Name) (cause : String) : String :=
  s!"{ext} ({cause}: {String.intercalate ", " ((names.toList.take 3).map (·.toString.quote))})"

unsafe def checkEntriesUnsafe (ms : String) (data : ModuleData) (indData : ModuleData) : IO Unit := do
  let locals := indData.constants.foldl (init := ({} : NameMap ConstantInfo)) fun m c =>
    m.insert c.name c
  let mut indNames : NameSet := {}
  let mut simpThms : NameMap (Name × Name × Bool) := {}
  let mut allowedElims : NameSet := {}
  let mut allowedInsts : NameMap (Name × Name) := {}
  for ci in indData.constants do
    let .inductInfo ind := ci | continue
    indNames := indNames.insert ind.name
    for ctor in ind.ctors do
      let sizeOfName := ctor.str "sizeOf_spec"
      if let some ts := locals.find? sizeOfName then
        if isSizeOfSpecType ts ind.name ctor then
          simpThms := simpThms.insert sizeOfName (ind.name, ctor, false)
      if let some (.ctorInfo cinfo) := locals.find? ctor then
        if cinfo.numFields > 0 then
          let injName := ctor.str "injEq"
          if let some ti := locals.find? injName then
            if isInjEqType ti ind.name ctor then
              simpThms := simpThms.insert injName (ind.name, ctor, true)
      if ind.ctors.length >= 2 then
        let elimName := ctor.str "elim"
        if let some (.defnInfo _) := locals.find? elimName then
          allowedElims := allowedElims.insert elimName
    if isPrivateName ind.name then continue
    let sizeOfInst := ind.name.str "_sizeOf_inst"
    if let some instCi := locals.find? sizeOfInst then
      if matchesClassOn instCi \`SizeOf ind.name then
        allowedInsts := allowedInsts.insert sizeOfInst (\`SizeOf, ind.name)
    let .str parent short := ind.name | continue
    for clsStr in derivedClasses do
      let instName := Name.mkStr parent s!"inst{clsStr}{short}"
      let cls := clsStr.toName
      if let some instCi := locals.find? instName then
        if !isPrivateName instName &&
            (matchesClassOn instCi cls ind.name ||
              ((cls == \`LawfulBEq || cls == \`ReflBEq) && matchesClassOn instCi cls ind.name true)) then
          allowedInsts := allowedInsts.insert instName (cls, ind.name)
  let mut denied : List String := []
  for (ext, vals) in data.entries do
    if allowedEntries.contains ext then continue
    match ext.toString with
    | "Lean.Meta.instanceExtension" =>
      let bad := vals.filterMap fun v =>
        let entry : ScopedEnvExtension.Entry Meta.InstanceEntry := unsafeCast v
        let e := unwrapScoped entry
        let ok := entry matches .global _ && e.priority == 1000 &&
          match e.globalName? with
          | some g =>
            !isPrivateName g &&
              e.val.constName? == some g &&
              match allowedInsts.find? g with
              | some (cls, indName) => matchesInstKeys e.keys cls indName
              | none => matchesDecidableInst locals e g
          | none => false
        if ok then none else some (e.globalName?.getD .anonymous)
      unless bad.isEmpty do
        denied := refusal ext bad "not a public derived or Decidable instance of this module" :: denied
    | "Lean.Elab.Term.elabAsElim" =>
      let bad := vals.filterMap fun v =>
        let nm : Name := unsafeCast v
        if allowedElims.contains nm || matchesSameCtor locals indNames nm then none else some nm
      unless bad.isEmpty do
        denied := refusal ext bad "not an eliminator Lean generates for this module" :: denied
    | "Lean.Meta.matcherLikeExt" =>
      let bad := vals.filterMap fun v =>
        let nm : Name := unsafeCast v
        if isSameCtorHet nm && matchesSameCtor locals indNames nm then none else some nm
      unless bad.isEmpty do
        denied := refusal ext bad "not a same-constructor matcher Lean generates for this module" :: denied
    | "Lean.Meta.simpExtension" =>
      let ok := vals.all fun v =>
        let e : Meta.SimpEntry := unwrapScoped (unsafeCast v)
        match e with
        | .thm t =>
          match t.origin with
          | .decl d _ _ =>
            match simpThms.find? d with
            | some (indName, ctor, isInjEq) =>
              t.proof.constName? == some d && matchesSimpKeys t.keys indName ctor isInjEq
            | none => matchesLocalSimp locals t d
          | _ => false
        | _ => false
      unless ok do denied := ext.toString :: denied
    | "Lean.Compiler.implementedByAttr" =>
      let ok := vals.all fun v =>
        let (decl, impl) : Name × Name := unsafeCast v
        match decl with
        | .str indName "ctorIdx" =>
          indNames.contains indName && impl == decl.str "_impl"
        | _ => false
      unless ok do denied := ext.toString :: denied
    | "Lean.Meta.Grind.grindExt" =>
      let ok := vals.all fun v =>
        let e : Meta.Grind.Entry := unwrapScoped (unsafeCast v)
        match e with
        | .ematch t =>
          match t.origin with
          | .decl d =>
            match simpThms.find? d with
            | some (indName, ctor, isInjEq) => matchesGrindEntry t d indName ctor isInjEq
            | none => false
          | _ => false
        | _ => false
      unless ok do denied := ext.toString :: denied
    | "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr" =>
      let ok := vals.all fun v =>
        let (instName, info) : Name × MethodSpecsAttrData := unsafeCast v
        allowedInsts.contains instName && !info.privateSpecs &&
          (info.clsName == \`BEq || info.clsName == \`Ord ||
            info.clsName == \`LawfulBEq || info.clsName == \`ReflBEq)
      unless ok do denied := ext.toString :: denied
    | "Lean.Elab.WF.eqnInfoExt" =>
      let ok := vals.all fun v =>
        let (key, info) : Name × Elab.WF.EqnInfo := unsafeCast v
        matchesWfEqn locals key info
      unless ok do denied := ext.toString :: denied
    | "Lean.Meta.congrKindsExt" =>
      let ok := vals.all fun v =>
        let (key, kinds) : Name × Array Meta.CongrArgKind := unsafeCast v
        matchesCongrKinds locals key kinds
      unless ok do denied := ext.toString :: denied
    | "Lean.Meta.Ext.extExtension" =>
      let ok := vals.all fun v =>
        let e : Meta.Ext.ExtTheorem := unwrapScoped (unsafeCast v)
        matchesExtEntry locals indNames e
      unless ok do denied := ext.toString :: denied
    | _ =>
      denied := ext.toString :: denied
  unless denied.isEmpty do
    throw <| IO.userError s!"olean-extension {ms}: {String.intercalate ", " denied.reverse}"

def checkEntries (ms : String) (_data : ModuleData) (_indData : ModuleData) : IO Unit :=
  throw <| IO.userError s!"olean-extension {ms}: entry inspector unavailable"

attribute [implemented_by checkEntriesUnsafe] checkEntries

def checkOleanParts (ms : String) (file : System.FilePath) : IO (Array ModuleData) := do
  let (base, _) ← readModuleData file
  if base.isModule then
    let parts ← readModuleDataParts #[file, ⟨file.toString ++ ".server"⟩, ⟨file.toString ++ ".private"⟩]
    let some (priv, _) := parts.back? | throw <| IO.userError s!"olean-extension {ms}: missing private data"
    for (part, _) in parts do checkEntries ms part priv
    return parts.map (·.1)
  else
    checkEntries ms base base
    return #[base]

def privatePart (ms : String) (parts : Array ModuleData) : IO ModuleData :=
  match parts.back? with
  | some data => pure data
  | none => throw <| IO.userError s!"olean-extension {ms}: missing private data"

def checkOleanFile (ms : String) (file : System.FilePath) : IO ModuleData := do
  privatePart ms (← checkOleanParts ms file)

def sameSimpTheorem (env : Environment) (stored built : Meta.SimpTheorem) : Bool :=
  let statement (e : Environment) (p : Expr) : Option (List Name × Expr) := match p with
    | .const n [] => (e.find? n).map fun ci => (ci.levelParams, ci.type)
    | _ => none
  let name := stored.proof.constName?
  stored.keys == built.keys && stored.perm == built.perm && stored.post == built.post &&
    stored.rfl == built.rfl && stored.backwardRfl == built.backwardRfl &&
    stored.levelParams == built.levelParams &&
    (name == some stored.origin.key) == (built.proof.constName? == some stored.origin.key) &&
    match statement env stored.proof, statement env built.proof with
    | some a, some b => a == b
    | _, _ => false

def rebuildsSimpTheorem (stored : Meta.SimpTheorem) : Meta.MetaM Bool := do
  let .decl d post inv := stored.origin | return false
  let built ← Meta.mkSimpTheoremFromConst d post inv stored.priority
  return built.any (sameSimpTheorem (← getEnv) stored)

unsafe def checkSimpEntriesUnsafe (ms : String) (data : ModuleData) (env : Environment) : IO Unit := do
  for (ext, vals) in data.entries do
    unless ext == \`Lean.Meta.simpExtension do continue
    for v in vals do
      let e : Meta.SimpEntry := unwrapScoped (unsafeCast v)
      let .thm t := e | throw <| IO.userError s!"olean-extension {ms}: Lean.Meta.simpExtension"
      let same ← (((withCurrHeartbeats (rebuildsSimpTheorem t)).run' {} {}).run'
        { fileName := "", fileMap := default } { env }).toIO'
      unless same matches .ok true do
        throw <| IO.userError s!"olean-extension {ms}: Lean.Meta.simpExtension entry for {t.origin.key} differs from the entry Lean builds"

def checkSimpEntries (ms : String) (_data : ModuleData) (_env : Environment) : IO Unit :=
  throw <| IO.userError s!"olean-extension {ms}: entry inspector unavailable"

attribute [implemented_by checkSimpEntriesUnsafe] checkSimpEntries

def rebuildsSameCtor (ind het : Name) : Meta.MetaM Bool := do
  let env ← getEnv
  let base := het.modifyBase Name.getPrefix
  let probe := \`_proofseam.same_ctor
  let probeHet := probe.str "het"
  mkCasesOnSameCtor probe ind
  let built ← getEnv
  let same (stored rebuilt : Name) := match env.find? stored, built.find? rebuilt with
    | some (.defnInfo a), some (.defnInfo b) =>
      a.levelParams == b.levelParams && a.type == b.type &&
        a.value == b.value.replace fun
          | .const n us => if n == probeHet then some (.const het us) else none
          | _ => none
    | _, _ => false
  return same het probeHet && same base probe

def cloneInductive (ind : InductiveVal) : Meta.MetaM ((Name → Name) × (Expr → Expr)) := do
  let cloned := fun (n : Name) => \`_proofseam ++ privateToUserName n
  let members ← ind.all.flatMapM fun n => do
    let ctors := (← getConstInfoInduct n).ctors
    let helpers := ["rec", "casesOn", "ctorIdx", "ctorElimType", "ctorElim"].map n.str
    return n :: (mkCtorIdxName n).str "_impl" :: helpers ++ ctors ++ ctors.map (·.str "elim")
  let names := NameSet.ofList members
  let clone := fun (e : Expr) => e.replace fun
    | .const n us => if names.contains n then some (.const (cloned n) us) else none
    | _ => none
  let types ← ind.all.mapM fun member => do
    let info ← getConstInfoInduct member
    let ctors ← info.ctors.mapM fun ctor =>
      return { name := cloned ctor, type := clone (← getConstInfo ctor).type }
    return { name := cloned member, type := clone info.type, ctors }
  addDecl (.inductDecl ind.levelParams ind.numParams types ind.isUnsafe)
  for i in [:ind.numNested] do
    let n := (mkRecName (cloned ind.all.head!)).appendIndexAfter (i + 1)
    let some info := (← getEnv).toKernelEnv.find? n | throwError "missing nested recursor {n}"
    let recursor ← (← getEnv).addConstAsync n .recursor
    recursor.commitConst recursor.asyncEnv (info? := info)
    recursor.commitCheckEnv recursor.asyncEnv
    setEnv recursor.mainEnv
  compileDecls (ind.all.toArray.map cloned)
  return (cloned, clone)

def rebuildsCtorElims (indName : Name) : Meta.MetaM Bool := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? indName | return false
  let (cloned, clone) ← cloneInductive ind
  let probe := cloned indName
  for build in [mkCasesOn, mkCtorIdx, mkCtorElim] do build probe
  let built ← getEnv
  let helpers := ["casesOn", "ctorIdx", "ctorElimType", "ctorElim"].map indName.str
  let helpers := if ind.ctors.isEmpty then helpers.take 2 else helpers
  let impl := (mkCtorIdxName indName).str "_impl"
  let helpers := if env.contains impl || (Compiler.getImplementedBy? env (mkCtorIdxName indName)).isSome then impl :: helpers else helpers
  return (helpers ++ ind.ctors.map (·.str "elim")).all fun n =>
    match env.find? n, built.find? (cloned n) with
    | some (.defnInfo a), some (.defnInfo b) =>
      a.levelParams == b.levelParams && clone a.type == b.type && clone a.value == b.value &&
        a.safety == b.safety
    | _, _ => false

def rebuildsInstance (stored : ScopedEnvExtension.Entry Meta.InstanceEntry) : Meta.MetaM Bool := do
  let .global entry := stored | return false
  let some g := entry.globalName? | return false
  modifyEnv fun env => Meta.instanceExtension.modifyState env (·.eraseCore g)
  Meta.addInstance g .global 1000
  let some built := (Meta.instanceExtension.getState (← getEnv)).instanceNames.find? g | return false
  return entry.keys == built.keys && entry.val == built.val &&
    entry.synthOrder == built.synthOrder && entry.attrKind == built.attrKind

unsafe def checkGeneratedEntriesUnsafe (ms : String) (data : ModuleData) (env : Environment) : IO Unit := do
  let requireSame (ext n : Name) (rebuilds : Meta.MetaM Bool) : IO Unit := do
    let same ← (((withCurrHeartbeats rebuilds).run' {} {}).run'
      { fileName := "", fileMap := default } { env }).toIO'
    unless same matches .ok true do
      throw <| IO.userError s!"olean-extension {ms}: {ext} entry for {n.toString.quote} differs from the entry Lean builds"
  let mut rebuilt : NameSet := {}
  for (ext, vals) in data.entries do
    if ext == \`Lean.Meta.instanceExtension then
      for v in vals do
        let entry : ScopedEnvExtension.Entry Meta.InstanceEntry := unsafeCast v
        requireSame ext ((unwrapScoped entry).globalName?.getD .anonymous) (rebuildsInstance entry)
    else if ext == \`Lean.Compiler.implementedByAttr then
      for v in vals do
        let (decl, _) : Name × Name := unsafeCast v
        let ind := decl.getPrefix
        unless rebuilt.contains ind do
          requireSame ext decl (rebuildsCtorElims ind)
          rebuilt := rebuilt.insert ind
    else if ext == \`Lean.Meta.matcherLikeExt || ext == \`Lean.Elab.Term.elabAsElim then
      for v in vals do
        let nm : Name := unsafeCast v
        let required := match sameCtorParts nm, nm, env.find? nm.getPrefix with
          | some (ind, het), _, _ => [(het, rebuildsSameCtor ind het), (ind, rebuildsCtorElims ind)]
          | none, .str _ "elim", some (.ctorInfo ctor) => [(ctor.induct, rebuildsCtorElims ctor.induct)]
          | _, _, _ => [(nm, pure false)]
        for (subject, rebuilds) in required do
          if rebuilt.contains subject then continue
          rebuilt := rebuilt.insert subject
          requireSame ext nm rebuilds

def checkGeneratedEntries (ms : String) (_data : ModuleData) (_env : Environment) : IO Unit :=
  throw <| IO.userError s!"olean-extension {ms}: generated entry inspector unavailable"

attribute [implemented_by checkGeneratedEntriesUnsafe] checkGeneratedEntries

def standardAxioms : List Name := [${Arr.join(
  Arr.map(C.STANDARD_KERNEL_AXIOMS, (a) => `\`${a}`),
  ", "
)}]

structure CodeRecord where
  known : Bool := false
  compiled : NameSet := {}
  tagged : NameSet := {}

unsafe def codeRecordUnsafe (data : ModuleData) : CodeRecord := Id.run do
  let mut compiled : NameSet := {}
  let mut tagged : NameSet := {}
  for (ext, vals) in data.entries do
    for v in vals do
      if ext == \`Lean.noncomputableExt then
        tagged := tagged.insert (unsafeCast v : Name)
      else if ext == \`Lean.IR.declMapExt then
        compiled := compiled.insert (unsafeCast v : IR.Decl).name
      else if ext == \`Lean.Compiler.LCNF.baseExt then
        compiled := compiled.insert (unsafeCast v : Compiler.LCNF.Decl .pure).name
      else if ext == \`Lean.Compiler.inlineAttrs then
        let (name, kind) : Name × Compiler.InlineAttributeKind := unsafeCast v
        if kind matches .macroInline then compiled := compiled.insert name
  return { known := true, compiled, tagged }

def codeRecord (_data : ModuleData) : CodeRecord := {}

attribute [implemented_by codeRecordUnsafe] codeRecord

def isTaggedSpec (code : CodeRecord) : Name → Bool
  | .str p s =>
    code.tagged.contains (.str p s) || code.tagged.contains ((Name.str p s).str "_unsafe_rec") ||
      (["_f", "_sunfold"].contains s && isTaggedSpec code p)
  | n => code.tagged.contains n

def isSpecOnly (code : CodeRecord) (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo d =>
    code.known && !code.compiled.contains d.name &&
      ((targetType d.type).isSort || isTaggedSpec code d.name)
  | _ => false

def checkDefinitions (ms : String) (data : ModuleData)
    (lookup : Name → Option ConstantInfo) : IO NameSet := do
  let roots := data.constants.filter fun
    | .defnInfo _ | .opaqueInfo _ => true
    | _ => false
  let mut seen : NameSet := {}
  let mut users : NameMap (List Name) := {}
  let mut todo := roots.toList.map (·.name)
  while let name :: rest := todo do
    todo := rest
    if seen.contains name || name == \`Classical.choice then continue
    seen := seen.insert name
    let some dep := lookup name | throw <| IO.userError s!"unresolved-dependency {ms}: {name}"
    let refs := match dep with
      | .thmInfo th => th.type.getUsedConstantsAsSet
      | _ => dep.getUsedConstantsAsSet
    for ref in refs do
      users := users.insert ref (name :: (users.find? ref).getD [])
      todo := ref :: todo
  let mut choosing : NameSet := {}
  todo := [\`Classical.choice]
  while let name :: rest := todo do
    todo := rest
    for user in (users.find? name).getD [] do
      unless choosing.contains user do
        choosing := choosing.insert user
        todo := user :: todo
  let code := codeRecord data
  for ci in roots do
    if choosing.contains ci.name && !(standardAxioms.contains \`Classical.choice && isSpecOnly code ci) then
      throw <| IO.userError s!"definition-choice {ms}: {ci.name} depends on Classical.choice"
  return choosing
`;

export const OLEAN_INSPECTOR = `import Lean.Environment
import Lean.Util.FoldConsts
${OLEAN_IMPORTS}
${OLEAN_CHECKS}
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let parts ← checkOleanParts "input" "input.olean"
  let data ← privatePart "input" parts
  let env ← importModules (data.imports.map fun i => { i with importAll := true }) {} (loadExts := false)
  let locals := data.constants.foldl (init := ({} : NameMap ConstantInfo)) fun m c => m.insert c.name c
  discard <| checkDefinitions "input" data fun name => locals.find? name <|> env.find? name
  initSearchPath (← findSysroot) ["."]
  unsafe enableInitializersExecution
  let full ← importModules #[{ module := \`input, importAll := true }] {} (loadExts := true)
  for part in parts do
    checkSimpEntries "input" part (full.setExporting false)
    checkGeneratedEntries "input" part (full.setExporting false)
  IO.println s!"OK:{Lean.versionString}"
`;

const LEAN_BAD_TOKENS =
  "sorry admit unsafe partial opaque meta native_decide native bv_decide bv_decide? bv_decide_push bv_check include_str dbg_trace run_tac run_meta run_elab run_cmd println! panic! assert! debug_assert! unreachable! by_elab scoped set_option Macro.trace[";
const LEAN_BAD_IDENTS =
  "sorry sorryAx IO BaseIO EIO EST System Lean Lake Macro dbgTrace dbgTraceVal dbgTraceIfShared dbgStackTrace dbgStackTraceIf dbgSleep unsafeIO unsafeBaseIO unsafeEIO unsafeCast println panic ofReduceBool ofReduceNat trustCompiler native";
export const LEAN_FORBIDDEN_WORDS = Str.split(
  `${LEAN_BAD_TOKENS} ${LEAN_BAD_IDENTS}`,
  " "
);
export const LEAN_INPUT_POLICY = `def K := ("declaration namespace section end open variable universe attribute moduleDoc eoi set_option".splitOn " ", "inline reducible irreducible semireducible match_pattern".splitOn " ", "${Arr.join(DERIVED_CLASSES, " ")}".splitOn " ", "${LEAN_BAD_TOKENS}".splitOn " ", "${LEAN_BAD_IDENTS}".splitOn " ", "Lean.Parser.Term.quot Lean.Parser.Term.precheckedQuot Lean.Parser.Term.dynamicQuot Lean.Parser.Command.quot Lean.Parser.Tactic.quot Lean.Parser.Tactic.quotSeq Lean.Parser.Command.openScoped Lean.Parser.Term.openScoped Lean.Parser.Command.eraseAttr Lean.Parser.Tactic.config Lean.Parser.Tactic.valConfigItem".splitOn " ")
def die (s : String) : IO α := throw <| IO.userError s
def stdOk (m : Name) : Bool := (\`Init).isPrefixOf m || m == \`Std || ([${Str.slice(1, -1)(DRV_STD)}] : List Name).any (·.isPrefixOf m)
def stdTransOk (m : Name) : Bool := stdOk m || ((\`Std).isPrefixOf m && !((\`Std.Net).isPrefixOf m) && !((\`Std.Internal).isPrefixOf m))
def guilCharOk (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\\''
def guilSegOk (s : String) : Bool := s.length >= 2 && s.front == '«' && s.back == '»' && let b := (s.drop 1).dropEnd 1; !b.isEmpty && b.all guilCharOk
def guilOk (raw : String) : Bool := (raw.splitOn ".").all fun s => if s.contains '«' || s.contains '»' then guilSegOk s else true
def chkMsg (ml : MessageLog) (bad : Bool) (fb : String) : IO Unit := if bad then do die (← match ml.toList.find? (fun m => m.severity == .error || m.severity == .warning) with | some m => m.toString | none => pure fb) else pure ()
def addSpan (ic : Parser.InputContext) (p e : String.Pos.Raw) (ls : Std.HashSet Nat) : Std.HashSet Nat := if p < e then let l1 := (ic.fileMap.toPosition p).line; (List.range ((ic.fileMap.toPosition ⟨e.byteIdx - 1⟩).line - l1 + 1)).foldl (fun m d => m.insert (l1 + d)) ls else ls
def addInfo (ic : Parser.InputContext) (ls : Std.HashSet Nat) : SourceInfo → Std.HashSet Nat | .original _ p _ e => addSpan ic p e ls | _ => ls
def optionOk (name value : String) : Bool :=
  (value == "false" && ("${Arr.join(SAFE_OPTIONS_OFF, " ")}".splitOn " ").contains name) ||
    (["true", "false"].contains value && ("${Arr.join(SAFE_OPTION_FAMILIES, " ")}".splitOn " ").any fun p => name.startsWith p && name.length > p.length)
def boundedOptionOk (name digits : String) : Bool :=
  !digits.isEmpty && digits.all Char.isDigit && digits.front != '0' &&
    ([${Arr.join(
      Arr.map(BOUNDED_OPTIONS, (o) => `("${o.name}", ${String(o.max)})`),
      ", "
    )}] : List (String × Nat)).any fun (option, cap) => option == name && digits.toNat?.any (· <= cap)
def optionArgsOk (cs : Array Syntax) : Bool :=
  match cs[1]!, cs[3]! with
  | .ident _ raw id _, .atom _ value => cs[2]!.getArgs.isEmpty && raw.toString == id.toString && optionOk raw.toString value
  | .ident _ raw id _, .node _ \`num #[.atom _ digits] => cs[2]!.getArgs.isEmpty && raw.toString == id.toString && boundedOptionOk raw.toString digits
  | _, _ => false
def optionKinds : List Name := [\`Lean.Parser.Command.set_option, \`Lean.Parser.Term.set_option, \`Lean.Parser.Tactic.set_option]
partial def chk (ic : Parser.InputContext) (s : Syntax) (ls : Std.HashSet Nat) : IO (Std.HashSet Nat) := match s with
  | .node _ k cs => do
    if k == \`Lean.Parser.Command.docComment || k == \`Lean.Parser.Command.moduleDoc then return ls
    if k == strLitKind || k == charLitKind || k == interpolatedStrLitKind || k == numLitKind || k == scientificLitKind then return match s.getPos?, s.getTailPos? with | some p, some e => addSpan ic p e ls | _, _ => ls
    if K.2.2.2.2.2.contains k.toString then die s!"forbidden syntax {k}"
    if optionKinds.contains k then
      unless optionArgsOk cs do die s!"forbidden option {cs[1]!.getId}{(cs[3]!.getHead?.map fun v => s!" {v.getAtomVal}").getD ""}"
      let .atom info "set_option" := cs[0]! | die "forbidden option keyword"
      return ← (cs.extract 1 cs.size).foldlM (fun m c => chk ic c m) (addInfo ic ls info)
    if k == \`Lean.Parser.Term.attrInstance then let ak := cs[1]!.getKind.toString; if ak != "Lean.Parser.Attr.simp" && ak != "Lean.Parser.Attr.ext" && !(ak == "Lean.Parser.Attr.simple" && cs[1]![0]!.isIdent && K.2.1.contains cs[1]![0]!.getId.toString) then die s!"forbidden attr {ak}"
    if k == \`Lean.Parser.Command.derivingClass && !(cs[1]!.isIdent && K.2.2.1.contains cs[1]!.getId.toString) then die "forbidden deriving"
    cs.foldlM (fun m c => chk ic c m) ls
  | .atom info v => let t := v.trimAscii.toString; if K.2.2.2.1.contains t then die s!"forbidden token {t}" else pure (addInfo ic ls info)
  | .ident info r v _ => let raw := r.toString; if raw.any (fun c => c == '«' || c == '»') && !guilOk raw then die s!"forbidden guillemet ident {v}" else if (v.toString.splitOn ".").any K.2.2.2.2.1.contains then die s!"forbidden ident {v}" else pure (addInfo ic ls info)
  | .missing => die "missing syntax"`;

export const DRV_SRC = `import Lean.Elab.Frontend
import Lean.Elab.MutualInductive
import Lean.Meta.NatTable
import Lean.Elab.Tactic.Omega
import Lean.Replay
import Lean.Meta.Tactic.Contradiction
import Lean.Meta.Tactic.Delta
import Lean.Meta.Tactic.Subst
${OLEAN_IMPORTS}
${OLEAN_CHECKS}
${LEAN_INPUT_POLICY}
open Lean Elab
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
  return result
partial def countAndsM (e : Expr) : Meta.MetaM Nat := Meta.forallTelescopeReducing e fun _ b => do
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
  | _ => die "bad args"
`;
