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
