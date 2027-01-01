import proofseam.kcheck.arena.trace

namespace Proofseam.KCheck.Arena
private abbrev jsonRow := JsonCodec.jsonBoolRow

def exportRecTokens : ExportRecord → List String
  | .nameStr id pre emptyPart =>
    ["ns", toString id, toString pre, if emptyPart then "1" else "0"]
  | .nameNum id pre => ["nn", toString id, toString pre]
  | .levelSucc id inner => ["ls", toString id, toString inner]
  | .levelParam id nameIdx => ["lp", toString id, toString nameIdx]
  | .levelMax id lhs rhs => ["lm", toString id, toString lhs, toString rhs]
  | .levelIMax id lhs rhs => ["li", toString id, toString lhs, toString rhs]
  | .exprBVar id idx => ["eb", toString id, toString idx]
  | .exprSort id lvl => ["es", toString id, toString lvl]
  | .exprConst id nameIdx us =>
    ["ec", toString id, toString nameIdx, toString us.length] ++ us.map toString
  | .exprApp id fnIdx argIdx => ["ea", toString id, toString fnIdx, toString argIdx]
  | .exprLam id nameIdx tyIdx bodyIdx =>
    ["el", toString id, toString nameIdx, toString tyIdx, toString bodyIdx]
  | .exprForall id nameIdx tyIdx bodyIdx =>
    ["ef", toString id, toString nameIdx, toString tyIdx, toString bodyIdx]
  | .exprLet id nameIdx tyIdx valIdx bodyIdx =>
    ["et", toString id, toString nameIdx, toString tyIdx, toString valIdx, toString bodyIdx]
  | .exprProj id typeNameIdx structIdx => ["ep", toString id, toString typeNameIdx, toString structIdx]
  | .exprMData id innerIdx => ["em", toString id, toString innerIdx]

def orderingToken : Ordering → String
  | .lt => "lt"
  | .eq => "eq"
  | .gt => "gt"

abbrev natListTokens := JsonCodec.natListTokens

def arenaOpTokens : ArenaOp → List String
  | .expBVar idx => ["eb", toString idx]
  | .expApp f a => ["ea", toString f, toString a]
  | .expLam t b => ["el", toString t, toString b]
  | .expForall t b => ["ef", toString t, toString b]
  | .sesBVar idx => ["sb", toString idx]
  | .sesApp f a => ["sa", toString f, toString a]
  | .sesLam t b => ["sl", toString t, toString b]
  | .sesForall t b => ["sf", toString t, toString b]
  | .rollback mark => ["rb", toString mark]
  | .evict => ["ev"]

def encodeCase (c : VectorCase) : String :=
  match c with
  | .dag maxIds recs =>
    let counts := match runExport (ExportState.init maxIds) recs with
      | some st => [toString (st.namesLen - 1), toString (st.levelsLen - 1), toString st.exprsLen]
      | none => ["0", "0", "0"]
    jsonRow "dag" (caseVerdict c)
      (toString maxIds :: counts ++ (toString recs.length :: recs.flatMap exportRecTokens))
  | .natLimb raw =>
    let trimmed := trimLimbs raw
    jsonRow "nat_limb" (caseVerdict c) (natListTokens raw ++ natListTokens trimmed)
  | .natCmp a b =>
    let ord := cmpLimbs (trimLimbs a) (trimLimbs b)
    jsonRow "nat_cmp" (caseVerdict c) (orderingToken ord :: natListTokens a ++ natListTokens b)
  | .natAdd a b =>
    let sum := addLimbs limbBase a b
    jsonRow "nat_add" (caseVerdict c) (natListTokens a ++ natListTokens b ++ natListTokens sum)
  | .natDec digits =>
    jsonRow "nat_dec" (caseVerdict c) (natListTokens digits)
  | .arena ec sc ops =>
    let (finalArena, outcomes) := evalArenaTrace (DualArena.empty ec sc) ops
    let flags := outcomes.map JsonCodec.boolDigit
    jsonRow "arena" (caseVerdict c)
      ([toString ec, toString sc, toString finalArena.exportNodes.length,
        toString finalArena.sessionNodes.length, toString ops.length] ++
        flags ++ ops.flatMap arenaOpTokens)

private def stepRng (s : Nat) : Nat :=
  (1664525 * s + 1013904223) % 4294967296

def u64Max : Nat := limbBase - 1

def dagFixtures : List VectorCase := [
  .dag 16 [.nameStr 1 0 false, .nameNum 2 1, .levelParam 1 1, .levelSucc 2 1, .levelMax 3 0 2,
    .levelIMax 4 2 3, .exprBVar 0 0, .exprSort 1 4, .exprConst 2 2 [1, 3], .exprApp 3 2 1,
    .exprLam 4 0 1 0, .exprForall 5 1 1 0, .exprLet 6 2 1 3 0, .exprProj 7 1 3, .exprMData 8 7],
  .dag 10 [.nameStr 1 1 false], .dag 10 [.nameStr 1 2 false], .dag 10 [.nameStr 2 0 false],
  .dag 10 [.nameStr 1 0 true], .dag 10 [.nameStr 1 0 false, .nameStr 1 0 false],
  .dag 10 [.nameNum 1 1], .dag 10 [.levelSucc 1 1], .dag 10 [.levelSucc 1 2],
  .dag 10 [.levelParam 1 0], .dag 10 [.levelParam 1 1], .dag 10 [.levelMax 1 0 1],
  .dag 10 [.levelIMax 1 1 0], .dag 10 [.levelSucc 2 0], .dag 10 [.levelSucc 1 0, .levelSucc 1 0],
  .dag 10 [.exprBVar 1 0], .dag 10 [.exprBVar 0 0, .exprBVar 0 1], .dag 10 [.exprSort 0 1],
  .dag 10 [.exprConst 0 0 []], .dag 10 [.exprConst 0 1 []],
  .dag 10 [.nameStr 1 0 false, .exprConst 0 1 [1]], .dag 10 [.exprApp 0 0 0],
  .dag 10 [.exprBVar 0 0, .exprApp 1 0 1], .dag 10 [.exprBVar 0 0, .exprApp 1 2 0],
  .dag 10 [.exprBVar 0 0, .exprLam 1 1 0 0], .dag 10 [.exprBVar 0 0, .exprLam 1 0 1 0],
  .dag 10 [.exprBVar 0 0, .exprForall 1 0 0 1], .dag 10 [.exprBVar 0 0, .exprLet 1 0 0 1 0],
  .dag 10 [.exprBVar 0 0, .exprProj 1 0 0], .dag 10 [.nameStr 1 0 false, .exprBVar 0 0, .exprProj 1 1 1],
  .dag 10 [.exprMData 0 0], .dag 3 [.nameStr 1 0 false, .levelSucc 1 0, .exprBVar 0 0, .exprBVar 1 1],
  .dag 3 [.nameStr 1 0 false, .levelSucc 1 0, .exprBVar 0 0]]

def natFixtures : List VectorCase := [
  .natLimb [], .natLimb [0], .natLimb [0, 0], .natLimb [1], .natLimb [1, 0], .natLimb [0, 1],
  .natLimb [0, 1, 0], .natLimb [u64Max], .natLimb [u64Max, 0, 0], .natLimb [0, u64Max, 1],
  .natLimb [0, u64Max, 1, 0], .natCmp [] [0, 0], .natCmp [0] [1], .natCmp [u64Max] [0, 1],
  .natCmp [u64Max, 0] [0, 1, 0], .natCmp [5, 1, 0] [4, 1], .natCmp [0, 0, 1] [u64Max, u64Max],
  .natAdd [] [], .natAdd [0, 0] [1, 0], .natAdd [u64Max] [1], .natAdd [u64Max, u64Max] [1],
  .natAdd [u64Max, 0, 1] [1, u64Max], .natDec [], .natDec [0], .natDec [0, 0], .natDec [0, 1],
  .natDec [1, 0], .natDec [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]]

def arenaFixtures : List VectorCase := [
  .arena 3 2 [.expBVar 0, .expBVar 1, .expApp 0 1, .expBVar 0, .expBVar 2, .sesBVar 2, .sesApp 2 3,
    .sesBVar 5, .sesBVar 0, .sesApp 2 3, .rollback 2, .rollback 4, .evict, .sesBVar 9, .sesApp 0 3, .evict],
  .arena 2 3 [.expBVar 0, .expApp 0 1, .expBVar 1, .sesApp 0 1, .sesLam 0 2, .sesForall 1 3,
    .sesBVar 9, .rollback 3, .sesForall 1 2, .rollback 2, .sesLam 0 1, .evict],
  .arena 2 0 [.expBVar 0, .expBVar 1, .sesBVar 0, .sesBVar 2, .evict],
  .arena 1 2 [.expBVar 0, .sesApp 0 1, .sesLam 0 0, .sesApp 0 1, .sesBVar 4, .evict, .sesLam 0 0, .evict]]

def seededDagCases (seed : Nat) : List VectorCase :=
  (List.range 8).flatMap fun n =>
    let s1 := stepRng (seed + n * 17 + 1); let s2 := stepRng s1
    let b0 := n * 7 + s1 % 7; let b1 := n * 11 + s2 % 11
    [.dag 12 [.nameStr 1 0 false, .nameNum 2 1, .levelParam 1 1, .levelSucc 2 1, .levelMax 3 0 2,
        .exprBVar 0 b0, .exprSort 1 3, .exprConst 2 2 [1, 2], .exprApp 3 2 0, .exprLam 4 1 1 3,
        .exprLet 5 0 1 3 0, .exprBVar 6 b1],
     .dag 12 [.nameStr 1 0 false, .exprBVar 0 b0, .exprApp 1 0 (1 + n + s1 % 3)],
     .dag 4 [.nameStr 1 0 false, .levelParam 1 1, .exprBVar 0 b0, .exprSort 1 1, .exprApp 2 0 1]]

def seededNatCases (seed : Nat) : List VectorCase :=
  (List.range 8).flatMap fun n =>
    let s1 := stepRng (seed + n * 31 + 7); let s2 := stepRng s1; let s3 := stepRng s2
    let a := [(s1 * 4294967296 + s2) % limbBase, s3 % 17, 0]
    let b := [(s2 * 4294967296 + s3) % limbBase, s1 % 17]
    [.natLimb a, .natCmp a b, .natAdd a b]

def seededArenaCases (seed : Nat) : List VectorCase :=
  (List.range 4).map fun n =>
    let s := stepRng (seed + n * 53 + 11)
    let k0 := s % 7; let k1 := (s / 7) % 7 + 8; let k2 := (s / 49) % 7 + 16; let k3 := (s / 343) % 7 + 24
    .arena 3 2 [.expBVar k0, .expBVar k1, .expApp 0 1, .expBVar k2, .sesBVar k2, .sesApp 2 3,
      .sesBVar k3, .sesApp 2 3, .rollback 4, .sesLam 0 3, .rollback 2, .evict, .sesBVar k3,
      .sesForall 1 3, .evict]

def vectorCases (seed : Nat) : List VectorCase :=
  dagFixtures ++ natFixtures ++ arenaFixtures ++
    seededDagCases seed ++ seededNatCases seed ++ seededArenaCases seed

def emitVectors (seed : Nat) : List String :=
  (vectorCases seed).map encodeCase

def emitText (seed : Nat) : String :=
  String.intercalate "\n" (emitVectors seed)

theorem emitVectors_length (seed : Nat) :
    (emitVectors seed).length = (vectorCases seed).length :=
  List.length_map encodeCase

theorem emitVectors_mem_iff (seed : Nat) (row : String) :
    row ∈ emitVectors seed ↔ ∃ c ∈ vectorCases seed, encodeCase c = row :=
  List.mem_map

theorem emitVectors_deterministic (s1 s2 : Nat) (h : s1 = s2) :
    emitVectors s1 = emitVectors s2 :=
  congrArg emitVectors h

theorem emitText_deterministic (s1 s2 : Nat) (h : s1 = s2) :
    emitText s1 = emitText s2 :=
  congrArg emitText h

abbrev parseNat := JsonCodec.parseNat

def parseOrderingChars : List Char → Option Ordering
  | ['l', 't'] => some .lt | ['e', 'q'] => some .eq | ['g', 't'] => some .gt | _ => none

def parseExportRec : List (List Char) → Option (ExportRecord × List (List Char))
  | ['n', 's'] :: a :: b :: f :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun p => JsonCodec.parseFlagChars f >>= fun e => some (.nameStr id p e, r)
  | ['n', 'n'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun p => some (.nameNum id p, r)
  | ['l', 's'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun i => some (.levelSucc id i, r)
  | ['l', 'p'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun n => some (.levelParam id n, r)
  | ['l', 'm'] :: a :: b :: c :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun l => JsonCodec.parseNatChars c >>= fun x => some (.levelMax id l x, r)
  | ['l', 'i'] :: a :: b :: c :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun l => JsonCodec.parseNatChars c >>= fun x => some (.levelIMax id l x, r)
  | ['e', 'b'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun i => some (.exprBVar id i, r)
  | ['e', 's'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun l => some (.exprSort id l, r)
  | ['e', 'c'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun n => JsonCodec.parseNatList r >>= fun (us, r') => some (.exprConst id n us, r')
  | ['e', 'a'] :: a :: b :: c :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun f => JsonCodec.parseNatChars c >>= fun x => some (.exprApp id f x, r)
  | ['e', 'l'] :: a :: b :: c :: d :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun n => JsonCodec.parseNatChars c >>= fun t => JsonCodec.parseNatChars d >>= fun y => some (.exprLam id n t y, r)
  | ['e', 'f'] :: a :: b :: c :: d :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun n => JsonCodec.parseNatChars c >>= fun t => JsonCodec.parseNatChars d >>= fun y => some (.exprForall id n t y, r)
  | ['e', 't'] :: a :: b :: c :: d :: e :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun n => JsonCodec.parseNatChars c >>= fun t => JsonCodec.parseNatChars d >>= fun v => JsonCodec.parseNatChars e >>= fun y => some (.exprLet id n t v y, r)
  | ['e', 'p'] :: a :: b :: c :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun n => JsonCodec.parseNatChars c >>= fun s => some (.exprProj id n s, r)
  | ['e', 'm'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun id => JsonCodec.parseNatChars b >>= fun i => some (.exprMData id i, r)
  | _ => none

def parseExportRecs : Nat → List (List Char) → Option (List ExportRecord × List (List Char))
  | 0, ts => some ([], ts)
  | k + 1, ts => parseExportRec ts >>= fun (r, r1) => parseExportRecs k r1 >>= fun (rs, r2) => some (r :: rs, r2)

def parseArenaOp : List (List Char) → Option (ArenaOp × List (List Char))
  | ['e', 'b'] :: a :: r => JsonCodec.parseNatChars a >>= fun i => some (.expBVar i, r)
  | ['e', 'a'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun f => JsonCodec.parseNatChars b >>= fun x => some (.expApp f x, r)
  | ['e', 'l'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun t => JsonCodec.parseNatChars b >>= fun y => some (.expLam t y, r)
  | ['e', 'f'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun t => JsonCodec.parseNatChars b >>= fun y => some (.expForall t y, r)
  | ['s', 'b'] :: a :: r => JsonCodec.parseNatChars a >>= fun i => some (.sesBVar i, r)
  | ['s', 'a'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun f => JsonCodec.parseNatChars b >>= fun x => some (.sesApp f x, r)
  | ['s', 'l'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun t => JsonCodec.parseNatChars b >>= fun y => some (.sesLam t y, r)
  | ['s', 'f'] :: a :: b :: r => JsonCodec.parseNatChars a >>= fun t => JsonCodec.parseNatChars b >>= fun y => some (.sesForall t y, r)
  | ['r', 'b'] :: a :: r => JsonCodec.parseNatChars a >>= fun m => some (.rollback m, r)
  | ['e', 'v'] :: r => some (.evict, r)
  | _ => none

def parseArenaOps : Nat → List (List Char) → Option (List ArenaOp × List (List Char))
  | 0, ts => some ([], ts)
  | k + 1, ts => parseArenaOp ts >>= fun (op, r1) => parseArenaOps k r1 >>= fun (ops, r2) => some (op :: ops, r2)

inductive DecodedRow where
  | dag (verdict : Bool) (maxIds namesCount levelsCount exprsCount : Nat) (recs : List ExportRecord)
  | natLimb (verdict : Bool) (raw trimmed : List Nat)
  | natCmp (verdict : Bool) (ord : Ordering) (a b : List Nat)
  | natAdd (verdict : Bool) (a b sum : List Nat)
  | natDec (verdict : Bool) (digits : List Nat)
  | arena (verdict : Bool) (exportCap sessionCap finalExp finalSes : Nat) (outcomes : List Bool) (ops : List ArenaOp)
  deriving Repr

def DecodedRow.verdict : DecodedRow → Bool
  | .dag v _ _ _ _ _ | .natLimb v _ _ | .natCmp v _ _ _ | .natAdd v _ _ _ | .natDec v _ | .arena v _ _ _ _ _ _ => v

def DecodedRow.MatchesCase : DecodedRow → VectorCase → Prop
  | .dag _ m _ _ _ rs, .dag m' rs' => m = m' ∧ rs = rs'
  | .natLimb _ r _, .natLimb r' => r = r'
  | .natCmp _ _ a b, .natCmp a' b' => a = a' ∧ b = b'
  | .natAdd _ a b _, .natAdd a' b' => a = a' ∧ b = b'
  | .natDec _ ds, .natDec ds' => ds = ds'
  | .arena _ ec sc _ _ _ ops, .arena ec' sc' ops' => ec = ec' ∧ sc = sc' ∧ ops = ops'
  | _, _ => False

def DecodedRow.Sound : DecodedRow → Prop
  | .dag verdict maxIds namesCount levelsCount exprsCount recs =>
    verdict = (runExport (ExportState.init maxIds) recs).isSome ∧
    match runExport (ExportState.init maxIds) recs with
    | some st => verdict = true ∧ namesCount = st.namesLen - 1 ∧ levelsCount = st.levelsLen - 1 ∧
        exprsCount = st.exprsLen ∧ (∀ r ∈ recs, ∀ c ∈ sameKindChildren r, c < recordId r)
    | none => verdict = false ∧ namesCount = 0 ∧ levelsCount = 0 ∧ exprsCount = 0
  | .natLimb verdict raw trimmed =>
    verdict = isCanonicalLimbs limbBase raw ∧ trimmed = trimLimbs raw ∧
    evalLimbs limbBase trimmed = evalLimbs limbBase raw ∧ trimmed.getLast? ≠ some 0 ∧
    (verdict = true → trimmed = raw ∧ encodeLimbs limbBase (evalLimbs limbBase raw) = raw)
  | .natCmp verdict ord a b =>
    ord = cmpLimbs (trimLimbs a) (trimLimbs b) ∧
    verdict = decide (ord = compare (evalLimbs limbBase a) (evalLimbs limbBase b)) ∧
    ((∀ x ∈ a, x < limbBase) → (∀ x ∈ b, x < limbBase) →
      verdict = true ∧ ord = compare (evalLimbs limbBase a) (evalLimbs limbBase b))
  | .natAdd verdict a b sum =>
    verdict = true ∧ sum = addLimbs limbBase a b ∧ isCanonicalLimbs limbBase sum = true ∧
    evalLimbs limbBase sum = evalLimbs limbBase a + evalLimbs limbBase b
  | .natDec verdict digits =>
    verdict = isCanonicalDecimal digits ∧
    (verdict = true → digits ≠ [] ∧ (∀ d ∈ digits, d < 10) ∧ evalDecimal digits = evalLimbs 10 digits.reverse)
  | .arena verdict ec sc finalExp finalSes outcomes ops =>
    let (fa, to) := evalArenaTrace (DualArena.empty ec sc) ops
    verdict = true ∧ finalExp = fa.exportNodes.length ∧ finalSes = fa.sessionNodes.length ∧
    outcomes = to ∧ finalExp ≤ ec ∧ finalSes ≤ sc ∧ fa.WellFormed

def decodeRowChars (cs : List Char) : Option DecodedRow :=
  JsonCodec.decodeBoolRowChars cs >>= fun (domain, verdict, tokens) =>
    match domain with
    | ['d', 'a', 'g'] =>
      match tokens with
      | tM :: tN :: tL :: tE :: tC :: rest =>
        JsonCodec.parseNatChars tM >>= fun m => JsonCodec.parseNatChars tN >>= fun n => JsonCodec.parseNatChars tL >>= fun l =>
          JsonCodec.parseNatChars tE >>= fun e => JsonCodec.parseNatChars tC >>= fun c =>
            match parseExportRecs c rest with
            | some (recs, []) => some (.dag verdict m n l e recs)
            | _ => none
      | _ => none
    | ['n', 'a', 't', '_', 'l', 'i', 'm', 'b'] =>
      JsonCodec.parseNatList tokens >>= fun (raw, r1) =>
        match JsonCodec.parseNatList r1 with | some (trimmed, []) => some (.natLimb verdict raw trimmed) | _ => none
    | ['n', 'a', 't', '_', 'c', 'm', 'p'] =>
      match tokens with
      | tO :: r0 =>
        parseOrderingChars tO >>= fun ord => JsonCodec.parseNatList r0 >>= fun (a, r1) =>
          match JsonCodec.parseNatList r1 with | some (b, []) => some (.natCmp verdict ord a b) | _ => none
      | _ => none
    | ['n', 'a', 't', '_', 'a', 'd', 'd'] =>
      JsonCodec.parseNatList tokens >>= fun (a, r1) => JsonCodec.parseNatList r1 >>= fun (b, r2) =>
        match JsonCodec.parseNatList r2 with | some (sum, []) => some (.natAdd verdict a b sum) | _ => none
    | ['n', 'a', 't', '_', 'd', 'e', 'c'] =>
      match JsonCodec.parseNatList tokens with | some (digits, []) => some (.natDec verdict digits) | _ => none
    | ['a', 'r', 'e', 'n', 'a'] =>
      match tokens with
      | tEc :: tSc :: tFe :: tFs :: tC :: r0 =>
        JsonCodec.parseNatChars tEc >>= fun ec => JsonCodec.parseNatChars tSc >>= fun sc => JsonCodec.parseNatChars tFe >>= fun fe =>
          JsonCodec.parseNatChars tFs >>= fun fs => JsonCodec.parseNatChars tC >>= fun cnt =>
            JsonCodec.parseFlags cnt r0 >>= fun (outcomes, r1) =>
              match parseArenaOps cnt r1 with | some (ops, []) => some (.arena verdict ec sc fe fs outcomes ops) | _ => none
      | _ => none
    | _ => none

end Proofseam.KCheck.Arena
