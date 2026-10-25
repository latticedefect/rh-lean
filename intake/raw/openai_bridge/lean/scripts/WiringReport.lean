/-! Wiring report body (imports are prepended by `wiring_report.sh`).
For every theorem in `OAI.Bridge` or in the thesis port `OAI.Thesis.RHProof` (namespace `RHProof`) whose conclusion is
`RiemannHypothesis`, `riemannZeta _ ≠ 0` or `beta ≤ _`:
the `sorry` leaves of its dependency closure (constants whose own value uses `sorryAx`), its Prop hypotheses
(`[OPEN P]` = a Bridge- or `RHProof`-defined predicate, `[STRUCT S]` = a Bridge or `RHProof` structure taken as an
argument and not constructed in the theorem, `[domain]` = a bound on `Re s`), and the non-standard axioms of its
dependency closure (`[AXIOM a]` = every axiom other than `propext`, `Classical.choice`, `Quot.sound`, `sorryAx`).
A theorem is wired only if all three lists (apart from `[domain]`) are empty. -/
open Lean Meta Elab Command

def conclusionKind (b : Expr) : Option String :=
  if b.isConstOf ``RiemannHypothesis then some "RH"
  else if b.isAppOfArity ``Ne 3 && (b.getArg! 1).getAppFn.isConstOf ``riemannZeta then some "zeta≠0"
  else if b.isAppOfArity ``LE.le 4 && (b.getArg! 2).isConstOf ``OAI.SevenEighths.HeckeZeroSupremum.beta then
    some "beta≤"
  else none

/-- Namespaces whose predicates and structures count as open inputs: the Bridge and the thesis port. -/
def openPrefixes : List Name := [`OAI.Bridge, `RHProof]

def inOpenPrefix (n : Name) : Bool := openPrefixes.any (·.isPrefixOf n)

def isBridgePred (env : Environment) (n : Name) : MetaM Bool := do
  if (`OAI.Bridge).isPrefixOf n then
    match env.find? n with
    | some (.defnInfo d) => forallTelescope d.type fun _ b => pure b.isProp
    | _ => return false
  else if (`RHProof).isPrefixOf n then
    -- the thesis also introduces predicates as `axiom P : Prop` / `opaque`
    match env.find? n with
    | some (.defnInfo d) => forallTelescope d.type fun _ b => pure b.isProp
    | some (.axiomInfo d) => forallTelescope d.type fun _ b => pure b.isProp
    | some (.opaqueInfo d) => forallTelescope d.type fun _ b => pure b.isProp
    | _ => return false
  else return false

/-- Sorry leaves below every constant reachable from `root`, memoized (iterative post-order). -/
def sorryLeaves (env : Environment) (root : Name) (memo : Std.HashMap Name (Array Name)) :
    Std.HashMap Name (Array Name) := Id.run do
  let mut memo := memo
  let mut stack : Array (Name × Bool) := #[(root, false)]
  while !stack.isEmpty do
    let (c, done) := stack.back!
    stack := stack.pop
    if memo.contains c then continue
    match env.find? c with
    | none => memo := memo.insert c #[]
    | some ci =>
      let deps := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      if done then
        let mut acc : Array Name := if deps.contains ``sorryAx then #[c] else #[]
        for d in deps do
          for l in memo.getD d #[] do
            if !acc.contains l then acc := acc.push l
        memo := memo.insert c acc
      else
        stack := stack.push (c, true)
        for d in deps do
          if !memo.contains d then stack := stack.push (d, false)
  return memo

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]

/-- Constants a constant's axiom closure goes through (as `#print axioms`: type, value, and for an inductive the
constructor types of its mutual block, inlined so that inductive ↔ constructor references make no cycle). -/
def axiomDeps (env : Environment) (ci : ConstantInfo) : Array Name := Id.run do
  let mut deps := ci.type.getUsedConstants ++
    ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  if let .inductInfo v := ci then
    for j in v.all do
      if let some (.inductInfo w) := env.find? j then
        deps := deps ++ w.type.getUsedConstants
        for c in w.ctors do
          if let some cc := env.find? c then deps := deps ++ cc.type.getUsedConstants
    deps := deps.filter (!v.all.contains ·)
  return deps

/-- Non-standard axioms below every constant reachable from `root`, memoized (iterative post-order). -/
def axiomLeaves (env : Environment) (root : Name) (memo : Std.HashMap Name (Array Name)) :
    Std.HashMap Name (Array Name) := Id.run do
  let mut memo := memo
  let mut stack : Array (Name × Bool) := #[(root, false)]
  while !stack.isEmpty do
    let (c, done) := stack.back!
    stack := stack.pop
    if memo.contains c then continue
    match env.find? c with
    | none => memo := memo.insert c #[]
    | some ci =>
      let deps := axiomDeps env ci
      if done then
        let mut acc : Array Name :=
          if ci matches .axiomInfo _ && !standardAxioms.contains c then #[c] else #[]
        for d in deps do
          for l in memo.getD d #[] do
            if !acc.contains l then acc := acc.push l
        memo := memo.insert c acc
      else
        stack := stack.push (c, true)
        for d in deps do
          if !memo.contains d then stack := stack.push (d, false)
  return memo

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut targets : Array (Name × String) := #[]
  let inScope (n : Name) : Bool := (env.getModuleIdxFor? n).any fun i =>
    (`OAI.Bridge).isPrefixOf env.header.moduleNames[i.toNat]! ||
      (`OAI.Thesis.RHProof).isPrefixOf env.header.moduleNames[i.toNat]!
  for (n, ci) in env.constants.toList do
    if !inScope n || n.isInternal then continue
    unless ci matches .thmInfo _ do continue
    if let some k ← liftTermElabM (forallTelescope ci.type fun _ b => pure (conclusionKind b)) then
      targets := targets.push (n, k)
  targets := targets.qsort (fun a b => a.1.toString < b.1.toString)
  let mut memo : Std.HashMap Name (Array Name) := {}
  let mut axMemo : Std.HashMap Name (Array Name) := {}
  let mut closed : Array Name := #[]
  let mut rows : Array String := #[]
  let mut heads : Array Name := #[]
  for (n, k) in targets do
    memo := sorryLeaves env n memo
    axMemo := axiomLeaves env n axMemo
    let leaves := memo.getD n #[]
    let axs := (axMemo.getD n #[]).qsort (fun a b => a.toString < b.toString)
    let ci := (env.find? n).get!
    let hyps ← liftTermElabM <| forallTelescope ci.type fun xs _ => do
      let mut out : Array (Bool × String) := #[]
      for x in xs do
        let t ← inferType x
        -- a Bridge structure passed as data (e.g. a tower) is an open input unless the theorem is instantiated
        let structHead ← forallTelescope t fun _ b => pure b.getAppFn.constName?
        if let some h := structHead then
          if inOpenPrefix h && isStructure env h then
            out := out.push (false, s!"[STRUCT {h}] " ++ (toString (← ppExpr t)).take 150)
            continue
        if ← isProp t then
          let isDomain := t.isAppOfArity ``LT.lt 4 && (t.getArg! 3).getAppFn.isConstOf ``Complex.re ||
            t.isAppOfArity ``LE.le 4 && (t.getArg! 3).getAppFn.isConstOf ``Complex.re
          let tag ← match structHead with
            | some h => do pure (if ← isBridgePred env h then s!"[OPEN {h}] " else "")
            | none => pure ""
          out := out.push (isDomain, (if isDomain then "[domain] " else tag) ++ (toString (← ppExpr t)).take 150)
      pure out
    let open_ := hyps.filter (!·.1)
    for (_, h) in open_ do
      for pre in ["[OPEN ", "[STRUCT "] do
        if h.startsWith pre then
          let nm := ((h.drop pre.length).takeWhile (· != ']')).toName
          if !heads.contains nm then heads := heads.push nm
    if leaves.isEmpty && open_.isEmpty && axs.isEmpty then closed := closed.push n
    let mut s := s!"== {n}  [{k}]\n   sorry leaves: {leaves.toList}\n"
    for (_, h) in open_ do s := s ++ s!"   hyp: {h.replace "\n" " "}\n"
    for a in axs do s := s ++ s!"   [AXIOM {a}]\n"
    rows := rows.push s
  IO.println s!"### CLOSED (no sorry, no open hypothesis, no non-standard axiom): {closed.size} of {targets.size}"
  for n in closed do IO.println s!"   {n}"
  IO.println "### ALL TARGETS"
  for r in rows do IO.print r
  -- providers: Bridge / RHProof declarations whose conclusion is an open input (P …, S, Nonempty S, ∃ _ : S, _)
  IO.println "### PROVIDERS of each open input (sorry leaves | own open inputs [| axioms])"
  for h in heads do
    let mut provs : Array String := #[]
    for (n, ci) in env.constants.toList do
      if !inOpenPrefix n || n.isInternal then continue
      let hit ← liftTermElabM <| forallTelescope ci.type fun _ b => do
        let b ← whnfR b
        let f := b.getAppFn.constName?
        if f == some h then return true
        if (b.isAppOfArity ``Nonempty 1) && (b.getArg! 0).getAppFn.constName? == some h then return true
        if (b.isAppOfArity ``Exists 2) && (b.getArg! 0).getAppFn.constName? == some h then return true
        return false
      if !hit then continue
      memo := sorryLeaves env n memo
      axMemo := axiomLeaves env n axMemo
      let own ← liftTermElabM <| forallTelescope ci.type fun xs _ => do
        let mut o : Array String := #[]
        for x in xs do
          let t ← inferType x
          let hd ← forallTelescope t fun _ b => pure b.getAppFn.constName?
          if let some g := hd then
            if inOpenPrefix g && (isStructure env g || (← isBridgePred env g)) then
              o := o.push g.components.getLast!.toString
        pure o
      let axs := (axMemo.getD n #[]).qsort (fun a b => a.toString < b.toString)
      let axStr := if axs.isEmpty then "" else s!" | axioms {axs.toList}"
      provs := provs.push
        s!"   {n}  sorry {(memo.getD n #[]).toList.map (·.components.getLast!)} | needs {own.toList}{axStr}"
    IO.println s!"== {h}: {provs.size} provider(s)"
    for p in provs do IO.println p
