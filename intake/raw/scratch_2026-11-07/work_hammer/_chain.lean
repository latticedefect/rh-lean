import Theorems
import Vendor
open Lean Meta Elab Command

/-- modules we search: the repo's own built libraries -/
def inRepo (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => let m := env.header.moduleNames[i.toNat]!
              (`Theorems).isPrefixOf m || (`Vendor).isPrefixOf m || (`Solutions).isPrefixOf m || (`Definitions).isPrefixOf m
  | none => false

run_cmd do
  let env ← getEnv
  let leaf ← liftTermElabM <| Term.elabTerm (← `(∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0)) none
  let rh ← liftTermElabM <| Term.elabTerm (← `(_root_.RiemannHypothesis)) none
  -- index sorry-free repo theorems by the head constant of their type
  let mut idx : Std.HashMap Name (Array Name) := {}
  let mut targets : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal || !inRepo env n then continue
    unless ci matches .thmInfo _ do continue
    let ty := ci.type
    let used := ty.getUsedConstants
    if used.contains ``RiemannHypothesis || used.contains ``riemannZeta then
      targets := targets.push n
    match ty.getAppFn.constName? with
    | some h => idx := idx.insert h ((idx.getD h #[]).push n)
    | none => pure ()
  let mut report : Array MessageData := #[]
  let mut closed : Array Name := #[]
  for t in targets do
    let ci := (env.find? t).get!
    let res ← liftTermElabM <| forallTelescope ci.type fun xs body => do
      let concl ← (do
        if ← isDefEq body rh then return true
        let b ← mkForallFVars #[] body
        isDefEq b leaf)
      unless concl do return none
      -- hypotheses that are closed propositions (not depending on earlier binders)
      let mut missing : Array Expr := #[]
      let mut found := 0
      for x in xs do
        let h ← inferType x
        unless ← isProp h do continue
        if h.hasFVar then missing := missing.push h; continue
        let some hd := h.getAppFn.constName? | missing := missing.push h; continue
        let cands := idx.getD hd #[]
        let mut ok := false
        for c in cands do
          let cty := (env.find? c).get!.type
          if ← withoutModifyingState (isDefEq cty h) then
            let axs ← collectAxioms c
            unless axs.contains ``sorryAx do ok := true; break
        if ok then found := found + 1 else missing := missing.push h
      return some (found, missing)
    match res with
    | none => pure ()
    | some (found, missing) =>
      if missing.isEmpty then closed := closed.push t
      if missing.size ≤ 1 then
        report := report.push m!"{t}: {found} hypotheses proved, {missing.size} open: {missing}"
  logInfo m!"theorems concluding RH/leaf (with all closed hypotheses found): CLOSED = {closed}"
  for r in report do logInfo r
