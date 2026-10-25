import OAI.Bridge.HalfChainMotive
open Lean Meta Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let root := `OAI.Bridge.HalfChainMotive.riemannHypothesis_half_motive
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[root]
  let mut leaves : Array Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => pure ()
    | some ci =>
      let deps := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      if deps.contains ``sorryAx then leaves := leaves.push c
      for d in deps do
        if !seen.contains d then stack := stack.push d
  for l in leaves.qsort (·.toString < ·.toString) do
    IO.println s!"LEAF {l}"
  IO.println s!"COUNT {leaves.size}"
