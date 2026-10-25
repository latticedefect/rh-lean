import OAI.Bridge.HalfChainMotive
/-! The sorry leaves of `HalfChainMotive.riemannHypothesis_half_motive` (as in `WiringReport.lean`, for this one
theorem), split into the ½ chain's own (`_half`) and the descent's (`_descA`, `_descB`). -/
open Lean Meta Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let root := ``OAI.Bridge.HalfChainMotive.riemannHypothesis_half_motive
  let mut seen : NameSet := {}
  let mut leaves : Array Name := #[]
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    if deps.contains ``sorryAx then leaves := leaves.push c
    for d in deps do
      if !seen.contains d then stack := stack.push d
  let sorted := leaves.qsort (fun a b => a.toString < b.toString)
  IO.println s!"CLOSURE {seen.size}  SORRY LEAVES {sorted.size}"
  for l in sorted do IO.println s!"LEAF {l}"
