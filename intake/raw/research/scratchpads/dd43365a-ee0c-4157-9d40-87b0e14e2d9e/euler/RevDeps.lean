import OAI.Bridge.HalfChainMotive
open Lean Meta Elab Command

/-- Closure of `root`, and the reverse edges inside it. -/
#eval show CommandElabM Unit from do
  let env ← getEnv
  let root := `OAI.Bridge.HalfChainMotive.riemannHypothesis_half_motive
  let leaves : List Name := [
    `OAI.SevenEighths.ProbeEuler.unramifiedClosed_second_region_bound_half,
    `OAI.SevenEighths.ProbeEuler.unramifiedClosed_open_region_bound_half,
    `OAI.SevenEighths.ProbeEuler.open_region_denominators_half,
    `OAI.SevenEighths.PrincipalSlotEstimate.principal_marked_error_bounds_half,
    `OAI.SevenEighths.PrincipalSlotEstimate.region_marked_error_bounds_half,
    `OAI.SevenEighths.ProbeFiniteProductBounds.marked_bound_half,
    `OAI.SevenEighths.PrincipalSignalComparison.principalSlot_differentiableAt_half]
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[root]
  let mut rev : Std.HashMap Name (Array Name) := {}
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
      for d in deps do
        rev := rev.insert d ((rev.getD d #[]).push c)
        if !seen.contains d then stack := stack.push d
  -- for each leaf: BFS upward, print edges among `_half` constants (depth ≤ 30)
  for l in leaves do
    IO.println s!"=== {l}"
    let mut q := #[l]
    let mut vis : Std.HashSet Name := {}
    while !q.isEmpty do
      let c := q[0]!
      q := q.extract 1 q.size
      if vis.contains c then continue
      vis := vis.insert c
      let us := (rev.getD c #[]).filter (fun u => !u.isInternal || true)
      let us := us.toList.eraseDups
      IO.println s!"  {c.componentsRev.head!} <- {us.map (fun u => u.componentsRev.head!)}"
      for u in us do
        if !vis.contains u then q := q.push u
