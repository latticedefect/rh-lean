import OAI.NumberTheory.DirichletL.Detector.GramBound
open Lean Meta Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  let base : List Name := [``OAI.SevenEighths.ProbePhysical.lowGaussColumn, ``OAI.SevenEighths.ProbePhysical.lowGramProfile]
  let roots := [``OAI.SevenEighths.ProbeGramCommon.original_source_truncation_bound]
  let mut order : Array Name := #[]
  let mut seen : NameSet := {}
  let mut stack : Array (Name × Bool) := roots.toArray.map (·, false)
  while !stack.isEmpty do
    let (c, done) := stack.back!
    stack := stack.pop
    if done then order := order.push c; continue
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    stack := stack.push (c, true)
    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    for d in deps do
      if (`OAI).isPrefixOf ((privateToUserName? d).getD d) && !seen.contains d then stack := stack.push (d, false)
  let mut dirty : NameSet := base.foldl (·.insert ·) {}
  let mut out : Array Name := #[]
  for c in order do
    let some ci := env.find? c | continue
    if base.contains c then continue
    let ty := ci.type.getUsedConstants.any dirty.contains
    match ci with
    | .thmInfo _ => if ty then dirty := dirty.insert c; out := out.push c
    | .defnInfo d => if ty || d.value.getUsedConstants.any dirty.contains then dirty := dirty.insert c; out := out.push c
    | _ => pure ()
  let modOf (n : Name) : Name := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `none
  let mut mods : NameSet := {}
  for c in out do mods := mods.insert (modOf c)
  IO.println s!"closure {order.size}; time-carrying statements {out.size} in {mods.size} modules"
  for c in out do IO.println s!"  {modOf c} {c}"
