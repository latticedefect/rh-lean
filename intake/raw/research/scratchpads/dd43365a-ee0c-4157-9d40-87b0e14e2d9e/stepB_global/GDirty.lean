import OAI.NumberTheory.DirichletL.Detector.FinalAssembly
import OAI.NumberTheory.DirichletL.Nonvanishing
/-! Which declarations under OpenAI's root carry `globalClosedCorrection` in their statement (theorems) or in their
statement/body (definitions). `sourceCorrection` is exempt (it is read only on Re s = 2). -/
open Lean Meta Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots := [``OAI.SevenEighths.ProbeFinalAssembly.fixed_high_bound, ``OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re]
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
    let ctors : Array Name := match ci with | .inductInfo i => i.ctors.toArray | _ => #[]
    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++ ctors
    for d in deps do
      if (`OAI).isPrefixOf ((privateToUserName? d).getD d) && !seen.contains d then stack := stack.push (d, false)
  let exempt : NameSet := ({} : NameSet).insert ``OAI.SevenEighths.PrincipalSignalComparison.sourceCorrection
  let mut dirty : NameSet := ({} : NameSet).insert ``OAI.SevenEighths.ProbePhysical.globalClosedCorrection
  for c in order do
    if exempt.contains c then continue
    let some ci := env.find? c | continue
    let tyDirty := ci.type.getUsedConstants.any dirty.contains
    match ci with
    | .thmInfo _ => if tyDirty then dirty := dirty.insert c
    | .defnInfo d => if tyDirty || d.value.getUsedConstants.any dirty.contains then dirty := dirty.insert c
    | .inductInfo i => if tyDirty || i.ctors.any dirty.contains then dirty := dirty.insert c
    | .ctorInfo c' => if tyDirty then dirty := dirty.insert c; dirty := dirty.insert c'.induct
    | _ => pure ()
  let modOf (n : Name) : Name := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `none
  for c in order do
    if dirty.contains c then
      let kind := match env.find? c with | some (.thmInfo _) => "thm" | some (.defnInfo _) => "def" | _ => "other"
      IO.println s!"G {modOf c} {c} {kind}"
