import OAI.Bridge.LowPhotonFinal
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  -- direct check on the two named inputs
  for n in [``OAI.Bridge.LowPhotonTime.photon_time_split, ``OAI.Bridge.LowPhotonFinal.high_band] do
    let ci := (env.find? n).get!
    let v := ci.value? (allowOpaque := true)
    IO.println s!"{n}: value? present = {v.isSome}, uses sorryAx = {v.map (·.getUsedConstants.contains ``sorryAx)}"
  -- closure walk, values with allowOpaque
  let mut seen : NameSet := {}
  let mut stack := #[``OAI.Bridge.LowPhotonFinal.riemannZeta_ne_zero_photon]
  let mut leaves : Array Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => pure ()
    | some ci =>
      let es := #[ci.type] ++ (match ci.value? (allowOpaque := true) with | some v => #[v] | none => #[])
      for e in es do
        let us := e.getUsedConstants
        if us.contains ``sorryAx && !leaves.contains c then leaves := leaves.push c
        for d in us do
          if !seen.contains d then stack := stack.push d
  IO.println s!"closure size {seen.size}; sorry leaves: {leaves}"
