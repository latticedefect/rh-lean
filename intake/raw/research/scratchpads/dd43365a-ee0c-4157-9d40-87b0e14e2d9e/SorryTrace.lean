import OAI.Bridge.LowPhotonFinal
open Lean Meta Elab Command

/-- Constants in the dependency closure of `n` whose own value or type mentions `sorryAx` directly. -/
partial def sorryLeaves (n : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack := #[n]
  let mut out := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => pure ()
    | some ci =>
      let exprs := match ci.value? with | some v => #[ci.type, v] | none => #[ci.type]
      let mut direct := false
      for e in exprs do
        if e.getUsedConstants.contains ``sorryAx then direct := true
        for d in e.getUsedConstants do
          if !seen.contains d then stack := stack.push d
      if direct then out := out.push c
  return out

#eval show CoreM Unit from do
  let leaves ← sorryLeaves ``OAI.Bridge.LowPhotonFinal.riemannZeta_ne_zero_photon
  IO.println s!"sorry leaves in the closure of riemannZeta_ne_zero_photon: {leaves}"
