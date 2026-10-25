import OAI.Bridge.PhotonProbeLow
open Lean Meta Elab Command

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
  for n in [``OAI.Bridge.PhotonProbe.photon_high_clause,
            ``OAI.Bridge.PhotonProbeLow.photon_low_iff_signal,
            ``OAI.Bridge.PhotonProbeLow.photon_low_iff_photonSignal,
            ``OAI.Bridge.PhotonProbeLow.primitiveContractAt_of_photonOne,
            ``OAI.Bridge.PhotonProbeLow.photonOne_low_iff_signal_all,
            ``OAI.Bridge.PhotonProbe.photonProbe_decomposition] do
    let leaves ← sorryLeaves n
    IO.println s!"{n}: {leaves}"
