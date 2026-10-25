import OAI.Bridge.PhotonProbeLow
open Lean Meta Elab Command

def usesSorry (ci : ConstantInfo) : Bool :=
  match ci with
  | .thmInfo t => t.value.getUsedConstants.contains ``sorryAx
  | _ => (ci.value?.map (·.getUsedConstants.contains ``sorryAx)).getD false

partial def sorryLeaves (n : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack := #[n]
  let mut out : Array Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => pure ()
    | some ci =>
      if usesSorry ci then out := out.push c
      let exprs := match ci with
        | .thmInfo t => #[t.type, t.value]
        | _ => match ci.value? with | some v => #[ci.type, v] | none => #[ci.type]
      for e in exprs do
        for d in e.getUsedConstants do
          if !seen.contains d then stack := stack.push d
  return out

#eval show CoreM Unit from do
  for n in [``OAI.Bridge.PhotonProbe.photon_high_clause,
            ``OAI.Bridge.PhotonProbeLow.photon_low_iff_signal,
            ``OAI.Bridge.PhotonProbeLow.photon_low_iff_photonSignal,
            ``OAI.Bridge.PhotonProbeLow.primitiveContractAt_of_photonOne,
            ``OAI.Bridge.PhotonProbeLow.photonOne_low_iff_signal_all,
            ``OAI.Bridge.PhotonProbe.photonProbe_decomposition] do
    let leaves ← sorryLeaves n
    IO.println s!"{n}: sorry leaves {leaves}"
