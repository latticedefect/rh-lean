import Solutions
import Theorems
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo : List Name := [`RH.riemann_hypothesis]
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    todo := (ci.type.getUsedConstants ++ (match ci with | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants | .opaqueInfo d => d.value.getUsedConstants | _ => #[])).toList ++ todo
  for o in [`RH.zeta_ne_zero_of_half_lt_re, `RH.Stitch.TransferStep.widen_core, `RH.Golden.goldenRH,
            `RH.PhotonRenorm.riemannHypothesis_of_renormalized, `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels,
            `RH.Thesis.CC.Skel.sonin_trace_identity, `RH.Thesis.CC.Skel.eps_form_bound] do
    IO.println s!"{o}: reached={seen.contains o}"
  let some w := env.find? `RH.Stitch.TransferStep.widen_core | IO.println "missing"
  IO.println s!"widen_core value consts: {(match w with | .thmInfo t => t.value.getUsedConstants | _ => #[])}"
