import Lean
import Scan.plans_2026_10_31.sonnet_grind.FourthMoment
open Lean Elab Command Meta
run_meta do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Scan.plans_2026_10_31.sonnet_grind.FourthMoment | throwError "no mod"
  for (n, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx then
      if n.isInternal || n.isImplementationDetail then continue
      match ci with
      | .thmInfo _ | .defnInfo _ | .axiomInfo _ | .opaqueInfo _ =>
        let s := n.toString
        if (s.splitOn ".eq_").length > 1 then continue
        let axs ← collectAxioms n
        let bad := axs.filter fun a => !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
        let kind := match ci with | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM" | _ => "opaque"
        IO.println s!"AX\tplans_2026_10_31.sonnet_grind.FourthMoment\t{n}\t{kind}\t{bad.toList}"
      | _ => pure ()
