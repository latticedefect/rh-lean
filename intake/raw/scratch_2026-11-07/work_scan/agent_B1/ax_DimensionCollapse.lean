import Lean
import Scan.plans_2026_11_05.dimension_collapse.DimensionCollapse
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Scan.plans_2026_11_05.dimension_collapse.DimensionCollapse | throwError "no module"
  let mut out : Array String := #[]
  for (nm, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? nm == some idx && !nm.isInternal then
      let kind := match ci with
        | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "AXIOM" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
      let axs ← liftCoreM (collectAxioms nm)
      out := out.push s!"{nm}\t{kind}\t{axs.toList.map toString}"
  for l in out.qsort (· < ·) do
    logInfo l
