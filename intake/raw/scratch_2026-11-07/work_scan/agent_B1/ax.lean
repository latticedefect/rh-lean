import Lean
import Scan.plans_2026_11_01.connect_groups.BrandtCharpoly
open Lean Elab Command Meta
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Scan.plans_2026_11_01.connect_groups.BrandtCharpoly | throwError "no"
  let mut n := 0
  for (nm, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? nm == some idx then
      n := n + 1
  logInfo m!"{n}"
