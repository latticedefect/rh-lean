import Scan.plans_2026_11_01.paths.SpecZCohomology
import Vendor.Nov02.HodgeRealisation
import Scan.plans_2026_11_03.stitches.Stitches
open Lean Meta
set_option maxHeartbeats 400000

def chk (a b : Name) : MetaM Unit := do
  let env ← getEnv
  match env.find? a, env.find? b with
  | some ca, some cb =>
    try
      let ta ← instantiateTypeLevelParams ca.toConstantVal (← mkFreshLevelMVars ca.levelParams.length)
      let tb ← instantiateTypeLevelParams cb.toConstantVal (← mkFreshLevelMVars cb.levelParams.length)
      let r ← withDefault (isDefEq ta tb)
      IO.println s!"CHK\t{a}\t{b}\t{if r then "DEFEQ" else "NO"}"
    catch e => IO.println s!"CHK\t{a}\t{b}\tERR {(← e.toMessageData.toString).take 80}"
  | none, _ => IO.println s!"CHK\t{a}\t{b}\tNOA"
  | _, none => IO.println s!"CHK\t{a}\t{b}\tNOB"

run_meta do
  chk `RH.Paths.SpecZ.SpecZCohomology.mk.sizeOf_spec `RH.HodgeRealisation.SpecZCohomology.mk.sizeOf_spec
  chk `RH.Paths.SpecZ.SpecZCohomology.mk.sizeOf_spec `RH.Plans.Stitches.SpecZCohomology.mk.sizeOf_spec
  chk `RH.Paths.SpecZ.SpecZCohomology.mk.injEq `RH.HodgeRealisation.SpecZCohomology.mk.injEq
  chk `RH.Paths.SpecZ.SpecZCohomology.mk.injEq `RH.Plans.Stitches.SpecZCohomology.mk.injEq
  chk `RH.Paths.SpecZ.SpecZCohomology.mk.inj `RH.HodgeRealisation.SpecZCohomology.mk.inj
  chk `RH.Paths.SpecZ.SpecZCohomology.mk.inj `RH.Plans.Stitches.SpecZCohomology.mk.inj
  chk `RH.Paths.SpecZ.SpecZCohomology.weil_eq_norm `RH.HodgeRealisation.SpecZCohomology.weil_eq_norm
  chk `RH.Paths.SpecZ.SpecZCohomology.weil_eq_norm `RH.Plans.Stitches.SpecZCohomology.weil_eq_norm
