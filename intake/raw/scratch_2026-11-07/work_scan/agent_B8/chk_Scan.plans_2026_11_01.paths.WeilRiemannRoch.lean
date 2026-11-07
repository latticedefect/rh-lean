import Scan.plans_2026_11_01.paths.WeilRiemannRoch
import Scan.plans_2026_11_01.riemannroch.RiemannRoch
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
  chk `RH.Paths.RiemannRoch.poleMoment_neg `RH.RiemannRochAttack.poleMoment_neg
  chk `RH.Paths.RiemannRoch.WeilRR.rr `RH.RiemannRochAttack.WeilRR.rr
  chk `RH.Paths.RiemannRoch.rh_of_weilRR `RH.RiemannRochAttack.rh_of_weilRR
  chk `RH.Paths.RiemannRoch.isWindow_neg `RH.RiemannRochAttack.isWindow_neg
  chk `RH.Paths.RiemannRoch.physical_of_weilRR `RH.RiemannRochAttack.physical_of_weilRR
  chk `RH.Paths.RiemannRoch.WeilRR.eff_pole `RH.RiemannRochAttack.WeilRR.eff_pole
  chk `RH.Paths.RiemannRoch.WeilRR.mk.inj `RH.RiemannRochAttack.WeilRR.mk.inj
  chk `RH.Paths.RiemannRoch.WeilRR.mk.injEq `RH.RiemannRochAttack.WeilRR.mk.injEq
  chk `RH.Paths.RiemannRoch.WeilRR.mk.sizeOf_spec `RH.RiemannRochAttack.WeilRR.mk.sizeOf_spec
