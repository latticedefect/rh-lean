import Scan.plans_2026_11_01.riemannroch.RiemannRoch
import Scan.plans_2026_11_01.paths.WeilRiemannRoch
import Theorems.Thm_RH_Window_windowPositivity_of_rh
import Solutions.S_RH_Window_windowPositivity_of_rh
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
  chk `RH.RiemannRochAttack.WeilRR.mk.injEq `RH.Paths.RiemannRoch.WeilRR.mk.injEq
  chk `RH.RiemannRochAttack.rh_of_weilRR `RH.Paths.RiemannRoch.rh_of_weilRR
  chk `RH.RiemannRochAttack.poleMoment_neg `RH.Paths.RiemannRoch.poleMoment_neg
  chk `RH.RiemannRochAttack.WeilRR.mk.sizeOf_spec `RH.Paths.RiemannRoch.WeilRR.mk.sizeOf_spec
  chk `RH.RiemannRochAttack.WeilRR.mk.inj `RH.Paths.RiemannRoch.WeilRR.mk.inj
  chk `RH.RiemannRochAttack.WeilRR.eff_pole `RH.Paths.RiemannRoch.WeilRR.eff_pole
  chk `RH.RiemannRochAttack.WeilRR.rr `RH.Paths.RiemannRoch.WeilRR.rr
  chk `RH.RiemannRochAttack.weilForm_nonneg_of_rh `RH.Window.windowPositivity_of_rh
  chk `RH.RiemannRochAttack.weilForm_nonneg_of_rh `P2MW.S_RH_Window_windowPositivity_of_rh.solution
  chk `RH.RiemannRochAttack.physical_of_weilRR `RH.Paths.RiemannRoch.physical_of_weilRR
  chk `RH.RiemannRochAttack.isWindow_neg `RH.Paths.RiemannRoch.isWindow_neg
