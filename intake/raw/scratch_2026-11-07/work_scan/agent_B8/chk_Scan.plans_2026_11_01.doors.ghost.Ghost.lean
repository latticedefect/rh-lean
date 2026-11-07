import Scan.plans_2026_11_01.doors.ghost.Ghost
import Scan.plans_2026_11_01.doors.door1.Door1
import Solutions.S_RH_GhostDigamma_negExists_level
import Theorems.Thm_RH_GhostDigamma_negExists_level
import Vendor.Nov02.GhostDigamma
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
  chk `RH.Ghost.Aq_lin2 `RH.Door1.Aq_lin2
  chk `RH.Ghost.noNegPlane_of_pf_weil `RH.Door1.noNegPlane_of_pf
  chk `RH.Ghost.weilForm_eq_Aq_add `RH.Door1.weilForm_eq_Aq_add
  chk `RH.Ghost.negExists_level `P2MW.S_RH_GhostDigamma_negExists_level.solution
  chk `RH.Ghost.negExists_level `RH.GhostDigamma.negExists_level
  chk `RH.Ghost.negExists_level `RH.GhostDigamma.negExists_level_vendored
  chk `RH.Ghost.isWindow_lin2 `RH.Door1.isWindow_lin2
