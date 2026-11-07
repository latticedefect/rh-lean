import Scan.plans_2026_11_01.doors.door1.Door1
import Scan.plans_2026_11_01.doors.ghost.Ghost
import Theorems.Thm_RH_riemann_hypothesis
import Solutions.S_RH_riemann_hypothesis
import Scan.plans_2026_11_01.doors.door3.Door3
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
  chk `RH.Door1.Aq_lin2 `RH.Ghost.Aq_lin2
  chk `RH.Door1.riemannHypothesis_door1 `RH.riemann_hypothesis
  chk `RH.Door1.riemannHypothesis_door1 `P2MW.S_RH_riemann_hypothesis.solution
  chk `RH.Door1.riemannHypothesis_door1 `RH.Door3.door3_deBruijnNewman
  chk `RH.Door1.isWindow_lin2 `RH.Ghost.isWindow_lin2
  chk `RH.Door1.weilForm_eq_Aq_add `RH.Ghost.weilForm_eq_Aq_add
  chk `RH.Door1.noNegPlane_of_pf `RH.Ghost.noNegPlane_of_pf_weil
