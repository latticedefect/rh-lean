import Scan.plans_2026_11_01.doors.door3.Door3
import Scan.plans_2026_11_01.connect_leeyang.RealZeroDoor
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
  chk `RH.Door3.toT_continuous `RH.ConnectLeeYang.toT_continuous
  chk `RH.Door3.affine_inverse `RH.ConnectLeeYang.affine_inverse
  chk `RH.Door3.realZeros_of_leeYang `RH.ConnectLeeYang.realZeros_of_leeYang
  chk `RH.Door3.xi_eq_zero_of_zeta_zero `RH.ConnectLeeYang.xi_eq_zero_of_zeta_zero
  chk `RH.Door3.xi_two_ne_zero `RH.ConnectLeeYang.xi_two_ne_zero
  chk `RH.Door3.zeros_on_circle `RH.ConnectLeeYang.zeros_on_circle
  chk `RH.Door3.xiLine_toT `RH.ConnectLeeYang.xiLine_toT
  chk `RH.Door3.toT_im `RH.ConnectLeeYang.toT_im
  chk `RH.Door3.rh_of_realRooted_approximants `RH.ConnectLeeYang.rh_of_realRooted_approximants
  chk `RH.Door3.rh_of_leeYang_approximants `RH.ConnectLeeYang.rh_of_leeYang_approximants
