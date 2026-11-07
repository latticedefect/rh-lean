import Scan.plans_2026_11_01.doors.door3.Door3
import Scan.plans_2026_11_01.doors.door3.B_scratch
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
  chk `RH.Door3.H_differentiable' `H_differentiable'
  chk `RH.Door3.Fi_bound `Fi_bound
  chk `RH.Door3.Phi_measurable `Phi_measurable
  chk `RH.Door3.Fi_meas `Fi_meas
  chk `RH.Door3.H_jointContinuous' `H_jointContinuous'
  chk `RH.Door3.poly_le_exp_two_mul `poly_le_exp_two_mul
  chk `RH.Door3.Fi'_bound `Fi'_bound
  chk `RH.Door3.norm_sin_le_exp `norm_sin_le_exp
  chk `RH.Door3.integrableOn_gauss_dexp `integrableOn_gauss_dexp
  chk `RH.Door3.Phi_bound `Phi_bound
  chk `RH.Door3.norm_cos_le_exp `norm_cos_le_exp
