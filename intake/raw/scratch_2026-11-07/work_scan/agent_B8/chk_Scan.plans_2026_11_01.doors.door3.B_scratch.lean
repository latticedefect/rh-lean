import Scan.plans_2026_11_01.doors.door3.B_scratch
import Vendor.Nov01.Polya
import Scan.plans_2026_11_01.doors.door3.Door3
import Scan.plans_2026_11_01.doors.hzero.HZero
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
  chk `Fi_bound `RH.Thesis.Polya.Fi_bound
  chk `Fi_bound `RH.Door3.Fi_bound
  chk `Fi_bound `RH.Door3.Fi_bound
  chk `Phi_bound `RH.Thesis.Polya.Phi_bound
  chk `Phi_bound `RH.Door3.Phi_bound
  chk `Phi_bound `RH.Door3.Phi_bound
  chk `norm_sin_le_exp `RH.Thesis.Polya.norm_sin_le_exp
  chk `norm_sin_le_exp `RH.Door3.norm_sin_le_exp
  chk `norm_sin_le_exp `RH.Door3.norm_sin_le_exp
  chk `H_differentiable' `RH.Thesis.Polya.H_differentiable'
  chk `H_differentiable' `RH.Door3.H_differentiable'
  chk `H_differentiable' `RH.Door3.H_differentiable'
  chk `norm_cos_le_exp `RH.Thesis.Polya.norm_cos_le_exp
  chk `norm_cos_le_exp `RH.Door3.norm_cos_le_exp
  chk `norm_cos_le_exp `RH.Door3.norm_cos_le_exp
  chk `Phi_measurable `RH.Thesis.Polya.Phi_measurable
  chk `Phi_measurable `RH.Door3.Phi_measurable
  chk `Phi_measurable `RH.Door3.Phi_measurable
  chk `H_jointContinuous' `RH.Thesis.Polya.H_jointContinuous'
  chk `H_jointContinuous' `RH.Door3.H_jointContinuous'
  chk `Fi'_bound `RH.Thesis.Polya.Fi'_bound
  chk `Fi'_bound `RH.Door3.Fi'_bound
  chk `Fi'_bound `RH.Door3.Fi'_bound
  chk `Fi_meas `RH.Thesis.Polya.Fi_meas
  chk `Fi_meas `RH.Door3.Fi_meas
  chk `Fi_meas `RH.Door3.Fi_meas
  chk `integrableOn_gauss_dexp `RH.Thesis.Polya.integrableOn_gauss_dexp
  chk `integrableOn_gauss_dexp `RH.Door3.integrableOn_gauss_dexp
  chk `integrableOn_gauss_dexp `RH.Door3.integrableOn_gauss_dexp
  chk `poly_le_exp_two_mul `RH.Thesis.Polya.poly_le_exp_two_mul
  chk `poly_le_exp_two_mul `RH.Door3.poly_le_exp_two_mul
  chk `poly_le_exp_two_mul `RH.Door3.poly_le_exp_two_mul
