import Scan.plans_2026_11_01.doors.hzero.HZero
import Vendor.Nov01.Polya
import Scan.plans_2026_11_01.doors.door3.B_scratch
import Scan.plans_2026_11_01.doors.door3.Door3
import Solutions.S_RH_Thesis_Polya_HZero_polya_even
import Theorems.Thm_RH_Thesis_Polya_HZero_polya_even
import Theorems.Thm_RH_Thesis_Polya_H_zero
import Solutions.S_RH_Thesis_Polya_H_zero
import Theorems.Thm_RH_Thesis_Polya_H_differentiable
import Solutions.S_RH_Thesis_Polya_H_differentiable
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
  chk `RH.Door3.HZero.hasDerivAt_psiRHS1 `RH.Thesis.Polya.HZero.hasDerivAt_psiRHS1
  chk `RH.Door3.HZero.mellin_polyaB_eq `RH.Thesis.Polya.HZero.mellin_polyaB_eq
  chk `RH.Door3.H_differentiable' `RH.Thesis.Polya.H_differentiable'
  chk `RH.Door3.H_differentiable' `H_differentiable'
  chk `RH.Door3.H_differentiable' `RH.Door3.H_differentiable'
  chk `RH.Door3.HZero.mellinWindow_phi_eq_half_xi_ge1 `RH.Thesis.Polya.HZero.mellinWindow_phi_eq_half_xi_ge1
  chk `RH.Door3.Fi_bound `RH.Thesis.Polya.Fi_bound
  chk `RH.Door3.Fi_bound `Fi_bound
  chk `RH.Door3.Fi_bound `RH.Door3.Fi_bound
  chk `RH.Door3.Phi_measurable `RH.Thesis.Polya.Phi_measurable
  chk `RH.Door3.Phi_measurable `Phi_measurable
  chk `RH.Door3.Phi_measurable `RH.Door3.Phi_measurable
  chk `RH.Door3.HZero.psiInv1_deriv_eq `RH.Thesis.Polya.HZero.psiInv1_deriv_eq
  chk `RH.Door3.Fi_meas `RH.Thesis.Polya.Fi_meas
  chk `RH.Door3.Fi_meas `Fi_meas
  chk `RH.Door3.Fi_meas `RH.Door3.Fi_meas
  chk `RH.Door3.HZero.phiLog_eq_combination `RH.Thesis.Polya.HZero.phiLog_eq_combination
  chk `RH.Door3.HZero.psiInv1_eq `RH.Thesis.Polya.HZero.psiInv1_eq
  chk `RH.Door3.HZero.mellinConvergent_polyaB `RH.Thesis.Polya.HZero.mellinConvergent_polyaB
  chk `RH.Door3.HZero.H_zero_of_im_lt `RH.Thesis.Polya.HZero.H_zero_of_im_lt
  chk `RH.Door3.HZero.polya_even `P2MW.S_RH_Thesis_Polya_HZero_polya_even.solution
  chk `RH.Door3.HZero.polya_even `RH.Thesis.Polya.HZero.polya_even
  chk `RH.Door3.HZero.polya_even `RH.Thesis.Polya.HZero.polya_even_vendored
  chk `RH.Door3.H_zero `RH.Thesis.Polya.H_zero
  chk `RH.Door3.H_zero `P2MW.S_RH_Thesis_Polya_H_zero.solution
  chk `RH.Door3.H_zero `RH.Thesis.Polya.H_zero_vendored
  chk `RH.Door3.H_zero `RH.Door3.H_zero
  chk `RH.Door3.HZero.hasDerivAt_psiInv1 `RH.Thesis.Polya.HZero.hasDerivAt_psiInv1
  chk `RH.Door3.HZero.hasDerivAt_psiD1 `RH.Thesis.Polya.HZero.hasDerivAt_psiD1
  chk `RH.Door3.HZero.mellinConvergent_polyaA `RH.Thesis.Polya.HZero.mellinConvergent_polyaA
  chk `RH.Door3.HZero.mellin_polyaA_eq `RH.Thesis.Polya.HZero.mellin_polyaA_eq
  chk `RH.Door3.HZero.phi_eq_psiD `RH.Thesis.Polya.HZero.phi_eq_psiD
  chk `RH.Door3.poly_le_exp_two_mul `RH.Thesis.Polya.poly_le_exp_two_mul
  chk `RH.Door3.poly_le_exp_two_mul `poly_le_exp_two_mul
  chk `RH.Door3.poly_le_exp_two_mul `RH.Door3.poly_le_exp_two_mul
  chk `RH.Door3.Fi'_bound `RH.Thesis.Polya.Fi'_bound
  chk `RH.Door3.Fi'_bound `Fi'_bound
  chk `RH.Door3.Fi'_bound `RH.Door3.Fi'_bound
  chk `RH.Door3.HZero.integral_Phi_exp_split `RH.Thesis.Polya.HZero.integral_Phi_exp_split
  chk `RH.Door3.HZero.mellinWindow_eq_mellin `RH.Thesis.Polya.HZero.mellinWindow_eq_mellin
  chk `RH.Door3.H_differentiable `RH.Thesis.Polya.H_differentiable
  chk `RH.Door3.H_differentiable `RH.Thesis.Polya.H_differentiable_vendored
  chk `RH.Door3.H_differentiable `P2MW.S_RH_Thesis_Polya_H_differentiable.solution
  chk `RH.Door3.H_differentiable `RH.Door3.H_differentiable
  chk `RH.Door3.HZero.hasDerivAt_psiRHS `RH.Thesis.Polya.HZero.hasDerivAt_psiRHS
  chk `RH.Door3.HZero.H_zero_eq_half_integral `RH.Thesis.Polya.HZero.H_zero_eq_half_integral
  chk `RH.Door3.norm_sin_le_exp `RH.Thesis.Polya.norm_sin_le_exp
  chk `RH.Door3.norm_sin_le_exp `norm_sin_le_exp
  chk `RH.Door3.norm_sin_le_exp `RH.Door3.norm_sin_le_exp
  chk `RH.Door3.HZero.hasDerivAt_psi `RH.Thesis.Polya.HZero.hasDerivAt_psi
  chk `RH.Door3.integrableOn_gauss_dexp `RH.Thesis.Polya.integrableOn_gauss_dexp
  chk `RH.Door3.integrableOn_gauss_dexp `integrableOn_gauss_dexp
  chk `RH.Door3.integrableOn_gauss_dexp `RH.Door3.integrableOn_gauss_dexp
  chk `RH.Door3.HZero.mellin_phiLog_eq_combination `RH.Thesis.Polya.HZero.mellin_phiLog_eq_combination
  chk `RH.Door3.HZero.psi_S_transform `RH.Thesis.Polya.HZero.psi_S_transform
  chk `RH.Door3.HZero.integrableOn_Phi_exp `RH.Thesis.Polya.HZero.integrableOn_Phi_exp
  chk `RH.Door3.HZero.hasDerivAt_psi_inv `RH.Thesis.Polya.HZero.hasDerivAt_psi_inv
  chk `RH.Door3.Phi_bound `RH.Thesis.Polya.Phi_bound
  chk `RH.Door3.Phi_bound `Phi_bound
  chk `RH.Door3.Phi_bound `RH.Door3.Phi_bound
  chk `RH.Door3.norm_cos_le_exp `RH.Thesis.Polya.norm_cos_le_exp
  chk `RH.Door3.norm_cos_le_exp `norm_cos_le_exp
  chk `RH.Door3.norm_cos_le_exp `RH.Door3.norm_cos_le_exp
  chk `RH.Door3.HZero.jacobiTheta_I_mul_eq `RH.Thesis.Polya.HZero.jacobiTheta_I_mul_eq
