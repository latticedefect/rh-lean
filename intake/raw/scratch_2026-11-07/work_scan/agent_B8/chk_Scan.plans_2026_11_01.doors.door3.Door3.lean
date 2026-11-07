import Scan.plans_2026_11_01.doors.door3.Door3
import Theorems.Thm_RH_riemann_hypothesis
import Solutions.S_RH_riemann_hypothesis
import Scan.plans_2026_11_01.doors.door1.Door1
import Vendor.Nov01.Polya
import Scan.plans_2026_11_01.doors.door3.B_scratch
import Scan.plans_2026_11_01.doors.hzero.HZero
import Scan.plans_2026_11_01.connect_leeyang.RealZeroDoor
import Theorems.Thm_RH_Thesis_Polya_tendstoLocallyUniformly_H
import Solutions.S_RH_Thesis_Polya_tendstoLocallyUniformly_H
import Scan.plans_2026_11_01.connect_leeyang.XiHub
import Theorems.Thm_RH_Thesis_Polya_H_jointContinuous
import Solutions.S_RH_Thesis_Polya_H_jointContinuous
import Vendor.Nov01.Hadamard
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
  chk `RH.Door3.door3_deBruijnNewman `RH.riemann_hypothesis
  chk `RH.Door3.door3_deBruijnNewman `P2MW.S_RH_riemann_hypothesis.solution
  chk `RH.Door3.door3_deBruijnNewman `RH.Door1.riemannHypothesis_door1
  chk `RH.Door3.H_differentiable' `RH.Thesis.Polya.H_differentiable'
  chk `RH.Door3.H_differentiable' `H_differentiable'
  chk `RH.Door3.H_differentiable' `RH.Door3.H_differentiable'
  chk `RH.Door3.Fi_bound `RH.Thesis.Polya.Fi_bound
  chk `RH.Door3.Fi_bound `Fi_bound
  chk `RH.Door3.Fi_bound `RH.Door3.Fi_bound
  chk `RH.Door3.toT_continuous `RH.Thesis.Polya.toT_continuous
  chk `RH.Door3.toT_continuous `RH.ConnectLeeYang.toT_continuous
  chk `RH.Door3.tendstoLocallyUniformly_H `RH.Thesis.Polya.tendstoLocallyUniformly_H_vendored
  chk `RH.Door3.tendstoLocallyUniformly_H `RH.Thesis.Polya.tendstoLocallyUniformly_H
  chk `RH.Door3.tendstoLocallyUniformly_H `P2MW.S_RH_Thesis_Polya_tendstoLocallyUniformly_H.solution
  chk `RH.Door3.Phi_measurable `RH.Thesis.Polya.Phi_measurable
  chk `RH.Door3.Phi_measurable `Phi_measurable
  chk `RH.Door3.Phi_measurable `RH.Door3.Phi_measurable
  chk `RH.Door3.Fi_meas `RH.Thesis.Polya.Fi_meas
  chk `RH.Door3.Fi_meas `Fi_meas
  chk `RH.Door3.Fi_meas `RH.Door3.Fi_meas
  chk `RH.Door3.H_jointContinuous' `RH.Thesis.Polya.H_jointContinuous'
  chk `RH.Door3.H_jointContinuous' `H_jointContinuous'
  chk `RH.Door3.affine_inverse `RH.Thesis.Polya.affine_inverse
  chk `RH.Door3.affine_inverse `RH.ConnectLeeYang.affine_inverse
  chk `RH.Door3.realZeros_of_leeYang `RH.ConnectLeeYang.realZeros_of_leeYang
  chk `RH.Door3.xi_eq_zero_of_zeta_zero `RH.Thesis.Polya.xi_eq_zero_of_zeta_zero
  chk `RH.Door3.xi_eq_zero_of_zeta_zero `RH.ConnectLeeYang.xi_eq_zero_of_zeta_zero
  chk `RH.Door3.xi_eq_zero_of_zeta_zero `RH.ConnectLeeYang.xi_eq_zero_of_zeta_zero
  chk `RH.Door3.H_jointContinuous `RH.Thesis.Polya.H_jointContinuous
  chk `RH.Door3.H_jointContinuous `RH.Thesis.Polya.H_jointContinuous_vendored
  chk `RH.Door3.H_jointContinuous `P2MW.S_RH_Thesis_Polya_H_jointContinuous.solution
  chk `RH.Door3.xi_two_ne_zero `RH.Thesis.Polya.xi_two_ne_zero
  chk `RH.Door3.xi_two_ne_zero `RH.Thesis.Xi.xi_two_ne_zero
  chk `RH.Door3.xi_two_ne_zero `RH.ConnectLeeYang.xi_two_ne_zero
  chk `RH.Door3.xi_two_ne_zero `RH.ConnectLeeYang.xi_two_ne_zero
  chk `RH.Door3.H_zero `RH.Thesis.Polya.H_zero
  chk `RH.Door3.H_zero `P2MW.S_RH_Thesis_Polya_H_zero.solution
  chk `RH.Door3.H_zero `RH.Thesis.Polya.H_zero_vendored
  chk `RH.Door3.H_zero `RH.Door3.H_zero
  chk `RH.Door3.zeros_on_circle `RH.ConnectLeeYang.zeros_on_circle
  chk `RH.Door3.poly_le_exp_two_mul `RH.Thesis.Polya.poly_le_exp_two_mul
  chk `RH.Door3.poly_le_exp_two_mul `poly_le_exp_two_mul
  chk `RH.Door3.poly_le_exp_two_mul `RH.Door3.poly_le_exp_two_mul
  chk `RH.Door3.Fi'_bound `RH.Thesis.Polya.Fi'_bound
  chk `RH.Door3.Fi'_bound `Fi'_bound
  chk `RH.Door3.Fi'_bound `RH.Door3.Fi'_bound
  chk `RH.Door3.rh_of_realRooted_approximants_smul `RH.Thesis.Polya.rh_of_realRooted_approximants_smul
  chk `RH.Door3.H_differentiable `RH.Thesis.Polya.H_differentiable
  chk `RH.Door3.H_differentiable `RH.Thesis.Polya.H_differentiable_vendored
  chk `RH.Door3.H_differentiable `P2MW.S_RH_Thesis_Polya_H_differentiable.solution
  chk `RH.Door3.H_differentiable `RH.Door3.H_differentiable
  chk `RH.Door3.xiLine_toT `RH.Thesis.Polya.xiLine_toT
  chk `RH.Door3.xiLine_toT `RH.ConnectLeeYang.xiLine_toT
  chk `RH.Door3.norm_sin_le_exp `RH.Thesis.Polya.norm_sin_le_exp
  chk `RH.Door3.norm_sin_le_exp `norm_sin_le_exp
  chk `RH.Door3.norm_sin_le_exp `RH.Door3.norm_sin_le_exp
  chk `RH.Door3.toT_im `RH.Thesis.Polya.toT_im
  chk `RH.Door3.toT_im `RH.ConnectLeeYang.toT_im
  chk `RH.Door3.integrableOn_gauss_dexp `RH.Thesis.Polya.integrableOn_gauss_dexp
  chk `RH.Door3.integrableOn_gauss_dexp `integrableOn_gauss_dexp
  chk `RH.Door3.integrableOn_gauss_dexp `RH.Door3.integrableOn_gauss_dexp
  chk `RH.Door3.rh_of_realRooted_approximants `RH.Thesis.Polya.rh_of_realRooted_approximants
  chk `RH.Door3.rh_of_realRooted_approximants `RH.ConnectLeeYang.rh_of_realRooted_approximants
  chk `RH.Door3.Phi_bound `RH.Thesis.Polya.Phi_bound
  chk `RH.Door3.Phi_bound `Phi_bound
  chk `RH.Door3.Phi_bound `RH.Door3.Phi_bound
  chk `RH.Door3.rh_of_realRooted_times `RH.Thesis.Polya.rh_of_realRooted_times
  chk `RH.Door3.norm_cos_le_exp `RH.Thesis.Polya.norm_cos_le_exp
  chk `RH.Door3.norm_cos_le_exp `norm_cos_le_exp
  chk `RH.Door3.norm_cos_le_exp `RH.Door3.norm_cos_le_exp
  chk `RH.Door3.rh_of_leeYang_approximants `RH.ConnectLeeYang.rh_of_leeYang_approximants
