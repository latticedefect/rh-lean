import Scan.plans_2026_11_01.counting.Counting
import Scan.plans_2026_11_01.bet.Bet
import Scan.plans_2026_11_01.doors.door2.Door2
import Vendor.Nov02.LevyEnergy
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Solutions.S_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Vendor.Nov02.ArchEnclosure
import Vendor.P2M.Sol.S_Zeta23_digamma_conj
import Vendor.P2M.Theorems.Thm_Zeta23_digamma_conj
import Vendor.P2M.Sol.S_ConnesGreen_gammaBracket_le_of_abs_le
import Scan.plans_2026_11_03.attack_thermal.ArchSplit
import Scan.plans_2026_11_03.horn_v2.HornWick
import Scan.plans_2026_11_05.line_count.LineCount
import Scan.plans_2026_11_05.line_count.Tie
import Theorems.Thm_RH_ArchEnclosure_continuous_archKernel
import Solutions.S_RH_ArchEnclosure_continuous_archKernel
import Scan.plans_2026_10_31.sonnet_grind.ArchFacts
import Scan.plans_2026_10_31.sonnet_grind.FourthMoment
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
  chk `RH.Counting.Door2Verbatim.autocorr_inv `RH.Bet.D2.autocorr_inv
  chk `RH.Counting.Door2Verbatim.autocorr_inv `RH.Door2.autocorr_inv
  chk `RH.Counting.Door2Verbatim.cosTransform_continuous_aux `RH.Thesis.LevyEnergy.cosTransform_continuous
  chk `RH.Counting.Door2Verbatim.cosTransform_continuous_aux `RH.ConnectWeil.cosTransform_continuous
  chk `RH.Counting.Door2Verbatim.cosTransform_continuous_aux `RH.Bet.D2.cosTransform_continuous_aux
  chk `RH.Counting.Door2Verbatim.cosTransform_continuous_aux `RH.Door2.cosTransform_continuous_aux
  chk `RH.Counting.Door2Verbatim.autocorr_fourier `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real_vendored
  chk `RH.Counting.Door2Verbatim.autocorr_fourier `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real
  chk `RH.Counting.Door2Verbatim.autocorr_fourier `P2MW.S_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real.solution
  chk `RH.Counting.Door2Verbatim.autocorr_fourier `RH.Bet.D2.autocorr_fourier_proof
  chk `RH.Counting.Door2Verbatim.autocorr_fourier `RH.Bet.D2.autocorr_fourier
  chk `RH.Counting.A.sinh_add_pi_I `Complex.sinh_add_pi_mul_I
  chk `RH.Counting.B.continuousOn_digamma_re_pos `RH.ArchEnclosure.continuousOn_digamma_re_pos
  chk `RH.Counting.Door2Verbatim.primeComb_fourier `RH.Bet.D2.primeComb_fourier
  chk `RH.Counting.Door2Verbatim.primeComb_fourier `RH.Door2.primeComb_fourier
  chk `RH.Counting.B.digamma_conj `P2MW.S_Zeta23_digamma_conj.solution
  chk `RH.Counting.B.digamma_conj `Zeta23.digamma_conj
  chk `RH.Counting.B.digamma_conj `P2MW.S_ConnesGreen_gammaBracket_le_of_abs_le.digamma_conj
  chk `RH.Counting.B.digamma_conj `AttackThermal.digamma_conj
  chk `RH.Counting.B.digamma_conj `RH.Plans.HornWick.Arch.digamma_conj
  chk `RH.Counting.Door2Verbatim.autocorr_fourier_proof `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real_vendored
  chk `RH.Counting.Door2Verbatim.autocorr_fourier_proof `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real
  chk `RH.Counting.Door2Verbatim.autocorr_fourier_proof `P2MW.S_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real.solution
  chk `RH.Counting.Door2Verbatim.autocorr_fourier_proof `RH.Bet.D2.autocorr_fourier_proof
  chk `RH.Counting.Door2Verbatim.autocorr_fourier_proof `RH.Bet.D2.autocorr_fourier
  chk `RH.Counting.D.N₀_le_N `RH.LineCount.N₀_le_N
  chk `RH.Counting.D.N₀_le_N `RH.LineCount.N₀_le_N
  chk `RH.Counting.Door2Verbatim.integrable_sq_cos `RH.Bet.D2.integrable_sq_cos
  chk `RH.Counting.Door2Verbatim.integrable_sq_cos `RH.Door2.integrable_sq_cos
  chk `RH.Counting.B.continuous_archKernel `RH.ArchEnclosure.continuous_archKernel
  chk `RH.Counting.B.continuous_archKernel `RH.ArchEnclosure.continuous_archKernel_vendored
  chk `RH.Counting.B.continuous_archKernel `P2MW.S_RH_ArchEnclosure_continuous_archKernel.solution
  chk `RH.Counting.B.continuous_archKernel `RH.Thesis.SonnetGrind.archKernel_continuous
  chk `RH.Counting.B.continuous_archKernel `RH.Thesis.SonnetGrind.archKernel_continuous
  chk `RH.Counting.B.continuous_digamma_line `RH.ArchEnclosure.continuous_digamma_line
  chk `RH.Counting.Door2Verbatim.ft_conv `RH.Bet.D2.ft_conv
  chk `RH.Counting.Door2Verbatim.ft_conv `RH.Door2.ft_conv
  chk `RH.Counting.Door2Verbatim.weilForm_fourier `RH.Bet.D2.weilForm_fourier
  chk `RH.Counting.Door2Verbatim.weilForm_fourier `RH.Door2.weilForm_fourier
  chk `RH.Counting.B.integrableOn_sq_primeSym `RH.Bet.integrableOn_sq_primeSym
  chk `RH.Counting.A.cosh_add_pi_I `Complex.cosh_add_pi_mul_I
