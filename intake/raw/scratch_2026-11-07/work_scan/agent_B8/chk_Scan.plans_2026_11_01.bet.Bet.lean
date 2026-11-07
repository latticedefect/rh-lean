import Scan.plans_2026_11_01.bet.Bet
import Vendor.Nov02.LevyEnergy
import Vendor.Nov01.ConnectWeil
import Scan.plans_2026_11_01.counting.Counting
import Scan.plans_2026_11_01.doors.door2.Door2
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Solutions.S_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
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
  chk `RH.Bet.D2.cosTransform_continuous_aux `RH.Thesis.LevyEnergy.cosTransform_continuous
  chk `RH.Bet.D2.cosTransform_continuous_aux `RH.ConnectWeil.cosTransform_continuous
  chk `RH.Bet.D2.cosTransform_continuous_aux `RH.Counting.Door2Verbatim.cosTransform_continuous_aux
  chk `RH.Bet.D2.cosTransform_continuous_aux `RH.Door2.cosTransform_continuous_aux
  chk `RH.Bet.D2.ft_conv `RH.Counting.Door2Verbatim.ft_conv
  chk `RH.Bet.D2.ft_conv `RH.Door2.ft_conv
  chk `RH.Bet.integrableOn_sq_primeSym `RH.Counting.B.integrableOn_sq_primeSym
  chk `RH.Bet.D2.autocorr_fourier_proof `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real_vendored
  chk `RH.Bet.D2.autocorr_fourier_proof `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real
  chk `RH.Bet.D2.autocorr_fourier_proof `P2MW.S_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real.solution
  chk `RH.Bet.D2.autocorr_fourier_proof `RH.Counting.Door2Verbatim.autocorr_fourier
  chk `RH.Bet.D2.autocorr_fourier_proof `RH.Counting.Door2Verbatim.autocorr_fourier_proof
  chk `RH.Bet.D2.weilForm_fourier `RH.Counting.Door2Verbatim.weilForm_fourier
  chk `RH.Bet.D2.weilForm_fourier `RH.Door2.weilForm_fourier
  chk `RH.Bet.D2.autocorr_inv `RH.Counting.Door2Verbatim.autocorr_inv
  chk `RH.Bet.D2.autocorr_inv `RH.Door2.autocorr_inv
  chk `RH.Bet.isWindow_mono `RH.Door2.isWindow_mono
  chk `RH.Bet.D2.primeComb_fourier `RH.Counting.Door2Verbatim.primeComb_fourier
  chk `RH.Bet.D2.primeComb_fourier `RH.Door2.primeComb_fourier
  chk `RH.Bet.D2.autocorr_fourier `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real_vendored
  chk `RH.Bet.D2.autocorr_fourier `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real
  chk `RH.Bet.D2.autocorr_fourier `P2MW.S_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real.solution
  chk `RH.Bet.D2.autocorr_fourier `RH.Counting.Door2Verbatim.autocorr_fourier
  chk `RH.Bet.D2.autocorr_fourier `RH.Counting.Door2Verbatim.autocorr_fourier_proof
  chk `RH.Bet.D2.integrable_sq_cos `RH.Counting.Door2Verbatim.integrable_sq_cos
  chk `RH.Bet.D2.integrable_sq_cos `RH.Door2.integrable_sq_cos
