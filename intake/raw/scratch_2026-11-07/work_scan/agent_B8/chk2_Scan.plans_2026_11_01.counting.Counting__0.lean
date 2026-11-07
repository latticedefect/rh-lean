import Scan.plans_2026_11_01.counting.Counting
import Scan.plans_2026_11_01.bet.Bet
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
  chk `RH.Counting.Door2Verbatim.cosTransform_continuous_aux `RH.Bet.D2.cosTransform_continuous_aux
  chk `RH.Counting.Door2Verbatim.autocorr_fourier `RH.Bet.D2.autocorr_fourier_proof
  chk `RH.Counting.Door2Verbatim.autocorr_fourier `RH.Bet.D2.autocorr_fourier
  chk `RH.Counting.Door2Verbatim.primeComb_fourier `RH.Bet.D2.primeComb_fourier
  chk `RH.Counting.Door2Verbatim.autocorr_fourier_proof `RH.Bet.D2.autocorr_fourier_proof
  chk `RH.Counting.Door2Verbatim.autocorr_fourier_proof `RH.Bet.D2.autocorr_fourier
  chk `RH.Counting.Door2Verbatim.integrable_sq_cos `RH.Bet.D2.integrable_sq_cos
  chk `RH.Counting.Door2Verbatim.ft_conv `RH.Bet.D2.ft_conv
  chk `RH.Counting.Door2Verbatim.weilForm_fourier `RH.Bet.D2.weilForm_fourier
  chk `RH.Counting.B.integrableOn_sq_primeSym `RH.Bet.integrableOn_sq_primeSym
