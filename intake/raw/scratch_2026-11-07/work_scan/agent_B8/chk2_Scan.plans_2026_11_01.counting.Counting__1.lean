import Scan.plans_2026_11_01.counting.Counting
import Scan.plans_2026_11_01.doors.door2.Door2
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
  chk `RH.Counting.Door2Verbatim.autocorr_inv `RH.Door2.autocorr_inv
  chk `RH.Counting.Door2Verbatim.cosTransform_continuous_aux `RH.Door2.cosTransform_continuous_aux
  chk `RH.Counting.Door2Verbatim.primeComb_fourier `RH.Door2.primeComb_fourier
  chk `RH.Counting.Door2Verbatim.integrable_sq_cos `RH.Door2.integrable_sq_cos
  chk `RH.Counting.Door2Verbatim.ft_conv `RH.Door2.ft_conv
  chk `RH.Counting.Door2Verbatim.weilForm_fourier `RH.Door2.weilForm_fourier
