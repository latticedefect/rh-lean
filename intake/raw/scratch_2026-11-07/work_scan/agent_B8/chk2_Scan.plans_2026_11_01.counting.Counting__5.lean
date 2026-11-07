import Scan.plans_2026_11_01.counting.Counting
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
  chk `RH.Counting.Door2Verbatim.autocorr_fourier `P2MW.S_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real.solution
  chk `RH.Counting.Door2Verbatim.autocorr_fourier_proof `P2MW.S_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real.solution
