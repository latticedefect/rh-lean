import Theorems.Thm_RH_Stitch_TransferStep_widen_core_ge_three
open Lean Meta
run_meta do
  let env ← getEnv
  let some ci := env.find? `RH.Stitch.TransferStep.widen_core_ge_three | throwError "none"
  logInfo m!"kind thm: {ci.isTheorem}, value?: {ci.value?.isSome}, uses sorryAx: {(ci.value?.map (·.getUsedConstants.contains ``sorryAx))}"
  match ci with
  | .thmInfo t => logInfo m!"thm value head: {t.value.getUsedConstants.size} consts"
  | _ => pure ()
