import bridge_port.KappaRH
import Definitions.Def_RH_CMStrip_Window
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
  chk `RH.Bridge.CMStrip.StripLevel.urc_re `RH.CMStrip.StripLevel.urc_re
  chk `RH.Bridge.CMStrip.StripLevel.llc_re `RH.CMStrip.StripLevel.llc_re
  chk `RH.Bridge.CMStrip.StripLevel.urc_im `RH.CMStrip.StripLevel.urc_im
  chk `RH.Bridge.CMStrip.StripLevel.llc_im `RH.CMStrip.StripLevel.llc_im
