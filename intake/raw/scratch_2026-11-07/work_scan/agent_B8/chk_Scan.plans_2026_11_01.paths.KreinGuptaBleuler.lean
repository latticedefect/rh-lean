import Scan.plans_2026_11_01.paths.KreinGuptaBleuler
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_ConnectWeil_pfSpan_iff_index_le_one
import Solutions.S_RH_ConnectWeil_pfSpan_iff_index_le_one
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
  chk `RH.Paths.Krein.physical_span_iff_index_one `RH.ConnectWeil.pfSpan_iff_index_le_one_vendored
  chk `RH.Paths.Krein.physical_span_iff_index_one `RH.ConnectWeil.pfSpan_iff_index_le_one
  chk `RH.Paths.Krein.physical_span_iff_index_one `P2MW.S_RH_ConnectWeil_pfSpan_iff_index_le_one.solution
