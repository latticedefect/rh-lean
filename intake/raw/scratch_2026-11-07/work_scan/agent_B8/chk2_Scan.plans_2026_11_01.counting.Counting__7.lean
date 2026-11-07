import Scan.plans_2026_11_01.counting.Counting
import Vendor.Nov02.ArchEnclosure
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
  chk `RH.Counting.B.continuousOn_digamma_re_pos `RH.ArchEnclosure.continuousOn_digamma_re_pos
  chk `RH.Counting.B.continuous_archKernel `RH.ArchEnclosure.continuous_archKernel_vendored
  chk `RH.Counting.B.continuous_digamma_line `RH.ArchEnclosure.continuous_digamma_line
