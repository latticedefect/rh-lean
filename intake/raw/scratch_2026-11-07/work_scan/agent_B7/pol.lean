import Vendor.Nov01.Polya
open Lean Meta Elab
run_meta do
  let env ← getEnv
  for (n, ci) in env.constants.map₁.toList do
    match env.getModuleIdxFor? n with
    | some i =>
      if env.header.moduleNames[i.toNat]!.toString == "Vendor.Nov01.Polya" && !n.isInternal then
        if n.toString.contains "approx" || n.toString.contains "xiLine" || n.toString.contains "leeYang" || n.toString.contains "circle" || n.toString.contains "realZeros" then
          logInfo m!"{n} : {ci.type}"
    | none => pure ()
