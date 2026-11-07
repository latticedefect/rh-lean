import Lean
import Scan.plans_2026_11_01.connect_leeyang.Composites
import Scan.plans_2026_11_01.connect_leeyang.XiHub
open Lean Meta Elab
run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let want := #["Plans.Nov01.Ruelle.","Scan.plans_2026_11_01.bostconnes.","Scan.plans_2026_11_01.connect_leeyang."]
  let mut out := ""
  for (n, ci) in env.constants.map₁.toList do
    match env.getModuleIdxFor? n with
    | some i =>
      let m := mods[i.toNat]!.toString
      if want.any (fun w => m.startsWith w) && !n.isInternal && !(n.toString.endsWith ".eq_1") then
        let k := match ci with | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM" | .opaqueInfo _ => "opaque" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot"
        if k == "thm" || k == "def" || k == "AXIOM" || k == "opaque" || k == "ind" then
          let axs ← collectAxioms n
          let ax := axs.toList.map (·.toString)
          out := out ++ s!"{m}\t{n}\t{k}\t{ax}\n"
    | none => pure ()
  IO.FS.writeFile "work_scan/agent_B7/ax2.tsv" out
