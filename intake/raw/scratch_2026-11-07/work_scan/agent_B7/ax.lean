import Lean
import Plans.Nov01.Ruelle.Proof
import Plans.Nov01.Ruelle.Full
import Plans.Nov01.Ruelle.AsanoLemma
import Plans.Nov01.Ruelle.NSpinFull
import Plans.Nov01.Ruelle.BrandtData
import Plans.Nov01.Ruelle.Brandt167
import Plans.Nov01.Ruelle.LeeYangFamily
import Plans.Nov01.Ruelle.PrimonFerromagnet
import Plans.Nov01.Ruelle.Ising167
import Plans.Nov01.Ruelle.PrimonStages
import Scan.plans_2026_11_01.bostconnes.BCLeeYang
import Scan.plans_2026_11_01.bostconnes.BCGNS
import Scan.plans_2026_11_01.bostconnes.BCPartition
import Scan.plans_2026_11_01.bostconnes.BCSpec
import Scan.plans_2026_11_01.connect_leeyang.Composites
import Scan.plans_2026_11_01.connect_leeyang.RealZeroDoor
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
          let (_, s) ← (Lean.collectAxioms n).run env |>.run
          let ax := s.axioms.toList.map (·.toString)
          out := out ++ s!"{m}\t{n}\t{k}\t{ax}\n"
    | none => pure ()
  IO.FS.writeFile "work_scan/agent_B7/ax.tsv" out
