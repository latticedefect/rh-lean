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
open Lean Meta Elab
run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let want := #["Plans.Nov01.Ruelle.","Scan.plans_2026_11_01.bostconnes.","Scan.plans_2026_11_01.connect_leeyang."]
  let inB (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => want.any (fun w => mods[i.toNat]!.toString.startsWith w)
    | none => false
  let mut out := ""
  for (n, ci) in env.constants.map₁.toList do
    if inB n && !n.isInternal then
      let m := mods[(env.getModuleIdxFor? n).get!.toNat]!.toString
      let used := (ci.type.getUsedConstants ++ (match ci with | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants | _ => #[])).filter (fun c => inB c && c != n && !c.isInternal)
      let us := used.toList.eraseDups.map (·.toString)
      out := out ++ s!"{m}\t{n}\t{us}\n"
  IO.FS.writeFile "work_scan/agent_B7/deps1.tsv" out
