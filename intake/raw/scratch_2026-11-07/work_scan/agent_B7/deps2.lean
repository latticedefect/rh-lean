import Lean
import Scan.plans_2026_11_01.connect_leeyang.Composites
import Scan.plans_2026_11_01.connect_leeyang.XiHub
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
  IO.FS.writeFile "work_scan/agent_B7/deps2.tsv" out
