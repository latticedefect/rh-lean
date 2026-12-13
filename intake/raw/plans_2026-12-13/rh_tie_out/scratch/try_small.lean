import TieOutMeta
import Theorems.Thm_RH_Connections_thesisRH_iff_rh
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Connections_allLevels_iff_rh
open Lean Meta

run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut st : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some i := env.getModuleIdxFor? n | continue
    let m := mods[i.toNat]!
    unless (`Theorems).isPrefixOf m do continue
    if let .thmInfo _ := ci then st := st.push (n, m)
  st := st.qsort (fun a b => a.1.toString < b.1.toString)
  RH.TieOut.tieOut st "intake/raw/plans_2026-12-13/rh_tie_out/scratch/try_small.jsonl" (src? := some
    ("intake/raw/plans_2026-12-13/rh_tie_out/scratch/TrySmallSrc.lean",
     "import TieOutTactic\nimport Theorems.Thm_RH_Connections_thesisRH_iff_rh\nimport Theorems.Thm_RH_Hub_leaf_iff_mathlibRH\nimport Theorems.Thm_RH_Connections_allLevels_iff_rh\n"))
