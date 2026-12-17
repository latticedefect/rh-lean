import TieOutBuilt
import VacuousDoors
open Lean Meta

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let libs : List Name := [`Aesop, `Architect, `Batteries, `Certificates, `Checkdecls, `Definitions, `ImportGraph, `Init, `Lake, `Lean, `LeanArchitect, `LeanSearchClient, `Mathlib, `P2M, `Plausible, `ProofWidgets, `Qq, `Solutions, `Std, `TieOutBuilt, `TieOutMeta]
  let mut st : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some i := env.getModuleIdxFor? n | continue
    let m := mods[i.toNat]!
    if libs.contains m.getRoot then continue
    if (`Vendor).isPrefixOf m && !(`Vendor.Whole).isPrefixOf m then continue
    if let .thmInfo _ := ci then st := st.push (n, m)
  st := st.qsort (fun a b => a.1.toString < b.1.toString)
  RH.TieOut.tieOut st "intake/raw/plans_2026-12-13/rh_tie_out/intake/VacuousDoors.jsonl" (fun m => m == `VacuousDoors)
