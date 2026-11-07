import Scan.plans_2026_11_01.connect_groups.CoxeterFrobenius
import Lean
open Lean Meta Elab Command

def modsList : List String := ["Scan.plans_2026_11_01.connect_groups.CoxeterFrobenius"]

run_cmd do
  let env ← getEnv
  for mn in modsList do
    let nm := mn.toName
    match env.getModuleIdx? nm with
    | none => logInfo m!"NOMOD {mn}"
    | some idx =>
      let arr := env.header.moduleData[idx.toNat]!
      for c in arr.constNames do
        match env.find? c with
        | some (.thmInfo _) =>
          if c.isInternal || (c.toString.endsWith "eq_1") then continue
          let axs ← liftCoreM (collectAxioms c)
          let ax := axs.toList.filter (fun a => !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound))
          logInfo m!"AX {mn} {c} {ax}"
        | _ => pure ()
