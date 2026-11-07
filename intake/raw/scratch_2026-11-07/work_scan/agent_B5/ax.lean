import Scan.plans_2026_10_31.cfsg.A4S4
import Scan.plans_2026_10_31.golden_icosian.GoldenSplit
import Scan.plans_2026_10_31.golden_icosian.IcosianData
import Scan.plans_2026_10_31.golden_icosian.IcosianGroup
import Scan.plans_2026_10_31.thermo_47.Core
import Scan.plans_2026_10_31.thermo_47.Jitter
import Scan.plans_2026_10_31.thermo_47.Packing
import Scan.plans_2026_10_31.thermo_47.Theta
import Scan.plans_2026_10_31.thermo_47.Tower
import Scan.plans_2026_11_01.connect_groups.BrandtGolden
import Scan.plans_2026_11_01.connect_groups.CoxeterFrobenius
import Scan.plans_2026_11_01.connect_groups.E8Arithmetic
import Scan.plans_2026_11_01.connect_groups.Octavians
import Scan.plans_2026_11_01.connect_groups.OrderLadder
import Scan.plans_2026_11_01.e8fold.E8Fold
import Scan.plans_2026_11_01.packing.E8Theta
import Scan.plans_2026_11_01.packing.MassFormula
import Scan.plans_2026_11_01.packing_mine.DualCertificate
import Scan.plans_2026_11_01.packing_mine.GeomTail
import Scan.plans_2026_11_03.fold_door.FoldDoor
import Scan.plans_2026_11_03.golden_digamma.GoldenDigamma
import Scan.plans_2026_11_05.hammer.EulerPoisson
import Scan.plans_2026_11_05.hammer.Regroup
import Scan.plans_2026_11_05.hammer.WeilCohnElkies
import Scan.plans_2026_11_06.golden_fold.GoldenFoldVacuous
import Lean
open Lean Meta Elab Command

def modsList : List String := ["Scan.plans_2026_10_31.cfsg.A4S4", "Scan.plans_2026_10_31.golden_icosian.GoldenSplit", "Scan.plans_2026_10_31.golden_icosian.IcosianData", "Scan.plans_2026_10_31.golden_icosian.IcosianGroup", "Scan.plans_2026_10_31.thermo_47.Core", "Scan.plans_2026_10_31.thermo_47.Jitter", "Scan.plans_2026_10_31.thermo_47.Packing", "Scan.plans_2026_10_31.thermo_47.Theta", "Scan.plans_2026_10_31.thermo_47.Tower", "Scan.plans_2026_11_01.connect_groups.BrandtGolden", "Scan.plans_2026_11_01.connect_groups.CoxeterFrobenius", "Scan.plans_2026_11_01.connect_groups.E8Arithmetic", "Scan.plans_2026_11_01.connect_groups.Octavians", "Scan.plans_2026_11_01.connect_groups.OrderLadder", "Scan.plans_2026_11_01.e8fold.E8Fold", "Scan.plans_2026_11_01.packing.E8Theta", "Scan.plans_2026_11_01.packing.MassFormula", "Scan.plans_2026_11_01.packing_mine.DualCertificate", "Scan.plans_2026_11_01.packing_mine.GeomTail", "Scan.plans_2026_11_03.fold_door.FoldDoor", "Scan.plans_2026_11_03.golden_digamma.GoldenDigamma", "Scan.plans_2026_11_05.hammer.EulerPoisson", "Scan.plans_2026_11_05.hammer.Regroup", "Scan.plans_2026_11_05.hammer.WeilCohnElkies", "Scan.plans_2026_11_06.golden_fold.GoldenFoldVacuous"]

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
          let (_, st) := (CollectAxioms.collect c).run env |>.run {}
          let ax := st.axioms.toList.filter (fun a => !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound))
          logInfo m!"AX {mn} {c} {ax}"
        | _ => pure ()
