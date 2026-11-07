import json,sys
mods={
'BrandtCharpoly':'Scan.plans_2026_11_01.connect_groups.BrandtCharpoly',
'Hodge':'Scan.plans_2026_11_01.hodge.Hodge',
'EsTower':'Scan.plans_2026_11_02.es_tower.EsTower',
'DoorCascade':'Scan.plans_2026_11_03.door_cascade.DoorCascade',
'FillM13':'Scan.plans_2026_11_03.fill.FillM13',
'FillM3M7':'Scan.plans_2026_11_03.fill.FillM3M7',
'FillM8':'Scan.plans_2026_11_03.fill.FillM8',
'DimCascade':'Scan.plans_2026_11_05.dimension_collapse.DimCascade',
'DimensionCollapse':'Scan.plans_2026_11_05.dimension_collapse.DimensionCollapse',
'WLevel':'Scan.plans_2026_11_05.dimension_collapse.WLevel'}
for k,m in mods.items():
    open(f'work_scan/agent_B1/ax_{k}.lean','w').write(f'''import Lean
import {m}
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{m} | throwError "no module"
  let mut out : Array String := #[]
  for (nm, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? nm == some idx && !nm.isInternal then
      let kind := match ci with
        | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "AXIOM" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
      let axs ← liftCoreM (collectAxioms nm)
      out := out.push s!"{{nm}}\\t{{kind}}\\t{{axs.toList.map toString}}"
  for l in out.qsort (· < ·) do
    logInfo l
''')
