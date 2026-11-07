import Scan.plans_2026_11_01.paths.Casimir
import Scan.plans_2026_11_01.scattering.Scattering
import Scan.plans_2026_11_01.doors.door4.Door4
import Vendor.Nov01.GraphCasimir
open Lean Meta
set_option maxHeartbeats 400000

def chk (a b : Name) : MetaM Unit := do
  let env ← getEnv
  match env.find? a, env.find? b with
  | some ca, some cb =>
    try
      let ta ← instantiateTypeLevelParams ca.toConstantVal (← mkFreshLevelMVars ca.levelParams.length)
      let tb ← instantiateTypeLevelParams cb.toConstantVal (← mkFreshLevelMVars cb.levelParams.length)
      let r ← withDefault (isDefEq ta tb)
      IO.println s!"CHK\t{a}\t{b}\t{if r then "DEFEQ" else "NO"}"
    catch e => IO.println s!"CHK\t{a}\t{b}\tERR {(← e.toMessageData.toString).take 80}"
  | none, _ => IO.println s!"CHK\t{a}\t{b}\tNOA"
  | _, none => IO.println s!"CHK\t{a}\t{b}\tNOB"

run_meta do
  chk `RH.Paths.Casimir.casimir_floor_167 `RH.Paths.Scattering.graph_floor_167
  chk `RH.Paths.Casimir.casimir_re `RH.Door4.casimir_re
  chk `RH.Paths.Casimir.casimir_re `RH.Paths.Scattering.casimir_re'
  chk `RH.Paths.Casimir.re_half_of_normSq `RH.Door4.re_half_of_normSq
  chk `RH.Paths.Casimir.re_half_of_normSq `RH.Paths.Scattering.re_half_of_normSq
  chk `RH.Paths.Casimir.casimir_floor_iff `RH.Door4.casimir_floor_iff
  chk `RH.Paths.Casimir.casimir_floor_iff `RH.Paths.Scattering.casimir_floor_iff'
  chk `RH.Paths.Casimir.rh_of_casimirTransfer `RH.Door4.rh_of_casimirTransfer
  chk `RH.Paths.Casimir.rh_of_casimirTransfer `RH.Door4.rh_of_casimirTransfer_mathlib
  chk `RH.Paths.Casimir.casimir_im `RH.Thesis.GraphCasimir.casimir_im_eq
  chk `RH.Paths.Casimir.casimir_im `RH.Door4.casimir_im
  chk `RH.Paths.Casimir.casimir_im `RH.Paths.Scattering.casimir_im'
