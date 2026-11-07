import Scan.plans_2026_11_01.doors.door4.Door4
import Theorems.Thm_RH_Hub_mathlibRH_imp_thesisRH
import Solutions.S_RH_Hub_mathlibRH_imp_thesisRH
import Scan.plans_2026_11_01.paths.Casimir
import Vendor.Nov01.GraphCasimir
import Scan.plans_2026_11_01.scattering.Scattering
import Theorems.Thm_RH_Thesis_Ramanujan167_ihara_root_on_circle
import Solutions.S_RH_Thesis_Ramanujan167_ihara_root_on_circle
import Vendor.Nov01.Cert83
import Theorems.Thm_RH_Shot_logDeriv_xi_one_sub
import Solutions.S_RH_Shot_logDeriv_xi_one_sub
import Vendor.Nov01.MoebiusDoor
import Theorems.Thm_RH_Thesis_MoebiusDoor_rh_of_mertensSqrt
import Solutions.S_RH_Thesis_MoebiusDoor_rh_of_mertensSqrt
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
  chk `RH.Door4.rh_of_thesisRH `RH.Hub.mathlibRH_imp_thesisRH
  chk `RH.Door4.rh_of_thesisRH `P2MW.S_RH_Hub_mathlibRH_imp_thesisRH.solution
  chk `RH.Door4.rh_of_casimirTransfer `RH.Paths.Casimir.rh_of_casimirTransfer
  chk `RH.Door4.casimir_im `RH.Thesis.GraphCasimir.casimir_im_eq
  chk `RH.Door4.casimir_im `RH.Paths.Casimir.casimir_im
  chk `RH.Door4.casimir_im `RH.Paths.Scattering.casimir_im'
  chk `RH.Door4.normSq_of_ihara_quadratic `RH.Thesis.Ramanujan167.ihara_root_on_circle
  chk `RH.Door4.normSq_of_ihara_quadratic `P2MW.S_RH_Thesis_Ramanujan167_ihara_root_on_circle.solution
  chk `RH.Door4.normSq_of_ihara_quadratic `RH.Thesis.Cert83.ihara_root_on_circle
  chk `RH.Door4.rh_of_casimirTransfer_mathlib `RH.Paths.Casimir.rh_of_casimirTransfer
  chk `RH.Door4.casimir_re `RH.Paths.Casimir.casimir_re
  chk `RH.Door4.casimir_re `RH.Paths.Scattering.casimir_re'
  chk `RH.Door4.re_half_of_normSq `RH.Paths.Casimir.re_half_of_normSq
  chk `RH.Door4.re_half_of_normSq `RH.Paths.Scattering.re_half_of_normSq
  chk `RH.Door4.logDeriv_xi_one_sub `RH.Shot.logDeriv_xi_one_sub
  chk `RH.Door4.logDeriv_xi_one_sub `P2MW.S_RH_Shot_logDeriv_xi_one_sub.solution
  chk `RH.Door4.rh_of_mertensSqrt_mathlib `RH.Thesis.MoebiusDoor.rh_of_mertensSqrt_vendored
  chk `RH.Door4.rh_of_mertensSqrt_mathlib `RH.Thesis.MoebiusDoor.rh_of_mertensSqrt
  chk `RH.Door4.rh_of_mertensSqrt_mathlib `P2MW.S_RH_Thesis_MoebiusDoor_rh_of_mertensSqrt.solution
  chk `RH.Door4.casimir_floor_iff `RH.Paths.Casimir.casimir_floor_iff
  chk `RH.Door4.casimir_floor_iff `RH.Paths.Scattering.casimir_floor_iff'
