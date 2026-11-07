-- GENERATED statement from intake/raw/plans_2026-11-01/paths/Shedding.lean@faa12fc1 (whole file; commit faa12fc1, the shed form of the completed zeta) :: RH.Paths.Shedding.zeta_eq_zero_iff_shed
-- (intake copy intake/raw/plans_2026-11-01/paths/Shedding.lean; laid out at the pin as module Plans.Nov01.Shedding = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Shedding_zeta_eq_zero_iff_shed
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Paths.Shedding

section
open Complex
open RH.Thesis.GraphCasimir (casimir)

/-- For Re s > 0 and s ≠ 1, ζ(s) = 0 if and only if the Casimir `casimir s` satisfies casimir s · Λ₀(s) = 1. -/
@[blueprint "thm:rh-paths-shedding-zeta-eq-zero-iff-shed"]
theorem zeta_eq_zero_iff_shed (s : ℂ) (hre : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = 0 ↔ casimir s * completedRiemannZeta₀ s = 1 := by p2m_exact_reverting @P2MW.S_RH_Paths_Shedding_zeta_eq_zero_iff_shed.solution

end

end RH.Paths.Shedding
