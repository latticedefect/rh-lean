-- GENERATED statement from intake/raw/plans_2026-11-01/paths/Shedding.lean@faa12fc1 (whole file; commit faa12fc1, the shed form of the completed zeta) :: RH.Paths.Shedding.casimir_mul_completed
-- (intake copy intake/raw/plans_2026-11-01/paths/Shedding.lean; laid out at the pin as module Plans.Nov01.Shedding = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Shedding_casimir_mul_completed
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Paths.Shedding

section
open Complex
open RH.Thesis.GraphCasimir (casimir)

/-- For s ≠ 0, 1, the Casimir casimir s · Λ(s) = casimir s · Λ₀(s) - 1. -/
@[blueprint "thm:rh-paths-shedding-casimir-mul-completed"]
theorem casimir_mul_completed (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    casimir s * completedRiemannZeta s = casimir s * completedRiemannZeta₀ s - 1 := by p2m_exact_reverting @P2MW.S_RH_Paths_Shedding_casimir_mul_completed.solution

end

end RH.Paths.Shedding
