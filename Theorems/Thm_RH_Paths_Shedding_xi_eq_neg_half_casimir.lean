-- GENERATED statement from intake/raw/plans_2026-11-01/paths/Shedding.lean@faa12fc1 (whole file; commit faa12fc1, the shed form of the completed zeta) :: RH.Paths.Shedding.xi_eq_neg_half_casimir
-- (intake copy intake/raw/plans_2026-11-01/paths/Shedding.lean; laid out at the pin as module Plans.Nov01.Shedding = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Shedding_xi_eq_neg_half_casimir
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Paths.Shedding

section
open Complex
open RH.Thesis.GraphCasimir (casimir)

/-- For Re s > 0, s(s-1)/2 · Λ(s) = -(1/2) · casimir s · Γℝ(s) · ζ(s), where `casimir s` is the Casimir `s(1-s)`. -/
@[blueprint "thm:rh-paths-shedding-xi-eq-neg-half-casimir"]
theorem xi_eq_neg_half_casimir (s : ℂ) (hre : 0 < s.re) :
    s * (s - 1) / 2 * completedRiemannZeta s = -(1 / 2) * casimir s * Gammaℝ s * riemannZeta s := by p2m_exact_reverting @P2MW.S_RH_Paths_Shedding_xi_eq_neg_half_casimir.solution

end

end RH.Paths.Shedding
