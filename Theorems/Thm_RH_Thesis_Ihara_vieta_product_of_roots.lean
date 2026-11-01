-- GENERATED statement from intake/raw/plans_2026-11-01/hasse/IharaZeros.lean@8cebe31 (whole file; namespace ClassicalRH.Ihara) :: ClassicalRH.Ihara.vieta_product_of_roots
-- (intake copy intake/raw/plans_2026-11-01/hasse/IharaZeros.lean; laid out at the pin as module Plans.Nov01.IharaZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ihara_vieta_product_of_roots
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Ihara

section
open Real Complex

/-- Vieta: for the quadratic q·u² - λ·u + 1, the product of roots = 1/q.
    When discriminant ≤ 0, roots are conjugate, so |u|² = 1/q. -/
@[blueprint "thm:thesis-ihara-vieta-product-of-roots"]
theorem vieta_product_of_roots (q : ℝ) (hq : 0 < q) (lam : ℝ)
    (_h_disc : lam ^ 2 - 4 * q ≤ 0) :
    ∀ u₁ u₂ : ℂ, (q * u₁ ^ 2 - lam * u₁ + 1 = 0) →
    (q * u₂ ^ 2 - lam * u₂ + 1 = 0) → u₁ ≠ u₂ →
    u₁ * u₂ = 1 / q := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ihara_vieta_product_of_roots.solution

end

end RH.Thesis.Ihara
