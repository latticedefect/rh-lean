-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.rr_any_eff_iff_rh
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_rr_any_eff_iff_rh
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- For any family of classes E x with E x g implying positive pole moment, the Riemann-Roch condition at all x > 1 is equivalent to the Riemann hypothesis. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the original Weil Riemann-Roch statement WeilRR is equivalent to RH for any effectivity class. -/
@[blueprint "thm:rh-riemannrochattack-rr-any-eff-iff-rh"]
theorem rr_any_eff_iff_rh (E : ℝ → (ℝ → ℝ) → Prop)
    (hE : ∀ x, 1 < x → ∀ g, IsWindow x g → E x g → 0 < poleMoment g) :
    (∀ x, 1 < x → ∀ g, IsWindow x g → 0 < -(weilForm x g) → E x g ∨ E x (fun w => -g w)) ↔
      _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_rr_any_eff_iff_rh.solution

end

end RH.RiemannRochAttack
