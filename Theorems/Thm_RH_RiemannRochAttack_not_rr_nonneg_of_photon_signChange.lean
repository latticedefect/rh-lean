-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.not_rr_nonneg_of_photon_signChange
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_not_rr_nonneg_of_photon_signChange
import Definitions.Def_RH_DoorsMisc_RiemannRoch
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- With a Gram solution `x₀` of negative photon self-pairing such that `combo φ x₀` is positive somewhere, no `WeilRRQ x` has `Eff = EffNonneg`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — natural effective classes satisfy the pole condition but fail the Riemann-Roch condition when a sign-changing window lies in the positive cone. -/
@[blueprint "thm:rh-riemannrochattack-not-rr-nonneg-of-photon-signchange"]
theorem not_rr_nonneg_of_photon_signChange {ι : Type*} [Fintype ι] {x : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow x (φ i)) (x₀ : ι → ℝ)
    (hx : Matrix.mulVec (RH.ConnectWeil.gram x φ) x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0) (hsign : ∃ w, 0 < RH.ConnectWeil.combo φ x₀ w) :
    ¬ ∃ R : WeilRRQ x, R.Eff = EffNonneg := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_not_rr_nonneg_of_photon_signChange.solution

end

end RH.RiemannRochAttack
