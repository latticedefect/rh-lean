-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.h1_nonneg_iff_rh
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_h1_nonneg_iff_rh
import Definitions.Def_RH_DoorsMisc_RiemannRoch
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- `h1W x g ≥ 0` for all `x > 1` and all level-`x` windows `g` holds if and only if the Riemann hypothesis holds. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the Euler characteristic χ = h0 − h1 + h2 for windows, with h1 ≥ 0 corresponding exactly to RH. -/
@[blueprint "thm:rh-riemannrochattack-h1-nonneg-iff-rh"]
theorem h1_nonneg_iff_rh :
    (∀ x : ℝ, 1 < x → ∀ g, IsWindow x g → 0 ≤ h1W x g) ↔ _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_h1_nonneg_iff_rh.solution

end

end RH.RiemannRochAttack
