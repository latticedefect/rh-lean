-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.not_rr_nonneg_of_witness
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_not_rr_nonneg_of_witness
import Definitions.Def_RH_DoorsMisc_RiemannRoch
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- If a level-`x` window `g` has `photonFreePart x g < 0`, `0 < poleMoment g` and takes a negative value somewhere, then no `WeilRRQ x` has `Eff = EffNonneg`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — natural effective classes satisfy the pole condition but fail the Riemann-Roch condition when a sign-changing window lies in the positive cone. -/
@[blueprint "thm:rh-riemannrochattack-not-rr-nonneg-of-witness"]
theorem not_rr_nonneg_of_witness {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (hQ : photonFreePart x g < 0) (hM : 0 < poleMoment g) (hneg : ∃ w, g w < 0) :
    ¬ ∃ R : WeilRRQ x, R.Eff = EffNonneg := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_not_rr_nonneg_of_witness.solution

end

end RH.RiemannRochAttack
