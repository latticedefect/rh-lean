-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.weilForm_nonneg_of_rh
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_weilForm_nonneg_of_rh
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- If `RiemannHypothesis` holds, `x > 1` and `g` is a level-`x` window, then `0 ≤ weilForm x g`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the original Weil Riemann-Roch statement WeilRR is equivalent to RH for any effectivity class. -/
@[blueprint "thm:rh-riemannrochattack-weilform-nonneg-of-rh"]
theorem weilForm_nonneg_of_rh (hRH : _root_.RiemannHypothesis) {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) : 0 ≤ weilForm x g := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_weilForm_nonneg_of_rh.solution

end

end RH.RiemannRochAttack
