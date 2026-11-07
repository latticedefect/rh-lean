-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.h2W_eq_h0W
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_h2W_eq_h0W
import Definitions.Def_RH_DoorsMisc_RiemannRoch
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- If `g` is even then `h2W g = h0W g`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the Euler characteristic χ = h0 − h1 + h2 for windows, with h1 ≥ 0 corresponding exactly to RH. -/
@[blueprint "thm:rh-riemannrochattack-h2w-eq-h0w"]
theorem h2W_eq_h0W {g : ℝ → ℝ} (heven : ∀ w, g (-w) = g w) : h2W g = h0W g := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_h2W_eq_h0W.solution

end

end RH.RiemannRochAttack
