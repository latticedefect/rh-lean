-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.euler_effectivity
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_euler_effectivity
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.RiemannRochAttack

section
open MeasureTheory

/-- If `χ = h0 - h1 + h2`, `0 ≤ h1` and `0 < χ`, then `0 < h0 + h2`. -/
@[blueprint "thm:rh-riemannrochattack-euler-effectivity"]
theorem euler_effectivity {h0 h1 h2 χ : ℝ} (hχ : χ = h0 - h1 + h2) (h1nn : 0 ≤ h1) (hpos : 0 < χ) :
    0 < h0 + h2 := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_euler_effectivity.solution

end

end RH.RiemannRochAttack
