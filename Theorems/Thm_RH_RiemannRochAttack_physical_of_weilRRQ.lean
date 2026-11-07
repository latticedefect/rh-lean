-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.physical_of_weilRRQ
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_physical_of_weilRRQ
import Definitions.Def_RH_DoorsMisc_RiemannRoch
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- A `WeilRRQ x` structure implies `0 ≤ weilForm x g` for every level-`x` window `g` with zero pole moment. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the repaired Riemann-Roch statement WeilRRQ at every support implies photon-free positivity, hence RH. -/
@[blueprint "thm:rh-riemannrochattack-physical-of-weilrrq"]
theorem physical_of_weilRRQ {x : ℝ} (R : WeilRRQ x) :
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_physical_of_weilRRQ.solution

end

end RH.RiemannRochAttack
