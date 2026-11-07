-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.rh_of_weilRRQ
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_rh_of_weilRRQ
import Definitions.Def_RH_DoorsMisc_RiemannRoch
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- If `WeilRRQ x` is available for every `x > 1`, then `RiemannHypothesis` holds. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the repaired Riemann-Roch statement WeilRRQ at every support implies photon-free positivity, hence RH. -/
@[blueprint "thm:rh-riemannrochattack-rh-of-weilrrq"]
theorem rh_of_weilRRQ (R : ∀ x : ℝ, 1 < x → WeilRRQ x) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_rh_of_weilRRQ.solution

end

end RH.RiemannRochAttack
