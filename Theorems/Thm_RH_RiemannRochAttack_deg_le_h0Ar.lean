-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.deg_le_h0Ar
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_deg_le_h0Ar
import Definitions.Def_RH_DoorsMisc_RiemannRoch
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- d ≤ h0Ar d for every real d. -/
@[blueprint "thm:rh-riemannrochattack-deg-le-h0ar"]
theorem deg_le_h0Ar (d : ℝ) : d ≤ h0Ar d := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_deg_le_h0Ar.solution

end

end RH.RiemannRochAttack
