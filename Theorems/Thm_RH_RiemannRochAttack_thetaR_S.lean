-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.thetaR_S
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_thetaR_S
import Definitions.Def_RH_DoorsMisc_RiemannRoch
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

open RH.Thesis.Polya.HZero in
/-- For `t > 0`, `thetaR (1/t) = √t * thetaR t`. -/
@[blueprint "thm:rh-riemannrochattack-thetar-s"]
theorem thetaR_S (t : ℝ) (ht : 0 < t) : thetaR (1 / t) = Real.sqrt t * thetaR t := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_thetaR_S.solution

end

end RH.RiemannRochAttack
