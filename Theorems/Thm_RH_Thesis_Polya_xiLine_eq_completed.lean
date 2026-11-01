-- GENERATED statement from intake/raw/plans_2026-11-01/polya/Polya.lean@1b5a8db (whole file; namespace RH.Door3 -> RH.Thesis.Polya; assembled from doors/door3/Door3.lean sections A-B and doors/hzero/HZero.lean sections 1-3 @eb68545, plus the unit-26 bridges) :: RH.Door3.xiLine_eq_completed
-- (intake copy intake/raw/plans_2026-11-01/polya/Polya.lean; laid out at the pin as module Plans.Nov01.Polya = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit26 (Stage 2 spans; namespaces `RH.Door3` -> `RH.Thesis.Polya`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Polya_xiLine_eq_completed
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.Polya

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)
open MeasureTheory

/-- **`Ξ` and Mathlib's completed zeta**: off `z = ±i/2`, `Ξ(z) = -(z² + 1/4)/2 · Λ(1/2 + i z)`, `Λ = completedRiemannZeta`
(the sealed `xi_eq_completed`). -/
@[blueprint "thm:thesis-polya-xiline-eq-completed"]
theorem xiLine_eq_completed (z : ℂ) (hz : z ^ 2 + 1 / 4 ≠ 0) :
    xiLine z = -(z ^ 2 + 1 / 4) / 2 * completedRiemannZeta (1 / 2 + I * z) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Polya_xiLine_eq_completed.solution

end

end RH.Thesis.Polya
