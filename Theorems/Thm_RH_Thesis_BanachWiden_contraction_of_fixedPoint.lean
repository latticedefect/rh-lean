-- GENERATED statement from intake/raw/plans_2026-11-01/banach/BanachWiden.lean@161d30e (whole file; namespace RH.Thesis.BanachWiden; imports the vendored unit-22 module Vendor.Nov01.WidenCore) :: RH.Thesis.BanachWiden.contraction_of_fixedPoint
-- (intake copy intake/raw/plans_2026-11-01/banach/BanachWiden.lean; laid out at the pin as module Plans.Nov01.BanachWiden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_BanachWiden_contraction_of_fixedPoint
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting

namespace RH.Thesis.BanachWiden

section

/-- Iterates of a Banach contraction `T` with `T 0 = 0` contract by its constant. -/
@[blueprint "thm:thesis-banachwiden-contraction-of-fixedpoint"]
theorem contraction_of_fixedPoint (d : ℕ → ℝ) {K : NNReal} {T : ℝ → ℝ} (hT : ContractingWith K T)
    (hT0 : T 0 = 0) (hiter : ∀ k, d (k + 1) = T (d k)) : ∀ k, |d (k + 1)| ≤ (K : ℝ) * |d k| := by p2m_exact_reverting @P2MW.S_RH_Thesis_BanachWiden_contraction_of_fixedPoint.solution

end

end RH.Thesis.BanachWiden
