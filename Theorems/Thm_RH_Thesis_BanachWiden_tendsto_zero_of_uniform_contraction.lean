-- GENERATED statement from intake/raw/plans_2026-11-01/banach/BanachWiden.lean@161d30e (whole file; namespace RH.Thesis.BanachWiden; imports the vendored unit-22 module Vendor.Nov01.WidenCore) :: RH.Thesis.BanachWiden.tendsto_zero_of_uniform_contraction
-- (intake copy intake/raw/plans_2026-11-01/banach/BanachWiden.lean; laid out at the pin as module Plans.Nov01.BanachWiden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_BanachWiden_tendsto_zero_of_uniform_contraction
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.BanachWiden

section

/-- A real sequence whose absolute value contracts uniformly by `κ < 1` tends to `0` (from the thesis's
`BanachResidualClosure.tendsto_zero_of_uniform_contraction`, verbatim). -/
@[blueprint "thm:thesis-banachwiden-tendsto-zero-of-uniform-contraction"]
theorem tendsto_zero_of_uniform_contraction
    (d : ℕ → ℝ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hstep : ∀ k, |d (k + 1)| ≤ κ * |d k|) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by p2m_exact_reverting @P2MW.S_RH_Thesis_BanachWiden_tendsto_zero_of_uniform_contraction.solution

end

end RH.Thesis.BanachWiden
