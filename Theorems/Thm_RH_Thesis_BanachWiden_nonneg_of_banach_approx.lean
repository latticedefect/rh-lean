-- GENERATED statement from intake/raw/plans_2026-11-01/banach/BanachWiden.lean@161d30e (whole file; namespace RH.Thesis.BanachWiden; imports the vendored unit-22 module Vendor.Nov01.WidenCore) :: RH.Thesis.BanachWiden.nonneg_of_banach_approx
-- (intake copy intake/raw/plans_2026-11-01/banach/BanachWiden.lean; laid out at the pin as module Plans.Nov01.BanachWiden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_BanachWiden_nonneg_of_banach_approx
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Real.Basic

namespace RH.Thesis.BanachWiden

section

/-- Nonnegative approximants whose discrepancy from `W` contracts give `0 ≤ W`. -/
@[blueprint "thm:thesis-banachwiden-nonneg-of-banach-approx"]
theorem nonneg_of_banach_approx (W : ℝ) (q : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) (hstep : ∀ k, |q (k + 1) - W| ≤ κ * |q k - W|) : 0 ≤ W := by p2m_exact_reverting @P2MW.S_RH_Thesis_BanachWiden_nonneg_of_banach_approx.solution

end

end RH.Thesis.BanachWiden
