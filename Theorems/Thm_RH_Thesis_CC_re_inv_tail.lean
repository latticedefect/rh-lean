-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.re_inv_tail
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_re_inv_tail
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.CC

@[blueprint "thm:thesis-cc-re-inv-tail"]
lemma re_inv_tail (τ : ℝ) (n : ℕ) :
    ((1 / 4 + (τ : ℂ) / 2 * Complex.I + n)⁻¹).re
      = ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_re_inv_tail.solution

end RH.Thesis.CC
