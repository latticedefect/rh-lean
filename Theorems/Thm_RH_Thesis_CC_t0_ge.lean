-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.t0_ge
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_t0_ge
import Definitions.Def_RH_Thesis_CC
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.CC

open RH.Thesis

@[blueprint "thm:thesis-cc-t0-ge"]
lemma t0_ge (M : ℕ) (hM : 1 ≤ M) :
    -(3 / 4 : ℝ) * (1 / ((M : ℝ) - 1 / 8) - 1 / ((M : ℝ) + 1 - 1 / 8)) ≤ t0 M := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_t0_ge.solution

end RH.Thesis.CC
