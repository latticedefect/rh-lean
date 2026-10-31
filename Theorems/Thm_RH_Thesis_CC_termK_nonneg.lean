-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.termK_nonneg
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_termK_nonneg
import Definitions.Def_RH_Thesis_CC
import Mathlib.Data.Real.Basic

namespace RH.Thesis.CC

open RH.Thesis

@[blueprint "thm:thesis-cc-termk-nonneg"]
theorem termK_nonneg (n : ℕ) (τ : ℝ) : 0 ≤ termK n τ := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_termK_nonneg.solution

end RH.Thesis.CC
