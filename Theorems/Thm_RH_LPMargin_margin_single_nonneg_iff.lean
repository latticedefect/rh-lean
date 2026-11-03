-- GENERATED statement from intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean@4cba156e (whole file; commit 4cba156e, the Lax-Phillips margin: a negative result) :: RH.Plans.LPMargin.margin_single_nonneg_iff
-- (intake copy intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean; laid out at the pin as module Plans.Nov02.LPMargin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LPMargin_margin_single_nonneg_iff
import Definitions.Def_RH_LPMargin
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace RH.LPMargin

section
open Complex
variable {ι : Type*} [Fintype ι]

@[blueprint "thm:rh-lpmargin-margin-single-nonneg-iff"]
theorem margin_single_nonneg_iff [DecidableEq ι] (a : ℝ) (w : ι → ℂ) (hw : ∀ i, 0 < (w i).re) (j : ι) :
    0 ≤ margin a w (Pi.single j 1) ↔ a ≤ (w j).re := by p2m_exact_reverting @P2MW.S_RH_LPMargin_margin_single_nonneg_iff.solution

end

end RH.LPMargin
