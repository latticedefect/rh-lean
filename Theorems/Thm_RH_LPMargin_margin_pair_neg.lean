-- GENERATED statement from intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean@4cba156e (whole file; commit 4cba156e, the Lax-Phillips margin: a negative result) :: RH.Plans.LPMargin.margin_pair_neg
-- (intake copy intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean; laid out at the pin as module Plans.Nov02.LPMargin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LPMargin_margin_pair_neg
import Definitions.Def_RH_LPMargin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic

namespace RH.LPMargin

section
open Complex
variable {ι : Type*} [Fintype ι]

/-- **The literal margin form is indefinite.**  For every `a > 0`, any two distinct resonance states
`k_0, k_1` give a zero-flux state `k_0 − k_1` with `Q_a < 0`.  No hypothesis on where the `w_i` lie
(beyond `Re > 0`): this is not RH-dependent. -/
@[blueprint "thm:rh-lpmargin-margin-pair-neg"]
theorem margin_pair_neg (a : ℝ) (ha : 0 < a) (w : Fin 2 → ℂ) (hw : ∀ i, 0 < (w i).re)
    (hne : w 0 ≠ w 1) : margin a w ![1, -1] < 0 := by p2m_exact_reverting @P2MW.S_RH_LPMargin_margin_pair_neg.solution

end

end RH.LPMargin
