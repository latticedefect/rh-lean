-- GENERATED statement from intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean@4cba156e (whole file; commit 4cba156e, the Lax-Phillips margin: a negative result) :: RH.Plans.LPMargin.margin_single
-- (intake copy intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean; laid out at the pin as module Plans.Nov02.LPMargin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LPMargin_margin_single
import Definitions.Def_RH_LPMargin
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.LPMargin

section
open Complex
variable {ι : Type*} [Fintype ι]

/-- **The diagonal of the margin form is RH, zero by zero**: on the single resonance state `k_j`,
`Q_a(k_j) = (Re w_j − a)/(2 Re w_j)`.  With `a = ¼` and `w_j = ρ/2` this vanishes exactly on the line. -/
@[blueprint "thm:rh-lpmargin-margin-single"]
theorem margin_single [DecidableEq ι] (a : ℝ) (w : ι → ℂ) (hw : ∀ i, 0 < (w i).re) (j : ι) :
    margin a w (Pi.single j 1) = ((w j).re - a) / (2 * (w j).re) := by p2m_exact_reverting @P2MW.S_RH_LPMargin_margin_single.solution

end

end RH.LPMargin
