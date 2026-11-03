-- GENERATED statement from intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean@4cba156e (whole file; commit 4cba156e, the Lax-Phillips margin: a negative result) :: RH.Plans.LPMargin.margin_line
-- (intake copy intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean; laid out at the pin as module Plans.Nov02.LPMargin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LPMargin_margin_line
import Definitions.Def_RH_LPMargin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.LPMargin

section
open Complex
variable {ι : Type*} [Fintype ι]

/-- **On the unitary-zero line the margin form has no diagonal.**  For resonances `w_j = ¼ + i δ_j`
and real coefficients `c`, with `u_{ij} = 2(δ_i − δ_j)` (the difference of the ordinates `γ`),
`Q_{1/4}(Σ c_j k_j) = ½ Σ_{i,j} c_i c_j u_{ij}²/(1 + u_{ij}²)`.
The kernel vanishes at `u = 0`, so the diagonal `Σ c_j²` (the Weil form) does not occur. -/
@[blueprint "thm:rh-lpmargin-margin-line"]
theorem margin_line (δ c : ι → ℝ) :
    margin (1 / 4) (fun j => (1 / 4 : ℂ) + (δ j : ℂ) * Complex.I) (fun j => (c j : ℂ)) =
      (1 / 2) * ∑ i, ∑ j, c i * c j * (4 * (δ i - δ j) ^ 2 / (1 + 4 * (δ i - δ j) ^ 2)) := by p2m_exact_reverting @P2MW.S_RH_LPMargin_margin_line.solution

end

end RH.LPMargin
