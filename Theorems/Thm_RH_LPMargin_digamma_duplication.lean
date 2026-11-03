-- GENERATED statement from intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean@4cba156e (whole file; commit 4cba156e, the Lax-Phillips margin: a negative result) :: RH.Plans.LPMargin.digamma_duplication
-- (intake copy intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean; laid out at the pin as module Plans.Nov02.LPMargin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LPMargin_digamma_duplication
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.LPMargin

section
open Complex
open Real

/-- **Legendre duplication for `ψ`**: `ψ(2z) = ½ψ(z) + ½ψ(z + ½) + log 2` for `Re z > 0`. -/
@[blueprint "thm:rh-lpmargin-digamma-duplication"]
theorem digamma_duplication {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma (2 * z) =
      Complex.digamma z / 2 + Complex.digamma (z + 1 / 2) / 2 + (Real.log 2 : ℂ) := by p2m_exact_reverting @P2MW.S_RH_LPMargin_digamma_duplication.solution

end

end RH.LPMargin
