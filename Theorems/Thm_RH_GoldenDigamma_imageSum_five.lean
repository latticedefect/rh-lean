-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.imageSum_five
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_imageSum_five
import Definitions.Def_RH_Lattice_GoldenDigamma
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- The order-5 image sum is an explicit sum over the golden harmonics $\varphi^{-1}/2$ (twice) and $-\varphi/2$ (twice). -/
@[blueprint "thm:rh-goldendigamma-imagesum-five"]
lemma imageSum_five (x : ℝ) :
    imageSum 5 x = (1/5) * (2 * (Real.cosh (x/2) / (Real.cosh x - φ⁻¹ / 2))
      + 2 * (Real.cosh (x/2) / (Real.cosh x - (-(φ / 2))))) := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_imageSum_five.solution

end

end RH.GoldenDigamma
