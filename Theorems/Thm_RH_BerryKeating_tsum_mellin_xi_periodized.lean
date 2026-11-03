-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean@a5dbafdd (whole file; commit a5dbafdd, Berry-Keating on the throat: the generator, the Mellin spectrum, the semiclassical count) :: RH.Plans.BerryKeating.tsum_mellin_xi_periodized
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean; laid out at the pin as module Plans.Nov02.BerryKeating = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_tsum_mellin_xi_periodized
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BerryKeating

section
open Real MeasureTheory RH.Thesis.Throat

/-- The ground state dilated by every positive integer: `∑ₙ 𝓜(ξ(n·))(s) = 2^{1/4}/2 · Λ(s)` for `Re s > 1`. -/
@[blueprint "thm:rh-berrykeating-tsum-mellin-xi-periodized"]
theorem tsum_mellin_xi_periodized {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, mellin (fun u => ((xi (((n : ℝ) + 1) * u) : ℝ) : ℂ)) s =
      ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) / 2 * completedRiemannZeta s := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_tsum_mellin_xi_periodized.solution

end

end RH.BerryKeating
