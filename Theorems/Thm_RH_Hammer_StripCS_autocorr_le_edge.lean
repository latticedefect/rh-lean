-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/StripCS.lean@c7492c41 (whole file; commit c7492c41, autocorrelation bounded by edge-strip mass) :: RH.Plans.Hammer.StripCS.autocorr_le_edge
-- (intake copy intake/raw/plans_2026-11-05/hammer/StripCS.lean; laid out at the pin as module Plans.Nov05.Hammer.StripCS = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_StripCS_autocorr_le_edge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Interval.Set.Defs

namespace RH.Hammer.StripCS

section
open RH.Thesis MeasureTheory

/-- **Strip Cauchy–Schwarz.** For an even window supported in `[-a, a]` and a shift `t`, the autocorrelation at `t` is at
most the window's mass in the edge strip `E = [t - a, a]`: the only overlap of `g` and `g(· + t)`. -/
@[blueprint "thm:rh-hammer-stripcs-autocorr-le-edge"]
theorem autocorr_le_edge {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (t : ℝ) :
    |autocorr g t| ≤ ∫ v, Set.indicator (Set.Icc (t - Real.log x / 2) (Real.log x / 2)) (fun v => g v ^ 2) v := by p2m_exact_reverting @P2MW.S_RH_Hammer_StripCS_autocorr_le_edge.solution

end

end RH.Hammer.StripCS
