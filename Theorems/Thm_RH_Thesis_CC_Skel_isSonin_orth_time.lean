-- GENERATED statement from intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean@fec890b (namespace RH.Thesis.CC.Skel) :: RH.Thesis.CC.Skel.isSonin_orth_time
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean; laid out at the pin as module Plans.Oct31.Skeleton = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_isSonin_orth_time
import Definitions.Def_RH_Thesis_CC_Skel
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Thesis.CC.Skel

open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

/-- orthogonal to everything supported in `[-l, l]` (the range of the time-limiting projection `P_l`). -/
@[blueprint "thm:thesis-cc-skel-issonin-orth-time"]
theorem isSonin_orth_time {l : ℝ} {ξ : SchwartzMap ℝ ℂ} (hξ : IsSonin l ξ) (η : SchwartzMap ℝ ℂ)
    (hη : ∀ x, l < |x| → η x = 0) : ∫ x, inner ℂ (η x) (ξ x) = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_isSonin_orth_time.solution

end RH.Thesis.CC.Skel
