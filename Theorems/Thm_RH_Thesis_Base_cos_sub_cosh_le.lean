-- GENERATED statement from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.cos_sub_cosh_le
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean; laid out at the pin as module Plans.Oct31.BaseCase = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Base_cos_sub_cosh_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Base

open MeasureTheory Real

@[blueprint "thm:thesis-base-cos-sub-cosh-le"]
lemma cos_sub_cosh_le {a T τ w : ℝ} (ha1 : a ≤ 1) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hw : |w| ≤ a) :
    |Real.cos (τ * w) - Real.cosh (w / 2)| ≤ (T ^ 2 / 2 + 1 / 4) * a ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Base_cos_sub_cosh_le.solution

end RH.Thesis.Base
