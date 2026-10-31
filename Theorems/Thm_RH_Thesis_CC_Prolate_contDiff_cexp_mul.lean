-- GENERATED statement from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.contDiff_cexp_mul
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean; laid out at the pin as module Plans.Oct31.Prolate = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Prolate_contDiff_cexp_mul
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags

namespace RH.Thesis.CC.Prolate

open MeasureTheory Real Complex

@[blueprint "thm:thesis-cc-prolate-contdiff-cexp-mul"]
lemma contDiff_cexp_mul (c : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => cexp (c * (t : ℂ))) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Prolate_contDiff_cexp_mul.solution

end RH.Thesis.CC.Prolate
