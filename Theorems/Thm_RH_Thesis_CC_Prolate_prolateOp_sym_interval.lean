-- GENERATED statement from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.prolateOp_sym_interval
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean; laid out at the pin as module Plans.Oct31.Prolate = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Prolate_prolateOp_sym_interval
import Definitions.Def_RH_Thesis_CC_Prolate
import Mathlib.Analysis.Calculus.ContDiff.Defs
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags

namespace RH.Thesis.CC.Prolate

open MeasureTheory Real Complex

/-- **`W_λ` commutes with the time-limiting projection `P_λ`** (in form sense): for *all* smooth `f, g` (no boundary
condition), `∫_{−λ}^{λ} (W f) g = ∫_{−λ}^{λ} f (W g)`, because the weight `λ² − x²` kills the boundary terms. -/
@[blueprint "thm:thesis-cc-prolate-prolateop-sym-interval"]
theorem prolateOp_sym_interval (l : ℝ) {f g : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ x in (-l)..l, prolateOp l f x * g x = ∫ x in (-l)..l, f x * prolateOp l g x := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Prolate_prolateOp_sym_interval.solution

end RH.Thesis.CC.Prolate
