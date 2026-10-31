-- GENERATED statement from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.prolateOp_cexp
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean; laid out at the pin as module Plans.Oct31.Prolate = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Prolate_prolateOp_cexp
import Definitions.Def_RH_Thesis_CC_Prolate
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.CC.Prolate

open MeasureTheory Real Complex

/-- `W` on a complex exponential. -/
@[blueprint "thm:thesis-cc-prolate-prolateop-cexp"]
theorem prolateOp_cexp (l : ℝ) (c : ℂ) (x : ℝ) :
    prolateOp l (fun t : ℝ => cexp (c * (t : ℂ))) x
      = ((((x ^ 2 - l ^ 2 : ℝ)) : ℂ) * c ^ 2 + ((2 * x : ℝ) : ℂ) * c + (((2 * π * l * x) ^ 2 : ℝ) : ℂ))
          * cexp (c * (x : ℂ)) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Prolate_prolateOp_cexp.solution

end RH.Thesis.CC.Prolate
