-- GENERATED statement from intake/raw/plans_2026-10-31/connes_consani/Prolate.lean@fec890b (namespace RH.Thesis.CC.Prolate) :: RH.Thesis.CC.Prolate.kernel_miracle
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Prolate.lean; laid out at the pin as module Plans.Oct31.Prolate = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Prolate_kernel_miracle
import Definitions.Def_RH_Thesis_CC_Prolate
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.CC.Prolate

open MeasureTheory Real Complex

/-- **The Slepian miracle at the level of the kernel**: `W_x e^{−2πixy} = W_y e^{−2πixy}`. -/
@[blueprint "thm:thesis-cc-prolate-kernel-miracle"]
theorem kernel_miracle (l x y : ℝ) :
    prolateOp l (fun t : ℝ => cexp ((-(2 * π * I * y)) * (t : ℂ))) x
      = prolateOp l (fun t : ℝ => cexp ((-(2 * π * I * x)) * (t : ℂ))) y := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Prolate_kernel_miracle.solution

end RH.Thesis.CC.Prolate
