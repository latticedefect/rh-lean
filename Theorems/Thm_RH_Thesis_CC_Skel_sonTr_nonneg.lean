-- GENERATED statement from intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean@fec890b (namespace RH.Thesis.CC.Skel) :: RH.Thesis.CC.Skel.sonTr_nonneg
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean; laid out at the pin as module Plans.Oct31.Skeleton = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_sonTr_nonneg
import Definitions.Def_RH_Thesis_CC_Skel
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Thesis.CC.Skel

open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

@[blueprint "thm:thesis-cc-skel-sontr-nonneg"]
theorem sonTr_nonneg (g : ℝ → ℝ) : 0 ≤ (sonTr g).toReal := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_sonTr_nonneg.solution

end RH.Thesis.CC.Skel
