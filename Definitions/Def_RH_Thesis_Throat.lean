-- GENERATED definitions from intake/raw/plans_2026-10-31/throat/ThroatGram.lean@9f5eb57 (namespace RH.Thesis.Throat) :: RH.Thesis.Throat.kPos, RH.Thesis.Throat.kNeg
-- (intake copy intake/raw/plans_2026-10-31/throat/ThroatGram.lean; laid out at the pin as module Plans.Oct31.ThroatGram = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Throat

open RH.Thesis MeasureTheory

noncomputable def kPos (τ : ℝ) : ℝ := max (archKernel τ) 0

noncomputable def kNeg (τ : ℝ) : ℝ := max (-archKernel τ) 0

end RH.Thesis.Throat
