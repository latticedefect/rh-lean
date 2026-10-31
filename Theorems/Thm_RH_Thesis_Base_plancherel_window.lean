-- GENERATED statement from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.plancherel_window
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean; laid out at the pin as module Plans.Oct31.BaseCase = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Base_plancherel_window
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs

namespace RH.Thesis.Base

open RH.Thesis MeasureTheory Real

/-- **Plancherel in the window normalisation**: `∫₀^∞ ĝ(τ)² dτ = π ∫ g²`. -/
@[blueprint "thm:thesis-base-plancherel-window"]
theorem plancherel_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 = π * ∫ w, g w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Base_plancherel_window.solution

end RH.Thesis.Base
