-- GENERATED definitions from intake/raw/plans_2026-11-08/kerr_superradiance/WardSpectral.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/kerr superradiance: WardSpectral) :: RH.WardSpectral.SpectralPositivity
-- (intake copy intake/raw/plans_2026-11-08/kerr_superradiance/WardSpectral.lean; laid out at the pin as module Plans.Nov08.KerrWardSpectral = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.WardSpectral

section
open MeasureTheory Complex RH.Thesis

/-- **Spectral positivity:** on photon-free windows the Weil form is an integral of squares at every level. -/
def SpectralPositivity : Prop :=
  ∀ x : ℝ, 1 < x → ∃ μ : Measure ℝ, ∃ F : (ℝ → ℝ) → ℝ → ℂ,
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → weilForm x g = ∫ τ, ‖F g τ‖ ^ 2 ∂μ

end

end RH.WardSpectral
