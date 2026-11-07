-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean@1241520b (whole file; commit 1241520b, each rung of widen_core as one pointwise certificate for the kernel) :: RH.ZQSwitch.Rung.spectral_cos_ge
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean; laid out at the pin as module Plans.Nov07.RungMagic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_Rung_spectral_cos_ge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs

namespace RH.ZQSwitch.Rung

section
open MeasureTheory RH.Thesis

/-- A cosine at frequency `t ≥ log x` reads nothing on level-`x` windows (`x > 1`): `∫ ĝ² cos(τ t) = 0` over `τ > 0`, the endpoint `t = log x` included. Proof path: riemannHypothesis_of_widen_core (through widen_core) — the new prime's cosine at log(n+1) sits at the endpoint of level-(n+1) windows and reads nothing. -/
@[blueprint "thm:rh-zqswitch-rung-spectral-cos-ge"]
theorem spectral_cos_ge {x t : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (ht : Real.log x ≤ t) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * t) = 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_Rung_spectral_cos_ge.solution

end

end RH.ZQSwitch.Rung
