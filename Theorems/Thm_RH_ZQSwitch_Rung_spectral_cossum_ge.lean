-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean@1241520b (whole file; commit 1241520b, each rung of widen_core as one pointwise certificate for the kernel) :: RH.ZQSwitch.Rung.spectral_cossum_ge
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean; laid out at the pin as module Plans.Nov07.RungMagic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_Rung_spectral_cossum_ge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs

namespace RH.ZQSwitch.Rung

section
open MeasureTheory RH.Thesis

/-- A finite sum of cosines at frequencies `≥ log x` reads nothing on level-`x` windows. Proof path: riemannHypothesis_of_widen_core (through widen_core) — the cosines of a rung certificate read nothing on level-(n+1) windows. -/
@[blueprint "thm:rh-zqswitch-rung-spectral-cossum-ge"]
theorem spectral_cossum_ge {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) {N : ℕ} (d s : Fin N → ℝ)
    (hs : ∀ j, Real.log x ≤ s j) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ∑ j, d j * Real.cos (τ * s j) = 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_Rung_spectral_cossum_ge.solution

end

end RH.ZQSwitch.Rung
