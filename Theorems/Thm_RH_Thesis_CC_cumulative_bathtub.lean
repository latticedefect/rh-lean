-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.cumulative_bathtub
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_cumulative_bathtub
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CC

open MeasureTheory Set
open MeasureTheory Real
variable {g : ℝ → ℝ} {a : ℝ}
variable {x : ℝ}
open MeasureTheory Real
open MeasureTheory Real Set
open MeasureTheory Real Set
open scoped ArithmeticFunction
open MeasureTheory Set

/-- **Cumulative (band-limited) bathtub inequality.**  `e ≥ 0`, `∫₀^∞ e = T`; `W ≥ φ j` on the cell
`(jδ, (j+1)δ]` for `j < J`, `W ≥ φ J` beyond `Jδ`; and the cumulative band bounds
`∫_{(0, jδ]} e ≤ θ j · T` (`1 ≤ j ≤ J`).  Then
`∫ W e ≥ φ J · T + Σ_{i<J} min(0, φ i − φ (i+1)) · θ (i+1) · T`. -/
@[blueprint "thm:thesis-cc-cumulative-bathtub"]
theorem cumulative_bathtub {W e : ℝ → ℝ} {δ T : ℝ} (hδ : 0 < δ) (J : ℕ) (φ θ : ℕ → ℝ)
    (he0 : ∀ τ, 0 ≤ e τ) (hint : IntegrableOn e (Ioi 0)) (hWe : IntegrableOn (fun τ => W τ * e τ) (Ioi 0))
    (hT : ∫ τ in Ioi 0, e τ = T)
    (hφ : ∀ j < J, ∀ τ ∈ Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ), φ j ≤ W τ)
    (hφJ : ∀ τ, (J : ℝ) * δ < τ → φ J ≤ W τ)
    (hband : ∀ j, 1 ≤ j → j ≤ J → ∫ τ in Ioc 0 ((j : ℝ) * δ), e τ ≤ θ j * T) :
    φ J * T + (∑ i ∈ Finset.range J, min 0 (φ i - φ (i + 1)) * θ (i + 1)) * T
      ≤ ∫ τ in Ioi 0, W τ * e τ := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_cumulative_bathtub.solution

end RH.Thesis.CC
