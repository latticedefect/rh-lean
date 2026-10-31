-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.step_bathtub
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_step_bathtub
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
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CC

open MeasureTheory Set

/-- **Step-function bathtub inequality.** `0 ≤ e ≤ E`; `W ≥ φ j` on the `j`-th cell `((jδ), ((j+1)δ)]`
(`j < J`), `W ≥ φ J` beyond `Jδ`, and `φ j ≤ φ J`.  Then
`∫ W e ≥ φ J ∫ e − E δ Σ_{j<J} (φ J − φ j)`. -/
@[blueprint "thm:thesis-cc-step-bathtub"]
theorem step_bathtub {W e : ℝ → ℝ} {E δ : ℝ} (hδ : 0 < δ) (J : ℕ) (φ : ℕ → ℝ)
    (he0 : ∀ τ, 0 ≤ e τ) (heE : ∀ τ, e τ ≤ E)
    (hint : IntegrableOn e (Ioi 0)) (hWe : IntegrableOn (fun τ => W τ * e τ) (Ioi 0))
    (hφ : ∀ j < J, ∀ τ ∈ Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ), φ j ≤ W τ)
    (hφJ : ∀ τ, (J : ℝ) * δ < τ → φ J ≤ W τ)
    (hmono : ∀ j < J, φ j ≤ φ J) :
    φ J * (∫ τ in Ioi 0, e τ) - E * δ * ∑ j ∈ Finset.range J, (φ J - φ j)
      ≤ ∫ τ in Ioi 0, W τ * e τ := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_step_bathtub.solution

end RH.Thesis.CC
