-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.LineCount.riemannHypothesis_iff_poisson
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LineCount_riemannHypothesis_iff_poisson
import Definitions.Def_RH_LineCount_Wire
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

/-- The Riemann Hypothesis is equivalent to the Poisson boundary limit of the integral of Re xi'/xi over [-T, T] being pi*N(T) for every T > 0 avoiding on-line zero heights. Proof path: riemann_hypothesis_of_zeta_ne_zero (no zero of ζ with real part above 1/2 implies RH) — the equivalence of RH with: for all T > 0 avoiding on-line zero heights, the limit as σ → 1/2⁺ of ∫_{-T}^{T} Re ξ'/ξ equals π N(T). -/
@[blueprint "thm:rh-linecount-riemannhypothesis-iff-poisson"]
theorem riemannHypothesis_iff_poisson :
    _root_.RiemannHypothesis ↔ ∀ T : ℝ, 0 < T → (∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) →
      Tendsto (fun σ : ℝ => ∫ τ in (-T)..T, (logDeriv xi ((σ : ℂ) + τ * I)).re) (𝓝[>] (1 / 2))
        (𝓝 (Real.pi * N T)) := by p2m_exact_reverting @P2MW.S_RH_LineCount_riemannHypothesis_iff_poisson.solution

end

end RH.LineCount
