-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.theorem_6_1_of_approx
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_theorem_6_1_of_approx
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

open MeasureTheory in
/-- If g is integrable on [0,1] and is the L1 limit of trigonometric polynomials ξ_n, each the even simple kernel generator of a positive semidefinite trigonometric-form matrix Q_n, and `ftOn01 g` is nonzero somewhere in each open half-plane, then every zero of `ftOn01 g` is real. -/
@[blueprint "thm:rh-connesvs-theorem-6-1-of-approx"]
theorem theorem_6_1_of_approx (N : ℕ → ℕ) (Q : ∀ n, Matrix (Idx (N n)) (Idx (N n)) ℝ)
    (a b : ∀ n, Idx (N n) → ℝ) (hform : ∀ n, IsTrigForm (N n) (Q n) (a n) (b n))
    (hQ : ∀ n, (Q n).PosSemidef) (ξ : ∀ n, Idx (N n) → ℝ) (hξ : ∀ n, Q n *ᵥ ξ n = 0)
    (hker : ∀ n, ∀ v : Idx (N n) → ℝ, Q n *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ n)
    (hξ0 : ∀ n, ξ n ≠ 0) (hev : ∀ n i, ξ n i.neg = ξ n i)
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 1)
    (hL1 : Tendsto (fun n => ∫ t in (0:ℝ)..1,
      ‖trigPoly (fun i : Idx (N n) => i.1) (ξ n) t - g t‖) atTop (𝓝 0))
    (hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ ftOn01 g z₁ ≠ 0) (hL : ∃ z₁ : ℂ, z₁.im < 0 ∧ ftOn01 g z₁ ≠ 0) :
    ∀ z : ℂ, ftOn01 g z = 0 → z.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_theorem_6_1_of_approx.solution

end

end RH.ConnesVS
