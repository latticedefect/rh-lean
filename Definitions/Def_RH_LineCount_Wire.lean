-- GENERATED definitions from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: rungM, RungDefinite, OAIZeroFree, CollapseRung, XiLine, arcW, arcLim, RH.LineCount.boxLo, RH.LineCount.boxHi, RH.LineCount.xi_ne_zero_somewhere, RH.LineCount.boxZeros, RH.LineCount.N, RH.LineCount.N₀, RH.LineCount.hardySeq, RH.Wire.boundaryMeasure, RH.Wire.wt
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Polya
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.Defs.Filter
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_rect
import Theorems.Thm_RH_Hardy_hardy_xiLine
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- The fold door's rung function `M_D(w) = ζ(w) ζ(w − D/2 + 1)` (copied from `fold_door/FoldDoor.lean`). -/
noncomputable def rungM (D : ℝ) (w : ℂ) : ℂ := riemannZeta w * riemannZeta (w - (D : ℂ) / 2 + 1)

end

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- No zero of `M_D` on its midpoint line `Re w = D/4`. -/
def RungDefinite (D : ℝ) : Prop := ∀ t : ℝ, rungM D ((D : ℂ) / 4 + t * I) ≠ 0

end

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

def OAIZeroFree : Prop := ∀ s : ℂ, (41999 / 48000 : ℝ) < s.re → riemannZeta s ≠ 0

end

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- Zero-free boundary at lattice rung `D`. -/
def CollapseRung (D : ℝ) : Prop := ∀ u : XiZeros, u.val.re ≤ 1 - 1 / D

end

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- The real function `Ξ(t) := Re ξ(½ + it)`. -/
noncomputable def XiLine (t : ℝ) : ℝ := (xi (1 / 2 + t * I)).re

end

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

open Real in
/-- One zero's Cauchy mass on `[−T, T]` at abscissa `σ`. -/
noncomputable def arcW (σ T : ℝ) (u : ℂ) : ℝ :=
  Real.arctan ((T - u.im) / (σ - u.re)) - Real.arctan ((-T - u.im) / (σ - u.re))

end

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- The pointwise boundary value of one zero's mass. -/
noncomputable def arcLim (T : ℝ) (u : ℂ) : ℝ :=
  if u.re = 1 / 2 then (if |u.im| < T then Real.pi else 0) else arcW (1 / 2) T u

end

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

/-- The lower-left and upper-right corners of the height-`T` box. -/
def boxLo (T : ℝ) : ℂ := -1 + (-T : ℝ) * I

end

end RH.LineCount

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

def boxHi (T : ℝ) : ℂ := 2 + (T : ℝ) * I

end

end RH.LineCount

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

theorem xi_ne_zero_somewhere : ∃ s, xi s ≠ 0 := by
  refine ⟨2, fun h => ?_⟩
  obtain ⟨-, -, h1⟩ := (xi_zero_iff 2).mp h
  norm_num at h1

end

end RH.LineCount

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

/-- The zeros of `ξ` in the height-`T` box, a finite set. -/
noncomputable def boxZeros (T : ℝ) : Finset ℂ :=
  (finite_zeros_rect xi_differentiable xi_ne_zero_somewhere (boxLo T) (boxHi T)).toFinset

end

end RH.LineCount

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

/-- `N(T)`: all zeros of `ξ` in the box, with multiplicity. -/
noncomputable def N (T : ℝ) : ℕ := ∑ ρ ∈ boxZeros T, analyticOrderNatAt xi ρ

end

end RH.LineCount

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

/-- `N₀(T)`: the zeros on the critical line, with multiplicity. -/
noncomputable def N₀ (T : ℝ) : ℕ := ∑ ρ ∈ (boxZeros T).filter (fun ρ => ρ.re = 1 / 2), analyticOrderNatAt xi ρ

end

end RH.LineCount

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

/-- Hardy's zeros, in increasing order: `t₀ > 0`, `t_{n+1} > t_n`, all with `ξ(½ + i t_n) = 0`. -/
noncomputable def hardySeq : ℕ → ℝ
  | 0 => Classical.choose (RH.Hardy.hardy_xiLine 0)
  | n + 1 => Classical.choose (RH.Hardy.hardy_xiLine (hardySeq n))

end

end RH.LineCount

namespace RH.Wire

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi
open RH.Thesis MeasureTheory

/-- The **boundary measure** of `Re ξ′/ξ` at `Re s = ½`: `μ₀ = π Σ_{ρ on the line} m_ρ δ_γ`
(the limit measure of `tendsto_poisson_count`). -/
noncomputable def boundaryMeasure : Measure ℝ :=
  Measure.sum fun u : XiZeros =>
    (if u.val.re = 1 / 2 then ENNReal.ofReal (Real.pi * xiDivisor u.val) else 0) • Measure.dirac u.val.im

end

end RH.Wire

namespace RH.Wire

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi
open RH.Thesis MeasureTheory

/-- The weight of one zero in `μ₀`. -/
noncomputable def wt (u : XiZeros) : ℝ := if u.val.re = 1 / 2 then Real.pi * xiDivisor u.val else 0

end

end RH.Wire
