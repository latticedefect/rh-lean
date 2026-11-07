-- GENERATED definitions from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.Dp, ConnesVS.Ppoly, ConnesVS.trigPoly, ConnesVS.trigFT, ConnesVS.Idx, ConnesVS.Idx.neg, ConnesVS.IsTrigForm, ConnesVS.ftOn01, ConnesVS.hk, ConnesVS.ftl2, ConnesVS.SpecialQ, ConnesVS.trunc, ConnesVS.extZ
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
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
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator `D' w = x∘w - (∑ w)·(x∘ξ)` of Connes--van Suijlekom (Lemma 5.2). -/
def Dp (x ξ : ι → ℝ) (w : ι → ℝ) : ι → ℝ := x * w - (∑ i, w i) • (x * ξ)

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P(s) = ∑_k ξ_k ∏_{j≠k} (x_j - s)` (Theorem 5.6 (i)); with `x_j = j` this is the paper's polynomial. -/
def Ppoly (x ξ : ι → ℝ) (s : ℂ) : ℂ :=
  ∑ k, (ξ k : ℂ) * ∏ j ∈ univ.erase k, ((x j : ℂ) - s)

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Complex in
/-- `ξ(t) = ∑ ξ_i e^{2π i k_i t}` on `[0,1]` (the paper's `ξ(x) = ∑ ξ_k exp(2πikx)`). -/
noncomputable def trigPoly (k : ι → ℤ) (ξ : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i, (ξ i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (t : ℂ))

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Complex in
/-- `ξ̂(z) = ∫₀¹ ξ(t) e^{-izt} dt` (Fourier transform of `ξ` on `[0,1]`, zero elsewhere). -/
noncomputable def trigFT (k : ι → ℤ) (ξ : ι → ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, trigPoly k ξ t * Complex.exp (-(Complex.I * z * (t : ℂ)))

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The index set `{-N, …, N} ⊂ ℤ` of the trigonometric basis `U_n`. -/
abbrev Idx (N : ℕ) : Type := {i : ℤ // i ∈ Finset.Icc (-(N : ℤ)) N}

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `γ : e_j ↦ e_{-j}`. -/
def Idx.neg {N : ℕ} (i : Idx N) : Idx N :=
  ⟨-i.1, by have := i.2; simp only [Finset.mem_Icc] at this ⊢; omega⟩

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Proposition 4.2 (the special form).**  A matrix on `{-N,…,N}` of the form
`q_{ii} = a_i`, `q_{ij} = (b_i - b_j)/(i - j)`, with `a_{-i} = a_i`, `b_{-i} = -b_i`. -/
structure IsTrigForm (N : ℕ) (Q : Matrix (Idx N) (Idx N) ℝ) (a b : Idx N → ℝ) : Prop where
  diag : ∀ i, Q i i = a i
  off : ∀ i j, i ≠ j → Q i j = (b i - b j) / ((i.1 : ℝ) - (j.1 : ℝ))
  a_even : ∀ i, a i.neg = a i
  b_odd : ∀ i, b i.neg = - b i

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

open MeasureTheory in
/-- The Fourier transform on `[0,1]` of an arbitrary integrable `g`. -/
noncomputable def ftOn01 (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, g t * Complex.exp (-(Complex.I * z * (t : ℂ)))

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- The kernel `h_z(k) = (e^{-iz} - 1)/(i(2πk - z))`, i.e. `∫₀¹ e^{2πikt} e^{-izt} dt`. -/
noncomputable def hk (z : ℂ) (k : ℤ) : ℂ :=
  (Complex.exp (-(Complex.I * z)) - 1) / (Complex.I * (2 * Real.pi * (k : ℂ) - z))

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- The Fourier transform on `[0,1]` of the `L²` function with coefficient sequence `ξ ∈ ℓ²(ℤ)`. -/
noncomputable def ftl2 (ξ : ℤ → ℝ) (z : ℂ) : ℂ := ∑' k : ℤ, (ξ k : ℂ) * hk z k

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- The matrix of a bi-infinite form `q` has the special form of Prop. 4.1/4.2. -/
structure SpecialQ (q : ℤ → ℤ → ℝ) (a b : ℤ → ℝ) : Prop where
  diag : ∀ n, q n n = a n
  off : ∀ m n, m ≠ n → q m n = (b m - b n) / ((m : ℝ) - (n : ℝ))
  a_even : ∀ n, a (-n) = a n
  b_odd : ∀ n, b (-n) = - b n

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- The truncation `Q_N` of `q` to `{-N,…,N}` (the matrix of the restriction of the form to `E_N`). -/
def trunc (q : ℤ → ℤ → ℝ) (N : ℕ) : Matrix (Idx N) (Idx N) ℝ := fun i j => q i.1 j.1

end

end RH.ConnesVS

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- Extension by zero of a vector on `{-N,…,N}` to a sequence on `ℤ`. -/
noncomputable def extZ {N : ℕ} (v : Idx N → ℝ) : ℤ → ℝ :=
  fun k => if h : k ∈ Finset.Icc (-(N : ℤ)) N then v ⟨k, h⟩ else 0

end

end RH.ConnesVS
