-- GENERATED definitions from intake/raw/plans_2026-11-01/specz_examples/SpecGraphExamples.lean@08df6aaa (whole file; commit 08df6aaa, SpecGraph sanity examples) :: RH.Paths.SpecZ.Examples.SpecGraph, RH.Paths.SpecZ.Examples.B167, RH.Paths.SpecZ.Examples.m167, RH.Paths.SpecZ.Examples.Q167, RH.Paths.SpecZ.Examples.N167R, RH.Paths.SpecZ.Examples.sqrtD, RH.Paths.SpecZ.Examples.S167, RH.Paths.SpecZ.Examples.U167, RH.Paths.SpecZ.Examples.twoK4, RH.Paths.SpecZ.Examples.Q_twoK4, RH.Paths.SpecZ.Examples.v_twoK4, RH.Paths.SpecZ.Examples.Q_167_bad, RH.Paths.SpecZ.Examples.gold2, RH.Paths.SpecZ.Examples.oneK4, RH.Paths.SpecZ.Examples.Q_oneK4
-- (intake copy intake/raw/plans_2026-11-01/specz_examples/SpecGraphExamples.lean; laid out at the pin as module Plans.Nov01.SpecGraphExamples = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.IsEmpty.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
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
import Vendor.Nov01.Ramanujan167

namespace RH.Paths.SpecZ.Examples

section
open Matrix

/-- **The graph specification.** A real inner product space `H` and a linear `U : (n → ℝ) → H` with
`vᵀ Q v = ‖U v‖²` on every photon-free `v` (`c · v = 0`). Same shape as `SpecZCohomology`. -/
structure SpecGraph {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (c : n → ℝ) where
  H : Type
  [ng : NormedAddCommGroup H]
  [ips : InnerProductSpace ℝ H]
  U : (n → ℝ) →ₗ[ℝ] H
  form_eq_norm : ∀ v : n → ℝ, c ⬝ᵥ v = 0 → v ⬝ᵥ (Q *ᵥ v) = ‖U v‖ ^ 2

attribute [instance] SpecGraph.ng SpecGraph.ips

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix
open RH.Thesis.Ramanujan167

/-- The real Brandt matrix `B₂(167)`. -/
def B167 : Matrix (Fin 15) (Fin 15) ℝ := brandt167.map (Int.cast : ℤ → ℝ)

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix
open RH.Thesis.Ramanujan167

/-- The Eichler mass vector, the photon `c` (the form is mass-weighted). -/
def m167 : Fin 15 → ℝ := fun i => (mass167 i : ℝ)

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix
open RH.Thesis.Ramanujan167

/-- The Ramanujan form `Q = 83 · M (8 − B²)`, `M = diag(mass)`. -/
noncomputable def Q167 : Matrix (Fin 15) (Fin 15) ℝ :=
  (83 : ℝ) • (diagonal m167 * ((8 : ℝ) • 1 - B167 * B167))

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix
open RH.Thesis.Ramanujan167

/-- The completed form `N = Q + m mᵀ`, as a real matrix. -/
noncomputable def N167R : Matrix (Fin 15) (Fin 15) ℝ := Q167 + vecMulVec m167 m167

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix
open RH.Thesis.Ramanujan167

/-- The square roots of the pivots (real). -/
noncomputable def sqrtD : Fin 15 → ℝ := fun i => Real.sqrt (D167 i : ℝ)

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix
open RH.Thesis.Ramanujan167

/-- The factor `S = diag(√D) · L167ᵀ`, so that `N = Sᵀ S`. -/
noncomputable def S167 : Matrix (Fin 15) (Fin 15) ℝ :=
  diagonal sqrtD * (L167.map (Rat.cast : ℚ → ℝ))ᵀ

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix
open RH.Thesis.Ramanujan167

/-- `U v = (√D) · L167ᵀ · v`, into `EuclideanSpace ℝ (Fin 15)`. -/
noncomputable def U167 : (Fin 15 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 15) :=
  (WithLp.linearEquiv 2 ℝ (Fin 15 → ℝ)).symm.toLinearMap ∘ₗ Matrix.mulVecLin S167

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix

/-- (a) Two disjoint copies of `K₄` (3-regular on 8 vertices): adjacency within a block of four. -/
def twoK4 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => if i ≠ j ∧ i.val / 4 = j.val / 4 then 1 else 0

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix

/-- `Q = 8 − B²`, the Ramanujan form for `k = 3` (`λ² ≤ 4(k − 1) = 8`). -/
def Q_twoK4 : Matrix (Fin 8) (Fin 8) ℤ := (8 : ℤ) • 1 - twoK4 * twoK4

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix

/-- The photon is the all-ones vector; the photon-free `v = (1,1,1,1,−1,−1,−1,−1)` is an eigenvector of eigenvalue `3`. -/
def v_twoK4 : Fin 8 → ℤ := ![1, 1, 1, 1, -1, -1, -1, -1]

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix

open RH.Thesis.Ramanujan167 in
/-- (b) The 167 Brandt form with the Ramanujan bound `8` replaced by `1`: `M (1 − B²)`. -/
def Q_167_bad : Matrix (Fin 15) (Fin 15) ℤ :=
  diagonal mass167 * ((1 : ℤ) • 1 - brandt167 * brandt167)

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix

/-- The golden vector `e₇ − e₈` (mass-orthogonal: both masses are `6`). -/
def gold2 : Fin 15 → ℤ := Pi.single 7 1 - Pi.single 8 1

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix

/-- A single `K₄` (3-regular on 4 vertices; `B = J − I`). -/
def oneK4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => if i ≠ j then 1 else 0

end

end RH.Paths.SpecZ.Examples

namespace RH.Paths.SpecZ.Examples

section
open Matrix

/-- `Q = 8 − B²` for a single `K₄`. -/
def Q_oneK4 : Matrix (Fin 4) (Fin 4) ℤ := (8 : ℤ) • 1 - oneK4 * oneK4

end

end RH.Paths.SpecZ.Examples
