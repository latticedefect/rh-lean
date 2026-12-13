-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/GenusHalfStep.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GenusHalfStep) :: RH.GluedGenus.toHalfStepFamily, RH.GluedGenus.ward_rank16_two, RH.GluedGenus.rank16Two, RH.GluedGenus.one_le_e8Neighbours, RH.GluedGenus.ward_rank8, RH.GluedGenus.rank8At
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GenusHalfStep.lean; laid out at the pin as module Plans.Dec12.GenusHalfStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Unique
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

namespace RH.GluedGenus

section
open YangMills

/-- The gluing of `G` at `p` as a half-step family, when every class has `q + 1` neighbours at `p` and the gluing is
reciprocal there: counts `nbr p`, masses `1 / |Aut|`. On the gluing picture this makes the genus at `p` the same kind
of object as a Brandt level. -/
noncomputable def toHalfStepFamily (G : GluedGenus) (p q : ℕ) (hward : ∀ i, ∑ j, G.nbr p i j = q + 1)
    (hbal : BalancedAt G p) : HalfStepFamily G.ι where
  q := q
  count := G.nbr p
  mass i := 1 / (G.aut i : ℝ)
  mass_pos i := by
    have := G.aut_pos i
    positivity
  ward := hward
  balance i j := by
    have hi : (0 : ℝ) < G.aut i := by exact_mod_cast G.aut_pos i
    have hj : (0 : ℝ) < G.aut j := by exact_mod_cast G.aut_pos j
    have h : (G.nbr p i j : ℝ) * G.aut j = G.nbr p j i * G.aut i := by exact_mod_cast hbal i j
    field_simp
    linarith

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open YangMills

/-- Every class of rank 16 has `32894 + 1` neighbours at 2. -/
theorem ward_rank16_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    ∀ i, ∑ j, (rank16 nbrOdd).nbr 2 i j = 32894 + 1 := by
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two, nbr16Two]

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open YangMills

/-- The rank-16 genus at 2 as a half-step family (`q + 1 = 32895`, masses `1 / |Aut (E8 ⊕ E8)|`, `1 / |Aut D16⁺|`). -/
noncomputable def rank16Two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : HalfStepFamily (Fin 2) :=
  toHalfStepFamily (rank16 nbrOdd) 2 32894 (ward_rank16_two nbrOdd) (balancedAt_rank16_two nbrOdd)

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open YangMills

/-- `E8` has at least one neighbour at every `p` (the term `p⁰`). -/
theorem one_le_e8Neighbours (p : ℕ) : 1 ≤ e8Neighbours p := by
  unfold e8Neighbours
  rw [Finset.sum_range_succ', pow_zero]
  exact Nat.le_add_right_of_le (Nat.le_add_left 1 _)

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open YangMills

/-- Every lattice of the rank-8 genus has `e8Neighbours p` neighbours at `p`. -/
theorem ward_rank8 (p : ℕ) : ∀ i, ∑ j, rank8.nbr p i j = (e8Neighbours p - 1) + 1 := by
  intro i
  have := one_le_e8Neighbours p
  simp only [Finset.univ_unique, Finset.sum_singleton]
  omega

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open YangMills

/-- The rank-8 genus at `p` as a half-step family (one class, `E8`). -/
noncomputable def rank8At (p : ℕ) : HalfStepFamily (Fin 1) :=
  toHalfStepFamily rank8 p (e8Neighbours p - 1) (ward_rank8 p)
    (fun i j => by rw [Subsingleton.elim i j])

end

end RH.GluedGenus
