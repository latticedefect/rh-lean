-- GENERATED definitions from intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean@0c7dfaf9f (whole file; commit 0c7dfaf9f, plans 2026-11-19/flt ramanujan: RamanujanFromWeil) :: RH.FLTRamanujan.esQuad, RH.FLTRamanujan.realPoly, RH.FLTRamanujan.familyOf
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean; laid out at the pin as module Plans.Nov19.RamanujanFromWeil = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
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
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.PNat.Defs
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.RingTheory.Polynomial.Resultant.Basic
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

namespace RH.FLTRamanujan

section
open Polynomial Matrix

/-- `X² − Y X + ℓ` over `ℤ[Y]`: the Eichler–Shimura quadratic with `T_ℓ` as the variable `Y`. -/
noncomputable def esQuad (ℓ : ℕ) : (ℤ[X])[X] := X ^ 2 - C (X : ℤ[X]) * X + C (C (ℓ : ℤ))

end

end RH.FLTRamanujan

namespace RH.FLTRamanujan

section
open Polynomial Matrix

/-- The resultant in `X` of `P(X)` and `X² − Y X + ℓ`: a polynomial in `Y` that `T_ℓ` satisfies whenever its Frobenius
satisfies `P` and the Eichler–Shimura relation. -/
noncomputable def realPoly (P : ℤ[X]) (ℓ : ℕ) : ℤ[X] :=
  (P.map (C : ℤ →+* ℤ[X])).resultant (esQuad ℓ) P.natDegree 2

end

end RH.FLTRamanujan

namespace RH.FLTRamanujan

section
open Polynomial Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The half-step family of a weighted-symmetric Hecke matrix.** A nonnegative integer matrix `T` with column sums
`ℓ + 1` and `w i T i j = w j T j i` for positive weights `w`: count `Tᵀ`, mass `1/w`. On the proof path: FLT's
supersingular matrices `T₂ ℓ` at level `M q'` with the place widths `wV`
(`CerednikDrinfeld.exists_cartierAnchors_degeneracyDuality_jZero_ssPlaces_correspondence_arithFrobC_restrictAlong_placeWidthChar`)
are such a matrix at every prime `ℓ ∤ M q'`. -/
noncomputable def familyOf (ℓ : ℕ) (T : Matrix ι ι ℤ) (hT : ∀ i j, 0 ≤ T i j) (w : ι → ℕ+)
    (hsymm : ∀ i j, (w i : ℤ) * T i j = (w j : ℤ) * T j i) (hcol : ∀ i, ∑ j, T j i = (ℓ : ℤ) + 1) :
    YangMills.HalfStepFamily ι where
  q := ℓ
  count i j := (T j i).toNat
  mass i := 1 / ((w i : ℕ) : ℝ)
  mass_pos i := by positivity
  ward i := by
    have h := hcol i
    have e : ((∑ j, (T j i).toNat : ℕ) : ℤ) = ∑ j, T j i := by
      push_cast; exact Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (hT j i)
    omega
  balance i j := by
    have e1 : (((T j i).toNat : ℕ) : ℝ) = (T j i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hT j i)
    have e2 : (((T i j).toNat : ℕ) : ℝ) = (T i j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hT i j)
    rw [e1, e2]
    have hs : ((w i : ℕ) : ℝ) * (T i j : ℝ) = ((w j : ℕ) : ℝ) * (T j i : ℝ) := by exact_mod_cast hsymm i j
    have hwi : (0 : ℝ) < ((w i : ℕ) : ℝ) := by positivity
    have hwj : (0 : ℝ) < ((w j : ℕ) : ℝ) := by positivity
    field_simp
    linarith

end

end RH.FLTRamanujan
