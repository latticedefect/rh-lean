import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import WilsonCycles

/-!
# From walk counts to the determinant: the Faddeev–LeVerrier recursion is the characteristic polynomial

The thesis (`intake/raw/thesis_lean_framework/Framework/Brandt/WalkCountsToDeterminant.lean`) computes the
characteristic polynomial and the determinant of the Brandt matrix `B₂(167)` from its walk counts `p_k = Tr(B^k)` by
Newton's identities, run as list arithmetic (`newtonStep`, `elemList`), and lists as open the statement that this
recursion returns the determinant of the matrix (`open:fl-equals-det-bridge`). This file proves it, for every square
matrix over `ℚ`, from `RH.IharaKM.charpolyRev_newton`.

* `esym M k`: the `k`-th elementary symmetric function of the eigenvalues, read off `det(1 − X M) = Σ (−1)^k e_k X^k`
  without eigenvalues; `esym_zero`, `esym_card` (`e_n = det M`).
* `newton_esym`: Newton's identities in the Faddeev–LeVerrier form, over any commutative ring.
* `newtonStep`, `elemList`: the thesis's two definitions, copied verbatim.
* `elemList_traces`: on the list of traces `Tr M, …, Tr M^n` the recursion returns `[e_0, …, e_n]`;
  `elemList_getLast`: its last entry is `det M`; `det_eq_of_traces_eq`: the traces of the first `n` powers fix the
  determinant.
* `elem167`, `det_of_walkCounts167`: the thesis's fifteen walk counts give `e = [1, 4, −17, …, −27]`, so a `15 × 15`
  rational matrix with those traces has determinant `−27`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.WalkCounts

open Matrix Finset Polynomial

section General

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-th elementary symmetric function of the eigenvalues of `M`, defined without eigenvalues as `(−1)^k` times
the coefficient of `X^k` in `det(1 − X M)`. The quantities the Faddeev–LeVerrier recursion computes. -/
def esym (M : Matrix ι ι R) (k : ℕ) : R := (-1) ^ k * M.charpolyRev.coeff k

/-- `e_0 = 1`. -/
theorem esym_zero (M : Matrix ι ι R) : esym M 0 = 1 := by
  simp [esym, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]

/-- `e_n = det M` for an `n × n` matrix: the last elementary symmetric function is the determinant. -/
theorem esym_card (M : Matrix ι ι R) : esym M (Fintype.card ι) = M.det := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · rw [esym, ← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
      Polynomial.revAt_le le_rfl, Nat.sub_self]
    exact (Matrix.det_eq_sign_charpoly_coeff M).symm

/-- Newton's identities in the Faddeev–LeVerrier form:
`(k + 1) e_{k+1} = Σ_{i ≤ k} (−1)^i e_{k−i} Tr(M^{i+1})`, over any commutative ring. From
`RH.IharaKM.charpolyRev_newton`. -/
theorem newton_esym (M : Matrix ι ι R) (k : ℕ) :
    ((k : R) + 1) * esym M (k + 1) =
      ∑ i ∈ range (k + 1), (-1) ^ i * esym M (k - i) * trace (M ^ (i + 1)) := by
  have h := RH.IharaKM.charpolyRev_newton M k
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => M.charpolyRev.coeff a * trace (M ^ (b + 1)))] at h
  have h2 : ∑ i ∈ range (k + 1), (-1 : R) ^ i * esym M (k - i) * trace (M ^ (i + 1)) =
      (-1) ^ k * ∑ a ∈ range (k + 1), M.charpolyRev.coeff a * trace (M ^ (k - a + 1)) := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ k := by
      have := Finset.mem_range.mp ha
      omega
    have e1 : k + 1 - 1 - a = k - a := by omega
    have e2 : k - (k - a) = a := by omega
    have hs : (-1 : R) ^ (k - a) * (-1) ^ a = (-1) ^ k := by
      rw [← pow_add]
      congr 1
      omega
    rw [e1, e2, esym]
    linear_combination (M.charpolyRev.coeff a * trace (M ^ (k - a + 1))) * hs
  rw [h2, esym]
  linear_combination (-(-1 : R) ^ k) * h

end General

section Lists

/-- One step of the recursion, verbatim from the thesis's `Framework.Brandt.newtonStep`: from the power sums
`p = [p₁, …, pₙ]` and `acc = [e₀, …, e_{k−1}]`, append `e_k = (1/k) Σ_{i < k} (−1)^i e_{k−1−i} p_{i+1}`. -/
def newtonStep (p : List ℚ) (acc : List ℚ) (kIdx : ℕ) : List ℚ :=
  let k := kIdx + 1
  let terms := (List.range k).map (fun i => (-1 : ℚ) ^ i * acc.getD (k - 1 - i) 0 * p.getD i 0)
  acc ++ [terms.sum / (k : ℚ)]

/-- The recursion end to end, verbatim from the thesis's `Framework.Brandt.elemList`: from `[p₁, …, pₙ]` to
`[e₀, …, eₙ]`. -/
def elemList (p : List ℚ) : List ℚ :=
  (List.range p.length).foldl (newtonStep p) [1]

variable {n : ℕ}

/-- The walk counts of a matrix: the traces of its first `n` powers. -/
def traces (M : Matrix (Fin n) (Fin n) ℚ) : List ℚ := (List.range n).map fun i => trace (M ^ (i + 1))

/-- The list `[e_0, …, e_m]` of the matrix. -/
def esymList (M : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) : List ℚ := (List.range (m + 1)).map fun k => esym M k

/-- A sum over a mapped range, as a finite sum. -/
theorem list_sum_range (f : ℕ → ℚ) (m : ℕ) : ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- One step of the recursion on the true lists: from `[e_0, …, e_j]` and the traces it appends `e_{j+1}`. -/
theorem newtonStep_esymList (M : Matrix (Fin n) (Fin n) ℚ) (j : ℕ) (hj : j < n) :
    newtonStep (traces M) (esymList M j) j = esymList M (j + 1) := by
  have hterms : (List.range (j + 1)).map
      (fun i => (-1 : ℚ) ^ i * (esymList M j).getD (j + 1 - 1 - i) 0 * (traces M).getD i 0) =
      (List.range (j + 1)).map (fun i => (-1 : ℚ) ^ i * esym M (j - i) * trace (M ^ (i + 1))) := by
    apply List.map_congr_left
    intro i hi
    have hi' : i < j + 1 := List.mem_range.mp hi
    have h1 : (esymList M j).getD (j + 1 - 1 - i) 0 = esym M (j - i) := by
      have : j - i < j + 1 := by omega
      simp [esymList, this]
    have h2 : (traces M).getD i 0 = trace (M ^ (i + 1)) := by
      have : i < n := by omega
      simp [traces, this]
    rw [h1, h2]
  have hval : ((List.range (j + 1)).map
      (fun i => (-1 : ℚ) ^ i * esym M (j - i) * trace (M ^ (i + 1)))).sum / ((j + 1 : ℕ) : ℚ) = esym M (j + 1) := by
    rw [list_sum_range, ← newton_esym]
    have : ((j : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  show esymList M j ++ [((List.range (j + 1)).map
      (fun i => (-1 : ℚ) ^ i * (esymList M j).getD (j + 1 - 1 - i) 0 * (traces M).getD i 0)).sum / ((j + 1 : ℕ) : ℚ)] =
    esymList M (j + 1)
  rw [hterms, hval, esymList, esymList, List.range_succ (n := j + 1), List.map_append]
  rfl

/-- After `j ≤ n` steps the recursion holds `[e_0, …, e_j]`. -/
theorem foldl_newtonStep (M : Matrix (Fin n) (Fin n) ℚ) (j : ℕ) (hj : j ≤ n) :
    (List.range j).foldl (newtonStep (traces M)) [1] = esymList M j := by
  induction j with
  | zero => simp [esymList, esym_zero]
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp [newtonStep_esymList M j (by omega)]

/-- **The bridge.** On the walk counts `Tr M, …, Tr M^n` of an `n × n` rational matrix, the Faddeev–LeVerrier recursion
returns `[e_0, …, e_n]`, the coefficients of the characteristic polynomial up to sign. -/
theorem elemList_traces (M : Matrix (Fin n) (Fin n) ℚ) : elemList (traces M) = esymList M n := by
  have hl : (traces M).length = n := by simp [traces]
  rw [elemList, hl]
  exact foldl_newtonStep M n le_rfl

/-- The last entry the recursion returns is the determinant: the thesis's `open:fl-equals-det-bridge`. -/
theorem elemList_getLast (M : Matrix (Fin n) (Fin n) ℚ) : (elemList (traces M)).getLast! = M.det := by
  have h := esym_card M
  rw [Fintype.card_fin] at h
  rw [elemList_traces, esymList, List.range_succ, List.map_append]
  simp [h]

/-- The traces of the first `n` powers fix the determinant: two `n × n` rational matrices with the same walk counts
have the same determinant. -/
theorem det_eq_of_traces_eq (M N : Matrix (Fin n) (Fin n) ℚ) (h : traces M = traces N) : M.det = N.det := by
  rw [← elemList_getLast M, ← elemList_getLast N, h]

/-- The thesis's walk counts `p_k = Tr(B₂(167)^k)`, `k = 1, …, 15` (`Framework.Brandt.walkCounts167`). -/
def walkCounts167 : List ℚ :=
  [4, 50, 34, 278, 284, 1844, 2440, 13342, 21454, 101710, 190513, 804644, 1697726, 6551518, 15148994]

/-- The recursion on the thesis's walk counts returns `[1, 4, −17, −78, 99, 578, −212, −2066, 10, 3778, 550, −3351, −710,
1113, 324, −27]` (the thesis's `elem167`, there by compiled evaluation; here by the kernel). -/
theorem elem167 :
    elemList walkCounts167 =
      [1, 4, -17, -78, 99, 578, -212, -2066, 10, 3778, 550, -3351, -710, 1113, 324, -27] := by
  decide +kernel

/-- A `15 × 15` rational matrix whose first fifteen walk counts are the thesis's has determinant `−27`. What remains
for `B₂(167)` itself is that its traces are these numbers. -/
theorem det_of_walkCounts167 (B : Matrix (Fin 15) (Fin 15) ℚ) (h : traces B = walkCounts167) : B.det = -27 := by
  have h1 := elemList_getLast B
  rw [h, elem167] at h1
  rw [← h1]
  rfl

end Lists

end RH.WalkCounts

#print axioms RH.WalkCounts.esym_card
#print axioms RH.WalkCounts.newton_esym
#print axioms RH.WalkCounts.elemList_traces
#print axioms RH.WalkCounts.elemList_getLast
#print axioms RH.WalkCounts.det_eq_of_traces_eq
#print axioms RH.WalkCounts.elem167
#print axioms RH.WalkCounts.det_of_walkCounts167
