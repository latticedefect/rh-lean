import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified finite boxes for integral quadratic shells

This file supplies the generic arithmetic step used to turn an integral quadratic shell into
a complete finite enumeration.  The positivity certificate and the scaled inverse certificate
are both integral, so a concrete data file can discharge them by kernel-checked computation.

For an integral Hessian `H`, a positive scaled sum-of-squares factorization proves that its
quadratic value is nonnegative.  If `H * R = scale * 1`, completing the square with the `k`th
column of `R` gives

`scale * z k ^ 2 ≤ R k k * quadraticValue H z`.

Strict cutoff inequalities then place every vector on a prescribed shell inside a finite box.
The final membership equivalence is the completeness certificate: filtering that box loses no
integral vectors on the shell.
-/

open scoped BigOperators Matrix

namespace RHClose

variable {ι : Type*} [Fintype ι]

/-- The integral quadratic value associated with a matrix. -/
def quadraticValue (H : Matrix ι ι ℤ) (z : ι → ℤ) : ℤ :=
  ∑ i, ∑ j, H i j * z i * z j

/-- Expanding a quadratic value on a linear combination. -/
theorem quadraticValue_linear_combination
    (H : Matrix ι ι ℤ) (x y : ι → ℤ) (a b : ℤ) :
    quadraticValue H (fun i => a * x i + b * y i) =
      a ^ 2 * quadraticValue H x
        + a * b * (∑ i, ∑ j, H i j * x i * y j)
        + a * b * (∑ i, ∑ j, H i j * y i * x j)
        + b ^ 2 * quadraticValue H y := by
  unfold quadraticValue
  calc
    (∑ i, ∑ j, H i j * (a * x i + b * y i) * (a * x j + b * y j)) =
        ∑ i, ∑ j,
          (a ^ 2 * (H i j * x i * x j) +
           a * b * (H i j * x i * y j) +
           a * b * (H i j * y i * x j) +
           b ^ 2 * (H i j * y i * y j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- A pointwise scaled Gram factorization evaluates the quadratic form as a sum of squares. -/
theorem scaled_quadraticValue_eq_sum_sq
    (H P : Matrix ι ι ℤ) (d z : ι → ℤ) (N : ℤ)
    (hfactor : ∀ i j, N * H i j = 2 * ∑ a, P i a * d a * P j a) :
    N * quadraticValue H z =
      2 * ∑ a, d a * (∑ i, P i a * z i) ^ 2 := by
  unfold quadraticValue
  calc
    N * (∑ i, ∑ j, H i j * z i * z j) =
        ∑ i, ∑ j, (N * H i j) * z i * z j := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i, ∑ j, ∑ a, 2 * P i a * d a * P j a * z i * z j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hfactor i j, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = ∑ i, ∑ a, ∑ j, 2 * P i a * d a * P j a * z i * z j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ i, ∑ j, 2 * P i a * d a * P j a * z i * z j := by
      rw [Finset.sum_comm]
    _ = 2 * ∑ a, d a * (∑ i, P i a * z i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- A positive integral scaled Gram factorization proves nonnegativity of the quadratic form. -/
theorem quadraticValue_nonneg_of_scaled_sos
    (H P : Matrix ι ι ℤ) (d : ι → ℤ) (N : ℤ)
    (hN : 0 < N) (hd : ∀ a, 0 ≤ d a)
    (hfactor : ∀ i j, N * H i j = 2 * ∑ a, P i a * d a * P j a) :
    ∀ z, 0 ≤ quadraticValue H z := by
  intro z
  have hsos : 0 ≤ 2 * ∑ a, d a * (∑ i, P i a * z i) ^ 2 := by
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (hd a) (sq_nonneg _))
  rw [← scaled_quadraticValue_eq_sum_sq H P d z N hfactor] at hsos
  nlinarith

variable [DecidableEq ι]

/-- A scaled inverse bounds one coordinate by the quadratic value. -/
theorem coordinate_sq_bound_of_scaled_inverse
    (H R : Matrix ι ι ℤ) (scale : ℤ)
    (hsymm : ∀ i j, H i j = H j i)
    (hinv : H * R = scale • (1 : Matrix ι ι ℤ))
    (hqnonneg : ∀ w, 0 ≤ quadraticValue H w)
    (k : ι) (z : ι → ℤ)
    (hRkk : 0 < R k k) :
    scale * (z k) ^ 2 ≤ R k k * quadraticValue H z := by
  let r := R k k
  let v : ι → ℤ := fun i => R i k
  have hHv (i : ι) : ∑ j, H i j * v j = if i = k then scale else 0 := by
    have h := congrFun (congrFun hinv i) k
    simpa [Matrix.mul_apply, Matrix.one_apply, v] using h
  have hcross₁ : (∑ i, ∑ j, H i j * z i * v j) = scale * z k := by
    calc
      (∑ i, ∑ j, H i j * z i * v j) =
          ∑ i, z i * (∑ j, H i j * v j) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ i, z i * (if i = k then scale else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hHv i]
      _ = scale * z k := by simp [mul_comm]
  have hcross₂ : (∑ i, ∑ j, H i j * v i * z j) = scale * z k := by
    calc
      (∑ i, ∑ j, H i j * v i * z j) =
          ∑ j, ∑ i, H j i * z j * v i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        rw [hsymm i j]
        ring
      _ = scale * z k := hcross₁
  have hv : quadraticValue H v = scale * r := by
    calc
      quadraticValue H v = ∑ i, v i * (∑ j, H i j * v j) := by
        unfold quadraticValue
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ i, v i * (if i = k then scale else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hHv i]
      _ = scale * r := by simp [v, r, mul_comm]
  let w : ι → ℤ := fun i => r * z i - z k * v i
  have hexpand :
      quadraticValue H w =
        r ^ 2 * quadraticValue H z
          - r * z k * (∑ i, ∑ j, H i j * z i * v j)
          - r * z k * (∑ i, ∑ j, H i j * v i * z j)
          + (z k) ^ 2 * quadraticValue H v := by
    simpa [w, sub_eq_add_neg] using
      (quadraticValue_linear_combination H z v r (-z k))
  have hw := hqnonneg w
  rw [hexpand, hcross₁, hcross₂, hv] at hw
  dsimp [r] at hw
  nlinarith

/-- A strict square cutoff puts an integer inside the corresponding symmetric interval. -/
theorem int_mem_Icc_of_sq_lt_sq_succ
    (z bound : ℤ) (hbound : 0 ≤ bound)
    (h : z ^ 2 < (bound + 1) ^ 2) :
    z ∈ Set.Icc (-bound) bound := by
  constructor <;> nlinarith [sq_nonneg (z - (bound + 1)),
    sq_nonneg (z + (bound + 1))]

/-- A scaled square bound and strict cutoff put an integer in a symmetric interval. -/
theorem int_mem_Icc_of_scaled_sq_bound
    (scale r target z bound : ℤ)
    (hscale : 0 < scale) (hbound : 0 ≤ bound)
    (hsq : scale * z ^ 2 ≤ r * target)
    (hcutoff : r * target < scale * (bound + 1) ^ 2) :
    z ∈ Set.Icc (-bound) bound := by
  apply int_mem_Icc_of_sq_lt_sq_succ z bound hbound
  have hmul : scale * z ^ 2 < scale * (bound + 1) ^ 2 :=
    lt_of_le_of_lt hsq hcutoff
  nlinarith

/-- The finite box with coordinate bounds `-bound i ≤ z i ≤ bound i`. -/
def integerBox (bound : ι → ℤ) : Finset (ι → ℤ) :=
  Finset.Icc (fun i => -bound i) bound

/-- The vectors in `integerBox bound` having quadratic value `target`. -/
def quadraticShell (H : Matrix ι ι ℤ) (target : ℤ) (bound : ι → ℤ) :
    Finset (ι → ℤ) :=
  (integerBox bound).filter fun z => quadraticValue H z = target

/-- Membership in the finite integer box is precisely the coordinatewise interval condition. -/
theorem mem_integerBox_iff (bound z : ι → ℤ) :
    z ∈ integerBox bound ↔ ∀ i, z i ∈ Set.Icc (-bound i) (bound i) := by
  rw [integerBox, Finset.mem_Icc]
  constructor
  · rintro ⟨hlower, hupper⟩ i
    exact ⟨hlower i, hupper i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

/-- Membership in the filtered shell records the box condition and target quadratic value. -/
theorem mem_quadraticShell_iff (H : Matrix ι ι ℤ) (target : ℤ)
    (bound z : ι → ℤ) :
    z ∈ quadraticShell H target bound ↔
      (∀ i, z i ∈ Set.Icc (-bound i) (bound i)) ∧ quadraticValue H z = target := by
  simp [quadraticShell, mem_integerBox_iff]

/-- A scaled inverse and its diagonal cutoffs certify that the finite shell is complete. -/
theorem mem_quadraticShell_iff_of_scaled_inverse
    (H R : Matrix ι ι ℤ) (scale target : ℤ) (bound z : ι → ℤ)
    (hsymm : ∀ i j, H i j = H j i)
    (hinv : H * R = scale • (1 : Matrix ι ι ℤ))
    (hqnonneg : ∀ w, 0 ≤ quadraticValue H w)
    (hscale : 0 < scale)
    (hRdiag : ∀ k, 0 < R k k)
    (hbound : ∀ k, 0 ≤ bound k)
    (hcutoff : ∀ k, R k k * target < scale * (bound k + 1) ^ 2) :
    z ∈ quadraticShell H target bound ↔ quadraticValue H z = target := by
  rw [mem_quadraticShell_iff]
  constructor
  · exact And.right
  · intro hz
    refine ⟨?_, hz⟩
    intro k
    apply int_mem_Icc_of_scaled_sq_bound scale (R k k) target (z k) (bound k)
      hscale (hbound k) ?_ (hcutoff k)
    simpa [hz] using
      coordinate_sq_bound_of_scaled_inverse H R scale hsymm hinv hqnonneg k z (hRdiag k)

end RHClose
