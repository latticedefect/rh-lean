import Mathlib

/-!
# RHClose.HeckeRecursionNonneg — the Hecke recursion at a good prime is entrywise nonnegative

The carrier `HeckeTower` asks for `T_{ℓ^k}`, built by the Hecke recursion `T_{k+2} = A T_{k+1} − ℓ T_k` from
`A = T_ℓ`, to be entrywise nonnegative. For true Brandt matrices this is the classical count of ideals of norm
`ℓ^k`, but the tower laws alone do not give it. The FLT supplier (`SSLevelDatum` Hecke laws) gives
`T_ℓ ≥ 0`, row sums `ℓ + 1`, and the Eichler relation. This file proves that those **suffice**:

* `heckePow_eq_nbPow_add` — `T_{k+2} = N_{k+2} + T_k`, with `N` the non-backtracking sequence
  (`N₂ = A² − (ℓ+1)`, `N_{k+3} = A N_{k+2} − ℓ N_{k+1}`);
* `dartW`, `dartW_nonneg` — non-backtracking dart counts `W_{k+1}(i; x→j) = Σ_y W_k(i; y→x)(A_xj − [j = y])`,
  nonnegative because a dart `y→x` forces `A_xy ≥ 1` (symmetric support);
* `sum_dartW_step`, `sum_dartW_out` — the last-step expansion, and every dart continuing in exactly `ℓ` ways
  (row sums `ℓ + 1`), so the dart totals satisfy the `N` recursion (`nbPow_eq_sum_dartW`);
* **`heckePow_nonneg`** — for a nonnegative integer matrix with row sums `ℓ + 1` and symmetric support
  (`A_ij > 0 ↔ A_ji > 0`, implied by the Eichler relation with positive weights), every `T_{ℓ^k} ≥ 0`.

Numerics first (receipts `lean_flt_base/receipts/001`, `002`): 13,274 reversible matrices up to `4 × 4`,
`ℓ ∈ {2,3,5}`, `k ≤ 12`, no negative entry. Corpus: the non-backtracking hits
(`ClassicalRH/ChebyshevIhara.lean`, `ClassicalRH/Confluence/OrbitANBGeneratingFunction.lean`) are scalar
eigenvalue recursions, not entrywise statements; `Hashimoto` hits (`GraphCasimir`, `AngleFamilies`,
`GoldenEighth`, `GoldenAlgebra`) are phases; Mathlib has no non-backtracking walk theory.
-/

namespace RHClose.HeckeRecursionNonneg

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hecke recursion at a good prime: `T₀ = 1`, `T₁ = A`, `T_{k+2} = A T_{k+1} − ℓ T_k`. -/
def heckePow (A : Matrix ι ι ℤ) (l : ℤ) : ℕ → Matrix ι ι ℤ
  | 0 => 1
  | 1 => A
  | (k + 2) => A * heckePow A l (k + 1) - l • heckePow A l k

/-- The non-backtracking sequence: `N₀ = 1`, `N₁ = A`, `N₂ = A² − (ℓ+1)`, `N_{k+3} = A N_{k+2} − ℓ N_{k+1}`. -/
def nbPow (A : Matrix ι ι ℤ) (l : ℤ) : ℕ → Matrix ι ι ℤ
  | 0 => 1
  | 1 => A
  | 2 => A * A - (l + 1) • (1 : Matrix ι ι ℤ)
  | (k + 3) => A * nbPow A l (k + 2) - l • nbPow A l (k + 1)

/-- Non-backtracking dart counts from `i`: `W k i y x` counts walks of length `k` from `i` whose last
dart is `y → x` (only darts `A y x > 0` carry weight). -/
def dartW (A : Matrix ι ι ℤ) : ℕ → ι → ι → ι → ℤ
  | 0 => fun _ _ _ => 0
  | 1 => fun i y x => if y = i then A i x else 0
  | (k + 2) => fun i x j =>
      if 0 < A x j then ∑ y, dartW A (k + 1) i y x * (A x j - if j = y then 1 else 0) else 0

variable (A : Matrix ι ι ℤ) (l : ℤ)

theorem nbPow_commute (k : ℕ) : A * nbPow A l k = nbPow A l k * A := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [nbPow]
    | 1, _ => simp [nbPow]
    | 2, _ =>
      simp only [nbPow]
      rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        mul_assoc]
    | (k + 3), ih =>
      have e1 := ih (k + 2) (by omega)
      have e2 := ih (k + 1) (by omega)
      simp only [nbPow, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, e2]
      congr 1
      rw [e1, ← mul_assoc, e1]

theorem heckePow_eq_nbPow_add_pair (k : ℕ) :
    heckePow A l (k + 2) = nbPow A l (k + 2) + heckePow A l k ∧
      heckePow A l (k + 3) = nbPow A l (k + 3) + heckePow A l (k + 1) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [heckePow, nbPow, zero_add]
      rw [add_smul, one_smul]; abel
    · simp only [heckePow, nbPow]
      rw [add_smul, one_smul]; noncomm_ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    calc heckePow A l (k + 1 + 3) = A * heckePow A l (k + 3) - l • heckePow A l (k + 2) := rfl
      _ = A * (nbPow A l (k + 3) + heckePow A l (k + 1)) - l • (nbPow A l (k + 2) + heckePow A l k) := by
          rw [ih.2, ih.1]
      _ = (A * nbPow A l (k + 3) - l • nbPow A l (k + 2)) +
            (A * heckePow A l (k + 1) - l • heckePow A l k) := by
          rw [mul_add, smul_add]; abel
      _ = nbPow A l (k + 1 + 3) + heckePow A l (k + 1 + 1) := rfl

theorem heckePow_eq_nbPow_add (k : ℕ) :
    heckePow A l (k + 2) = nbPow A l (k + 2) + heckePow A l k :=
  (heckePow_eq_nbPow_add_pair A l k).1

section Darts

variable {A l}
variable (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = l + 1)
  (hsupp : ∀ i j, 0 < A i j → 0 < A j i)
include hA hsupp

theorem dartW_eq_zero {k : ℕ} (hk : 1 ≤ k) {i y x : ι} (h : ¬ 0 < A y x) : dartW A k i y x = 0 := by
  match k, hk with
  | 1, _ =>
    simp only [dartW]
    split_ifs with hy
    · subst hy; exact le_antisymm (not_lt.mp h) (hA _ _)
    · rfl
  | (k + 2), _ => simp only [dartW, if_neg h]

theorem dartW_nonneg (k : ℕ) (i y x : ι) : 0 ≤ dartW A k i y x := by
  induction k generalizing y x with
  | zero => simp [dartW]
  | succ k ih =>
    match k, ih with
    | 0, _ => simp only [dartW]; split_ifs <;> simp [hA]
    | (k + 1), ih =>
      simp only [dartW]
      split_ifs with hxj
      · apply Finset.sum_nonneg
        intro z _
        by_cases hzy : 0 < A z y
        · have hyz : 0 < A y z := hsupp _ _ hzy
          apply mul_nonneg (ih z y)
          split_ifs with hxz
          · subst hxz; linarith
          · simpa using hA y x
        · rw [dartW_eq_zero hA hsupp (by omega) hzy, zero_mul]
      · exact le_refl 0

/-- The `if` in the dart step is redundant. -/
theorem dartW_step_uncond (k : ℕ) (i x j : ι) :
    dartW A (k + 2) i x j = ∑ y, dartW A (k + 1) i y x * (A x j - if j = y then 1 else 0) := by
  simp only [dartW]
  split_ifs with h
  · rfl
  · have hxj : A x j = 0 := le_antisymm (not_lt.mp h) (hA _ _)
    have hjx : ¬ 0 < A j x := fun hp => h (hsupp _ _ hp)
    rw [Finset.sum_eq_single j]
    · rw [dartW_eq_zero hA hsupp (by omega) hjx, zero_mul]
    · intro y _ hy; simp [hy.symm, hxj]
    · simp

/-- (I1) The last step: `Σ_x W_{k+2}(i; x→j) = Σ_x (Σ_y W_{k+1}(i; y→x)) A_xj − Σ_x W_{k+1}(i; j→x)`. -/
theorem sum_dartW_step (k : ℕ) (i j : ι) :
    ∑ x, dartW A (k + 2) i x j =
      ∑ x, (∑ y, dartW A (k + 1) i y x) * A x j - ∑ x, dartW A (k + 1) i j x := by
  simp_rw [dartW_step_uncond hA hsupp, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single j]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

include hrow in
/-- (I2) Every dart continues in exactly `ℓ` ways: `Σ_x W_{k+2}(i; j→x) = ℓ Σ_y W_{k+1}(i; y→j)`. -/
theorem sum_dartW_out (k : ℕ) (i j : ι) :
    ∑ x, dartW A (k + 2) i j x = l * ∑ y, dartW A (k + 1) i y j := by
  simp_rw [dartW_step_uncond hA hsupp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hrow j]
  simp
  ring

include hrow in
/-- **The dart totals are the non-backtracking matrices.** -/
theorem nbPow_eq_sum_dartW (k : ℕ) (i j : ι) :
    nbPow A l (k + 1) i j = ∑ x, dartW A (k + 1) i x j := by
  induction k using Nat.strong_induction_on generalizing i j with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [nbPow, dartW]
    | 1, _ =>
      rw [show (1 : ℕ) + 1 = 0 + 2 by rfl, sum_dartW_step hA hsupp]
      have h1 : ∀ x, ∑ y, dartW A (0 + 1) i y x = A i x := by
        intro x; simp [dartW]
      have h2 : ∑ x, dartW A (0 + 1) i j x = if i = j then l + 1 else 0 := by
        simp only [zero_add, dartW]
        by_cases h : i = j
        · subst h; simp [hrow]
        · have h' : j ≠ i := Ne.symm h
          simp [h, h']
      rw [Finset.sum_congr rfl (fun x _ => by rw [h1 x]), h2]
      simp only [nbPow, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> ring
    | (k + 2), ih =>
      rw [show k + 2 + 1 = (k + 1) + 2 by ring, sum_dartW_step hA hsupp,
        sum_dartW_out hA hrow hsupp]
      rw [show nbPow A l (k + 1 + 2) = A * nbPow A l (k + 2) - l • nbPow A l (k + 1) from rfl,
        nbPow_commute]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1
      · refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [ih (k + 1) (by omega) i x]
      · rw [ih k (by omega) i j]

include hrow in
/-- **Nonnegativity of the Hecke recursion.** For a nonnegative integer matrix with row sums `ℓ + 1` and
symmetric support, every `T_{ℓ^k}` of the Hecke recursion is entrywise nonnegative. -/
theorem heckePow_nonneg (k : ℕ) (i j : ι) : 0 ≤ heckePow A l k i j := by
  have hnb : ∀ m, 0 ≤ nbPow A l m i j := by
    intro m
    match m with
    | 0 => simp only [nbPow, Matrix.one_apply]; split_ifs <;> norm_num
    | (m + 1) =>
      rw [nbPow_eq_sum_dartW hA hrow hsupp]
      exact Finset.sum_nonneg (fun x _ => dartW_nonneg hA hsupp _ _ _ _)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp only [heckePow, Matrix.one_apply]; split_ifs <;> norm_num
    | 1, _ => exact hA i j
    | (k + 2), ih =>
      rw [heckePow_eq_nbPow_add, Matrix.add_apply]
      exact add_nonneg (hnb _) (ih k (by omega))

end Darts

end RHClose.HeckeRecursionNonneg
