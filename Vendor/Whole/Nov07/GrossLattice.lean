-- VENDORED from intake/raw/plans_2026-11-07/fold_rungs/GrossLattice.lean@01ae4bfa (whole file, sealed as it is; source sha256 eb73a45be03aa7a7b490892b94571ef1eb242e71057d15bcea9f09d97a886fcf): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Definitions.Def_RH_MaximalLam1
import Theorems.Thm_RH_Thesis_Ricci_CMOrders_mem_Lam1
import Theorems.Thm_RH_MaximalLam1_isMaximalOrder_Lam1

/-!
# The Gross lattice of the `j = 1728` vertex

For a prime `p = 4m + 3`, the sealed order `Lam1 m = ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩` is a maximal order of
`ℍ[ℚ, −1, −p]` (`isMaximalOrder_Lam1`). It contains `i` with `i² = −1`, so it is the endomorphism ring of the
supersingular curve with `j = 1728`. Its Gross lattice is `{2x − Tr x : x ∈ Lam1 m}`. It is exactly the set of
`(2b + d) i + c j + d k` for `b, c, d ∈ ℤ`, with norm form `Q(b, c, d) = (2b + d)² + p (c² + d²)` and Gram matrix
`[[4, 0, 2], [0, p, 0], [2, 0, p + 1]]` of determinant `4p²`.

For `m ≥ 1` its successive minima are `4, p, p + 1`:
* every nonzero vector has norm at least `4` (attained by `2i`);
* every vector off the line `ℤ · 2i` has norm at least `p` (attained by `j`);
* every vector off the plane `⟨2i, j⟩` has norm at least `p + 1` (attained by `i + k`).

The plane `⟨2i, j⟩` has determinant `4p`. In He–Korpal–Tran–Vincent (arXiv:2503.03478), a rank-2 sublattice of
determinant `4p` is the criterion for the curve to be defined over `𝔽ₚ` (Prop. 3.1), and `D₂ = p`, `D₃ = p + 1`
characterise `j = 1728` (Cor. 3.17). At the Leech prime `p = 23` (`m = 5`) the minima are `4, 23, 24`; at `p = 167`
(`m = 41`) they are `4, 167, 168`.
-/

set_option autoImplicit false

open scoped Quaternion
open QuaternionAlgebra RH.Thesis.Ricci.CMOrders Matrix

namespace RH.GrossLattice

variable (m : ℤ)

/-- The Gross map `x ↦ 2x − Tr x` on `BB m`, written in coordinates: `Tr x = 2 Re x`. -/
def gross (x : BB m) : BB m := ⟨0, 2 * x.imI, 2 * x.imJ, 2 * x.imK⟩

/-- The Gross vector `(2b + d) i + c j + d k`. -/
def grossVec (b c d : ℤ) : BB m := ⟨0, 2 * b + d, c, d⟩

/-- **The Gross lattice of `Lam1 m` is `{(2b + d) i + c j + d k : b, c, d ∈ ℤ}`.** An element of `BB m` is `2x − Tr x` for
some `x ∈ Lam1 m` exactly when it is `grossVec m b c d` for some integers `b, c, d`.
Proof path: gives the per-vertex lattice of the Brandt module at the `j = 1728` vertex, from the sealed maximal order. -/
theorem mem_grossLattice_iff (y : BB m) :
    (∃ x ∈ Lam1 m, gross m x = y) ↔ ∃ b c d : ℤ, y = grossVec m b c d := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, b, c, d, rfl⟩ := mem_Lam1.1 hx
    refine ⟨b, c, d, ?_⟩
    ext <;> simp [gross, grossVec, f0, f1, f2, f3] <;> ring
  · rintro ⟨b, c, d, rfl⟩
    refine ⟨b • f1 m + c • f2 m + d • f3 m, mem_Lam1.2 ⟨0, b, c, d, by simp⟩, ?_⟩
    ext <;> simp [gross, grossVec, f1, f2, f3] <;> ring

/-- **The norm on the Gross lattice:** `nrd ((2b + d) i + c j + d k) = (2b + d)² + p (c² + d²)` with `p = 4m + 3`.
Proof path: the ternary form whose theta series is the weight-`3/2` form at the `j = 1728` vertex. -/
theorem nrd_grossVec (b c d : ℤ) :
    RH.MaximalLam1.nrd m (grossVec m b c d) =
      ((2 * b + d : ℤ) : ℚ) ^ 2 + (4 * (m : ℚ) + 3) * ((c : ℚ) ^ 2 + (d : ℚ) ^ 2) := by
  simp [RH.MaximalLam1.nrd, grossVec]
  ring

/-- The integer norm form of the Gross lattice: `Q(b, c, d) = (2b + d)² + p (c² + d²)`, `p = 4m + 3`. -/
def grossQ (b c d : ℤ) : ℤ := (2 * b + d) ^ 2 + (4 * m + 3) * (c ^ 2 + d ^ 2)

/-- The Gram matrix of the Gross lattice in the basis `2i, j, i + k`. -/
def grossGram : Matrix (Fin 3) (Fin 3) ℤ := !![4, 0, 2; 0, 4 * m + 3, 0; 2, 0, 4 * m + 4]

/-- **`Q` is the Gram form:** `Q(b, c, d) = vᵀ G v` for `v = (b, c, d)`.
Proof path: the Gross lattice as a ternary quadratic form. -/
theorem grossQ_eq_gram (b c d : ℤ) :
    grossQ m b c d = ![b, c, d] ⬝ᵥ (grossGram m *ᵥ ![b, c, d]) := by
  simp [grossQ, grossGram, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **The Gram determinant is `4p²`.**
Proof path: the discriminant of the Gross lattice at the `j = 1728` vertex. -/
theorem det_grossGram : (grossGram m).det = 4 * (4 * m + 3) ^ 2 := by
  simp [grossGram, Matrix.det_fin_three]
  ring

/-- **The plane `⟨2i, j⟩` has determinant `4p`**: its Gram matrix is `diag(4, p)`.
Proof path: the rank-2 sublattice of determinant `4p` that marks an `𝔽ₚ`-rational vertex. -/
theorem det_grossPlane : (!![4, 0; 0, 4 * m + 3] : Matrix (Fin 2) (Fin 2) ℤ).det = 4 * (4 * m + 3) := by
  simp [Matrix.det_fin_two]

/-- The three minimal vectors: `Q(2i) = 4`, `Q(j) = p`, `Q(i + k) = p + 1`. -/
theorem grossQ_minimal_vectors :
    grossQ m 1 0 0 = 4 ∧ grossQ m 0 1 0 = 4 * m + 3 ∧ grossQ m 0 0 1 = 4 * m + 4 := by
  unfold grossQ; exact ⟨by ring, by ring, by ring⟩

theorem one_le_sq {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  have := sq_pos_of_ne_zero hx; omega

/-- **First minimum `4`.** For `m ≥ 1`, every nonzero vector of the Gross lattice has norm at least `4`.
Proof path: the shortest vector at the `j = 1728` vertex is `2i`. -/
theorem four_le_grossQ (hm : 1 ≤ m) {b c d : ℤ} (h : (b, c, d) ≠ (0, 0, 0)) : 4 ≤ grossQ m b c d := by
  unfold grossQ
  by_cases hd : d = 0
  · subst hd
    by_cases hc : c = 0
    · subst hc
      have hb : b ≠ 0 := by rintro rfl; exact h rfl
      nlinarith [one_le_sq hb]
    · nlinarith [one_le_sq hc, sq_nonneg (2 * b)]
  · nlinarith [one_le_sq hd, sq_nonneg (2 * b + d), sq_nonneg c]

/-- **Second minimum `p`.** Every vector off the line `ℤ · 2i` (that is, `(c, d) ≠ 0`) has norm at least `p`.
Proof path: at the `j = 1728` vertex, `D₂ = p`. -/
theorem p_le_grossQ (hm : 0 ≤ m) {b c d : ℤ} (h : (c, d) ≠ (0, 0)) : 4 * m + 3 ≤ grossQ m b c d := by
  unfold grossQ
  by_cases hc : c = 0
  · subst hc
    have hd : d ≠ 0 := by rintro rfl; exact h rfl
    nlinarith [one_le_sq hd, sq_nonneg (2 * b + d)]
  · nlinarith [one_le_sq hc, sq_nonneg d, sq_nonneg (2 * b + d)]

/-- **Third minimum `p + 1`.** Every vector off the plane `⟨2i, j⟩` (that is, `d ≠ 0`) has norm at least `p + 1`.
Proof path: at the `j = 1728` vertex, `D₃ = p + 1`. -/
theorem p_succ_le_grossQ (hm : 0 ≤ m) {b c d : ℤ} (hd : d ≠ 0) : 4 * m + 4 ≤ grossQ m b c d := by
  unfold grossQ
  rcases (by omega : d ≤ -2 ∨ d = -1 ∨ d = 1 ∨ 2 ≤ d) with h | rfl | rfl | h
  · have h4 : 4 ≤ d ^ 2 := by nlinarith
    nlinarith [sq_nonneg (2 * b + d), mul_nonneg (by linarith : (0 : ℤ) ≤ 4 * m + 3) (by linarith : (0 : ℤ) ≤ d ^ 2 - 4),
      mul_nonneg (by linarith : (0 : ℤ) ≤ 4 * m + 3) (sq_nonneg c)]
  · have : 2 * b + -1 ≠ 0 := by omega
    nlinarith [one_le_sq this, sq_nonneg c]
  · have : 2 * b + 1 ≠ 0 := by omega
    nlinarith [one_le_sq this, sq_nonneg c]
  · have h4 : 4 ≤ d ^ 2 := by nlinarith
    nlinarith [sq_nonneg (2 * b + d), mul_nonneg (by linarith : (0 : ℤ) ≤ 4 * m + 3) (by linarith : (0 : ℤ) ≤ d ^ 2 - 4),
      mul_nonneg (by linarith : (0 : ℤ) ≤ 4 * m + 3) (sq_nonneg c)]

instance fact23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
instance fact167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩

/-- **The Leech prime.** `Lam1 5` is a maximal order of `ℍ[ℚ, −1, −23]`, and its Gross lattice has minimal vectors of
norms `4, 23, 24`.
Proof path: the Gross lattice of the `j = 1728` vertex at `p = 23`. -/
theorem gross_twentyThree :
    IsMaximalOrder (Lam1 5) ∧ grossQ 5 1 0 0 = 4 ∧ grossQ 5 0 1 0 = 23 ∧ grossQ 5 0 0 1 = 24 ∧
      (grossGram 5).det = 4 * 23 ^ 2 := by
  refine ⟨RH.MaximalLam1.isMaximalOrder_Lam1 5 23 (by norm_num), by decide, by decide, by decide, ?_⟩
  rw [det_grossGram]; norm_num

/-- **The golden prime.** `Lam1 41` is a maximal order of `ℍ[ℚ, −1, −167]`, and its Gross lattice has minimal vectors of
norms `4, 167, 168`.
Proof path: the Gross lattice of the `j = 1728` vertex at `p = 167`. -/
theorem gross_oneSixtySeven :
    IsMaximalOrder (Lam1 41) ∧ grossQ 41 1 0 0 = 4 ∧ grossQ 41 0 1 0 = 167 ∧ grossQ 41 0 0 1 = 168 ∧
      (grossGram 41).det = 4 * 167 ^ 2 := by
  refine ⟨RH.MaximalLam1.isMaximalOrder_Lam1 41 167 (by norm_num), by decide, by decide, by decide, ?_⟩
  rw [det_grossGram]; norm_num

end RH.GrossLattice
