import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Real.StarOrdered

/-!
# Rank-one algebra: the pole's payment in finite dimensions

Two complementary facts about a rank-one PSD update `A + c • v vᵀ`:

* **Subspace form** (`no_two_dim_negative_of_rank_one_psd`): if the update
  is positive semidefinite, `A` has no 2-dimensional negative subspace — a
  rank-one square repairs at most ONE negative direction. Elementary: the
  span of any independent pair meets the hyperplane `v ⬝ᵥ z = 0` in a
  nonzero vector, where the rank-one correction vanishes.
* **Scalar form** (`rank_one_criterion`): if `A` is symmetric, invertible,
  with exactly one negative eigenvalue, PSD-ness of the update forces
  `1 + c·⟨v, A⁻¹v⟩ ≤ 0` — via the matrix determinant lemma
  (`det_add_vecMulVec`), no interlacing theorem invoked.
* Plus the easy direction `psd_add_rank_one` (PSD + rank-one square stays
  PSD).

## Physical reading (the disguise map)

This is the one-relation law's finite-dimensional engine: the window form's
matrix is `(A−P) + 2m₀m₀ᵀ` — the archimedean kernel minus the prime comb,
completed by the pole's rank-one square (rank-one EXACT at σ = ½, receipt
92). The subspace form says the completed form's existence confines the
negative set of `A−P` to at most one direction (the signature law
n_neg ≤ 1, measured at every window probed — receipts 92/95/96/112/119);
the scalar form is the Green's-function criterion `F(x) = 1 + 2⟨m₀,
(A−P)⁻¹m₀⟩ ≤ 0` — one scalar per window. One ghost, and the mirror pays it.

Provenance: `lean_rh_v428/ClassicalRH/Confluence/{RankOneInterlacing,
RankOneCriterion}.lean`, ported 2026-07-03, statements unchanged (full
derivation history in 428's docstrings and `proof.md` "97 LANDED" /
"THE BACKWARD CHAIN", 2026-07-02). Audit: Weyl-style eigenvalue
perturbation is NOT in Mathlib (searched: weyl, courant, minmax,
interlac); these elementary proofs are self-contained on Mathlib's
PosDef/SchurComplement/Spectrum.
-/

namespace RiemannHypothesis.RankOne

open Matrix

/-! ## The isotropic witness -/

/-- If `x, y` are linearly independent, some nonzero `z ∈ span{x,y}` has
`v ⬝ᵥ z = 0`: if `v ⬝ᵥ x = 0` take `x`; else `z := (v⬝ᵥy)•x − (v⬝ᵥx)•y`. -/
theorem exists_ne_zero_mem_span_pair_dotProduct_eq_zero {n : ℕ} (v x y : Fin n → ℝ)
    (hxy : LinearIndependent ℝ ![x, y]) :
    ∃ z : Fin n → ℝ, z ∈ Submodule.span ℝ ({x, y} : Set (Fin n → ℝ)) ∧ z ≠ 0 ∧
      v ⬝ᵥ z = 0 := by
  by_cases hp : v ⬝ᵥ x = 0
  · exact ⟨x, Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩, by simpa using hxy.ne_zero 0, hp⟩
  · refine ⟨(v ⬝ᵥ y) • x + (-(v ⬝ᵥ x)) • y,
      Submodule.mem_span_pair.mpr ⟨v ⬝ᵥ y, -(v ⬝ᵥ x), rfl⟩, ?_, ?_⟩
    · intro hcontra
      have h := LinearIndependent.pair_iff.mp hxy _ _ hcontra
      exact hp (by simpa using h.2)
    · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring

/-- The rank-one correction vanishes at any `v`-isotropic vector. -/
theorem dotProduct_mulVec_add_smul_vecMulVec_of_dotProduct_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (v z : Fin n → ℝ) (c : ℝ) (hz : v ⬝ᵥ z = 0) :
    z ⬝ᵥ ((A + c • Matrix.vecMulVec v v) *ᵥ z) = z ⬝ᵥ (A *ᵥ z) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  simp [hz]

/-! ## The subspace form: at most one negative direction -/

/-- **A rank-one PSD completion forbids a 2-dimensional negative subspace.**
If `A + c • v vᵀ` is positive semidefinite, then no independent pair `x, y`
has every nonzero vector of `span{x,y}` strictly negative for `A` —
the signature law `n_neg(A) ≤ 1` in subspace form. -/
theorem no_two_dim_negative_of_rank_one_psd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (c : ℝ) (_hc : 0 ≤ c)
    (hpsd : (A + c • Matrix.vecMulVec v v).PosSemidef) :
    ∀ x y : Fin n → ℝ, LinearIndependent ℝ ![x, y] →
      ¬(∀ z, z ∈ Submodule.span ℝ ({x, y} : Set (Fin n → ℝ)) → z ≠ 0 → z ⬝ᵥ (A *ᵥ z) < 0) := by
  intro x y hxy hneg
  obtain ⟨z, hzmem, hzne, hz⟩ := exists_ne_zero_mem_span_pair_dotProduct_eq_zero v x y hxy
  have hzneg : z ⬝ᵥ (A *ᵥ z) < 0 := hneg z hzmem hzne
  have hcontra2 : 0 ≤ z ⬝ᵥ (A *ᵥ z) := by
    have h0 := hpsd.dotProduct_mulVec_nonneg z
    rwa [star_trivial, dotProduct_mulVec_add_smul_vecMulVec_of_dotProduct_eq_zero A v z c hz]
      at h0
  exact absurd hzneg (not_lt.mpr hcontra2)

/-! ## The easy direction and the determinant lemma -/

/-- Adding a nonnegative multiple of a rank-one square to a PSD matrix
stays PSD. -/
theorem psd_add_rank_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (v : Fin n → ℝ) : ∀ c ≥ (0 : ℝ), (A + c • Matrix.vecMulVec v v).PosSemidef := by
  intro c hc
  have hstar : star v = v := funext fun i => star_trivial (v i)
  have hvv : (Matrix.vecMulVec v v).PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star v
    rwa [hstar] at h
  exact hA.add (hvv.smul hc)

/-- **The matrix determinant lemma** in `vecMulVec` form: for invertible `A`,
`det(A + vecMulVec u w) = det(A) · (1 + w ⬝ᵥ (A⁻¹ *ᵥ u))`. -/
theorem det_add_vecMulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det)
    (u w : Fin n → ℝ) :
    (A + Matrix.vecMulVec u w).det = A.det * (1 + w ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  rw [Matrix.vecMulVec_eq Unit u w, Matrix.det_add_replicateCol_mul_replicateRow hA]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.det_unique, Pi.add_apply,
    Pi.add_apply, Matrix.one_apply_eq, Matrix.replicateRow_mul_replicateCol_apply]

/-- The symmetric specialization:
`det(A + c • vecMulVec v v) = det(A) · (1 + c · ⟨v, A⁻¹v⟩)`. -/
theorem det_add_smul_vecMulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det)
    (v : Fin n → ℝ) (c : ℝ) :
    (A + c • Matrix.vecMulVec v v).det = A.det * (1 + c * (v ⬝ᵥ (A⁻¹ *ᵥ v))) := by
  rw [show c • Matrix.vecMulVec v v = Matrix.vecMulVec (c • v) v from
      (Matrix.smul_vecMulVec c v v).symm,
    det_add_vecMulVec hA (c • v) v, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-! ## The scalar form: the Green's-function criterion -/

/-- **The rank-one criterion.** If `A` is real symmetric, invertible, with
exactly one negative eigenvalue (the rest strictly positive), and
`A + c • v vᵀ` is positive semidefinite, then `1 + c·⟨v, A⁻¹v⟩ ≤ 0`.
Proof: `det(A + c•vvᵀ) = det(A)·(1 + c⟨v,A⁻¹v⟩) ≥ 0` with `det(A) < 0`. -/
theorem rank_one_criterion {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hAinv : IsUnit A.det) (v : Fin n → ℝ) (c : ℝ)
    (hsig : ∃ i₀ : Fin n, hA.eigenvalues i₀ < 0 ∧ ∀ j ≠ i₀, 0 < hA.eigenvalues j)
    (hpsd : (A + c • Matrix.vecMulVec v v).PosSemidef) :
    1 + c * (v ⬝ᵥ (A⁻¹ *ᵥ v)) ≤ 0 := by
  have hdetB : 0 ≤ (A + c • Matrix.vecMulVec v v).det := hpsd.det_nonneg
  rw [det_add_smul_vecMulVec hAinv v c] at hdetB
  obtain ⟨i₀, hneg, hpos⟩ := hsig
  have hdetA : A.det < 0 := by
    have heq : A.det = ∏ i, hA.eigenvalues i := by
      rw [hA.det_eq_prod_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [heq, ← Finset.mul_prod_erase Finset.univ hA.eigenvalues (Finset.mem_univ i₀)]
    exact mul_neg_of_neg_of_pos hneg
      (Finset.prod_pos fun j hj => hpos j (Finset.mem_erase.mp hj).1)
  by_contra hcon
  push_neg at hcon
  exact absurd hdetB (not_le.mpr (mul_neg_of_neg_of_pos hdetA hcon))

/-! ## The payment lemma: one line + the payment ⟹ PSD -/

/-- **The payment lemma** (the converse companion to `rank_one_criterion`):
if a Hermitian form's negative set is confined to ONE line `ℝ·d` and the
rank-one payment covers that line (`dᵀAd + c(d·d)² ≥ 0`, `c ≥ 0`), then
`A + c·(d dᵀ)` is positive semidefinite. Every vector is either on the
line — where the payment hypothesis gives nonnegativity — or off it,
where `wᵀAw ≥ 0` already and the rank-one term adds `c(d·w)² ≥ 0`.

Physical reading: one ghost + the mirror pays ⟹ the vacuum is stable —
the finite-dimensional model of `Target.stability_of_one_line_payment`.

Provenance: `lean_rh_v428/ClassicalRH/Confluence/CloseTarget.lean`
(`psd_of_one_line_payment`), ported 2026-07-03, statement unchanged. -/
theorem psd_of_one_line_payment {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {d : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hline : ∀ w : Fin n → ℝ, w ⬝ᵥ (A *ᵥ w) < 0 → ∃ t : ℝ, w = t • d)
    (hpay : 0 ≤ d ⬝ᵥ (A *ᵥ d) + c * (d ⬝ᵥ d) ^ 2) :
    (A + c • Matrix.vecMulVec d d).PosSemidef := by
  have hstard : star d = d := rfl
  have hvv : (Matrix.vecMulVec d d).PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star d
    rwa [hstard] at h
  have hcvv : (c • Matrix.vecMulVec d d).PosSemidef := hvv.smul hc
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.add hcvv.isHermitian) fun x => ?_
  have hstarx : star x = x := rfl
  rw [hstarx, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  have hrw : x ⬝ᵥ (c • (MulOpposite.op (d ⬝ᵥ x) • d)) = c * (d ⬝ᵥ x) ^ 2 := by
    simp [dotProduct_smul, smul_eq_mul, dotProduct_comm x d, sq]
  rw [hrw]
  by_cases hxpos : 0 ≤ x ⬝ᵥ (A *ᵥ x)
  · have hsq : 0 ≤ c * (d ⬝ᵥ x) ^ 2 := mul_nonneg hc (sq_nonneg _)
    linarith
  · push_neg at hxpos
    obtain ⟨t, ht⟩ := hline x hxpos
    subst ht
    have h1 : (t • d) ⬝ᵥ (A *ᵥ (t • d)) = t ^ 2 * (d ⬝ᵥ (A *ᵥ d)) := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have h2 : c * (d ⬝ᵥ (t • d)) ^ 2 = t ^ 2 * (c * (d ⬝ᵥ d) ^ 2) := by
      rw [dotProduct_smul, smul_eq_mul]
      ring
    rw [h1, h2, ← mul_add]
    exact mul_nonneg (sq_nonneg t) hpay

end RiemannHypothesis.RankOne
