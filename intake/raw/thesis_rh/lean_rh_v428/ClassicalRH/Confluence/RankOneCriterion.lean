import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Real.StarOrdered

/-!
# `RankOneCriterion` — the backward-chain scalar reduction (F(x)-criterion)

Ledger (`proof.md`, "THE BACKWARD CHAIN — goal-rooted, one scalar per window",
2026-07-02): RH's Weil-positivity confluence reduces, parity by parity, to the sign of
one scalar built from a rank-one (mirror-charge) update of an archimedean kernel:

> "RH ⟸ Weil positivity ⟸ parity split (cross terms exactly 0) ⟸ {even:
> `(A−P) + 2m₀m₀ᵀ ⪰ 0` · odd: `(A−P) − 2m₀m₀ᵀ ⪰ 0`}, `A−P` = tower − comb (the ∞-place
> kernel), `2m₀m₀ᵀ` = the mirror charge (rank-one EXACT, 92) ⟸ **rank-one criterion: both
> parities reduce to the sign of ONE SCALAR per window: `F(x) = 1 + 2⟨m₀, (A−P)⁻¹m₀⟩` —
> the ∞-place Green's function at the mirror charge.** Even ⟺ `F ≤ 0` (under the
> one-ghost law) · odd ⟺ mirrored `≥ 0` (under ghost-free odd) · zero-margin =
> `F(x) → 0⁻` (the barely-true curve as one function)." (`proof.md`, "THE BACKWARD
> CHAIN", 2026-07-02)

and script 92's measurement that the pole/mirror term is a literal rank-one square
(`POLE = 2·m₀m₀ᵀ`, `proof.md`: "PREDICTION 1 CONFIRMED — ONE WEDGE, AND THE MIRROR PAYS
IT"), with a single negative direction `λ₋` nearly aligned with `m₀` (cos `0.99868`).

This file gives the **formal home for `F(x)`**: the general linear-algebra fact that
adding a nonnegative multiple of a rank-one square `c • vecMulVec v v` to a positive
semidefinite matrix keeps it positive semidefinite (`psd_add_rank_one`, composable
directly from Mathlib), and — the sharper converse direction the ledger calls the
"rank-one criterion" — that when the *un-updated* matrix `A` has exactly one negative
eigenvalue (everywhere else strictly positive) and is invertible, positive-semidefiniteness
of the rank-one update forces the sign of exactly one scalar,
`F = 1 + c · ⟨v, A⁻¹v⟩ ≤ 0` (`rank_one_criterion`). Setting `c := 2`, `v := m₀`,
`A := A − P` recovers `F(x) = 1 + 2⟨m₀, (A−P)⁻¹m₀⟩` verbatim.

The criterion is proved via the **matrix determinant lemma**
(`Mathlib.LinearAlgebra.Matrix.SchurComplement`, `Matrix.det_add_replicateCol_mul_replicateRow`)
composed with the spectral-theorem fact that a Hermitian matrix's determinant is the
product of its eigenvalues (`Matrix.IsHermitian.det_eq_prod_eigenvalues`) and that a
positive-semidefinite matrix has nonnegative determinant (`Matrix.PosSemidef.det_nonneg`):
`det(A + c·vv ᵀ) = det(A)·(1 + c·⟨v,A⁻¹v⟩) ≥ 0` together with `det(A) < 0` (one negative,
rest positive eigenvalues) forces the bracket `≤ 0`. No interlacing/inertia theorem is
needed — the sign flows entirely through the scalar determinant identity, exactly as the
ledger's "one scalar per window" phrasing suggests.

## Contents

* `psd_add_rank_one` — **(a)** `A.PosSemidef → ∀ c ≥ 0, (A + c • vecMulVec v v).PosSemidef`,
  composed from `Matrix.PosSemidef.add`, `Matrix.posSemidef_vecMulVec_self_star` (via
  `star = id` on `ℝ`), and `Matrix.PosSemidef.smul`.
* `det_add_vecMulVec` — the **matrix determinant lemma**, specialized to a rank-one update
  by an arbitrary pair `vecMulVec u w` (not necessarily `u = w`): for invertible `A`,
  `det(A + vecMulVec u w) = det(A) · (1 + w ⬝ᵥ (A⁻¹ *ᵥ u))`. Proved by rewriting
  `vecMulVec u w` as `replicateCol Unit u * replicateRow Unit w`
  (`Matrix.vecMulVec_eq`) and applying Mathlib's
  `Matrix.det_add_replicateCol_mul_replicateRow`, then collapsing the resulting `1×1`
  determinant via `Matrix.det_unique`.
* `det_add_smul_vecMulVec` — the symmetric rank-one specialization actually needed:
  `det(A + c • vecMulVec v v) = det(A) · (1 + c · (v ⬝ᵥ (A⁻¹ *ᵥ v)))`.
* `rank_one_criterion` — **(b)** the criterion direction: if `A` is Hermitian (real
  symmetric) and invertible, `A` has exactly one negative eigenvalue (and the rest
  strictly positive), and `A + c • vecMulVec v v` is positive semidefinite, then
  `1 + c · (v ⬝ᵥ (A⁻¹ *ᵥ v)) ≤ 0` — this scalar is exactly the ledger's `F(x)` at
  `c = 2`, `v = m₀`.

## Source pointers

- `Mathlib.LinearAlgebra.Matrix.SchurComplement` — `Matrix.det_add_replicateCol_mul_replicateRow`,
  `Matrix.det_add_mul` (the general-rank version), `Matrix.det_one_add_mul_comm`
  (Weinstein–Aronszajn, used internally by the above).
- `Mathlib.LinearAlgebra.Matrix.RowCol` — `Matrix.vecMulVec_eq`, `Matrix.replicateCol_mulVec`,
  `Matrix.replicateRow_mul_replicateCol_apply`.
- `Mathlib.LinearAlgebra.Matrix.PosDef` — `Matrix.PosSemidef.add`, `Matrix.PosSemidef.smul`,
  `Matrix.posSemidef_vecMulVec_self_star`.
- `Mathlib.Analysis.Matrix.PosDef` — `Matrix.PosSemidef.det_nonneg`.
- `Mathlib.Analysis.Matrix.Spectrum` — `Matrix.IsHermitian.eigenvalues`,
  `Matrix.IsHermitian.det_eq_prod_eigenvalues`.
- `Mathlib.Analysis.RCLike.Basic` — `RCLike.ofReal_real_eq_id` (the `𝕜 = ℝ` cast collapse
  needed to read `det_eq_prod_eigenvalues` as a genuine real product).
- `../../proof.md`, "THE BACKWARD CHAIN — goal-rooted, one scalar per window" and
  "PREDICTION 1 CONFIRMED — ONE WEDGE, AND THE MIRROR PAYS IT" (2026-07-02) — the informal
  statements formalized here.
- Sibling module: `ClassicalRH/Confluence/BackwardChain.lean` formalizes a different piece
  of the same ledger entry (the comb-side per-place AM–GM knife edge); this file is the
  linear-algebra (rank-one/Schur-complement) piece.
-/

namespace ClassicalRH.Confluence.RankOneCriterion

open Matrix

/-! ## (a) A nonnegative rank-one square preserves positive semidefiniteness -/

/-- **(a)** Adding a nonnegative multiple of a rank-one square `vecMulVec v v` to a
positive semidefinite matrix keeps it positive semidefinite. This is the even/odd-sector
stability statement `(A−P) ± 2m₀m₀ᵀ`'s positive building block: `vecMulVec v v` is always
PSD (it is `v vᵀ`), scaling by `c ≥ 0` preserves PSD-ness, and PSD is closed under sums. -/
theorem psd_add_rank_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (v : Fin n → ℝ) : ∀ c ≥ (0 : ℝ), (A + c • Matrix.vecMulVec v v).PosSemidef := by
  intro c hc
  have hstar : star v = v := funext fun i => star_trivial (v i)
  have hvv : (Matrix.vecMulVec v v).PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star v
    rwa [hstar] at h
  exact hA.add (hvv.smul hc)

/-! ## The matrix determinant lemma, specialized to `vecMulVec` -/

/-- **The matrix determinant lemma**, in `vecMulVec` form: for invertible `A`,
`det(A + vecMulVec u w) = det(A) · (1 + w ⬝ᵥ (A⁻¹ *ᵥ u))`. Proved by identifying
`vecMulVec u w` with `replicateCol Unit u * replicateRow Unit w`
(`Matrix.vecMulVec_eq`) and invoking Mathlib's
`Matrix.det_add_replicateCol_mul_replicateRow`; the resulting `Unit × Unit` determinant
collapses to its single entry via `Matrix.det_unique`, mirroring Mathlib's own proof of
`Matrix.det_one_add_replicateCol_mul_replicateRow`. -/
theorem det_add_vecMulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det)
    (u w : Fin n → ℝ) :
    (A + Matrix.vecMulVec u w).det = A.det * (1 + w ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  rw [Matrix.vecMulVec_eq Unit u w, Matrix.det_add_replicateCol_mul_replicateRow hA]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.det_unique, Pi.add_apply,
    Pi.add_apply, Matrix.one_apply_eq, Matrix.replicateRow_mul_replicateCol_apply]

/-- The symmetric specialization: `det(A + c • vecMulVec v v) = det(A) · (1 + c · (v ⬝ᵥ
(A⁻¹ *ᵥ v)))`. This is the determinant identity underlying the ledger's `F(x)`. -/
theorem det_add_smul_vecMulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det)
    (v : Fin n → ℝ) (c : ℝ) :
    (A + c • Matrix.vecMulVec v v).det = A.det * (1 + c * (v ⬝ᵥ (A⁻¹ *ᵥ v))) := by
  rw [show c • Matrix.vecMulVec v v = Matrix.vecMulVec (c • v) v from
      (Matrix.smul_vecMulVec c v v).symm,
    det_add_vecMulVec hA (c • v) v, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-! ## (b) The rank-one criterion -/

/-- **(b) The rank-one criterion** (`proof.md`, "THE BACKWARD CHAIN"): if `A` is
Hermitian (real symmetric) and invertible, has *exactly one* negative eigenvalue with
every other eigenvalue strictly positive, and the rank-one update
`A + c • vecMulVec v v` is positive semidefinite, then the scalar
`F := 1 + c · (v ⬝ᵥ (A⁻¹ *ᵥ v))` is `≤ 0`. Setting `c := 2`, `v := m₀`, `A := A − P`
recovers the ledger's `F(x) = 1 + 2⟨m₀, (A−P)⁻¹m₀⟩ ≤ 0` (the even-sector law) verbatim.

Proof shape: `det(A + c•vv ᵀ) = det(A)·F` (`det_add_smul_vecMulVec`); the left side is
`≥ 0` by `Matrix.PosSemidef.det_nonneg`; `det(A) = ∏ eigenvalues < 0` because exactly one
factor is negative and the rest are (strictly) positive
(`Matrix.IsHermitian.det_eq_prod_eigenvalues`); a negative number times `F` being
nonnegative forces `F ≤ 0`. No eigenvalue-interlacing theorem is used — the sign is read
off the scalar determinant identity alone. -/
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

end ClassicalRH.Confluence.RankOneCriterion
