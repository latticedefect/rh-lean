import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# `RankOneInterlacing` — Theorem 1 as a corollary of Theorem 2

Ledger (`proof.md`, "97 LANDED — THE SZEGŐ PREDICTION FAILED, AND THE FAILURE COLLAPSED THE
TWO THEOREMS INTO ONE", 2026-07-02, late night): the naive Szegő well-count skeleton for
Theorem 1 (the signature law `n_neg(A−P) = 1`) failed, and in its place a Weyl-interlacing
argument collapsed Theorem 1 into a corollary of Theorem 2 (the rank-one PSD update
`M = (A−P) + 2m₀m₀ᵀ ⪰ 0`, the F-law):

> "**THEOREM 1 IS A COROLLARY OF THEOREM 2 (interlacing).** Rank-one PSD addition repairs
> at most one negative direction (Weyl interlacing) ⟹ M ⪰ 0 (measured through N = 14, 96-B)
> FORCES n_neg(A−P) ≤ 1 at those depths without measuring it; "= 1" is one explicit
> computation (A−P negative on the pole direction). **The board simplifies: ONE theorem —
> M ⪰ 0 per window (the F-law) — and the signature law falls out.**" (`proof.md`, "97
> LANDED", 2026-07-02)

This file formalizes the interlacing half of that collapse: a nonnegative rank-one square
`c • vecMulVec v v` added to `A` can repair at most **one** negative direction of `A`. Framed
positively, "at most one negative direction" says every 2-dimensional subspace has a
non-negative point; framed as its contrapositive (the form proved here, matching the
ledger's use — ruling out the two-dimensional negative-definite witnesses that would refute
the signature law), no 2-dimensional subspace can be entirely negative for `A` (aside from
the origin) once the rank-one update is PSD.

**Weyl-interlacing corollary: `M = (A−P) + 2m₀m₀ᵀ ⪰ 0` forces at most one negative direction
of `A−P` — Theorem 1 (the signature law) as a corollary of Theorem 2. Ledger 2026-07-02.**
Setting `A := A−P`, `v := m₀`, `c := 2` recovers exactly the ledger's `M ⪰ 0` update; the
theorem below is stated for general `A`, `v`, `c ≥ 0` (the F-law's shape at an arbitrary
window, not hard-coded to the mirror charge).

## Proof route actually taken (elementary, not the finrank/Grassmann count)

The task's proof sketch runs the dimension count `Submodule.finrank_inf_add_finrank_sup_le`
/ `LinearMap.ker`-of-a-hyperplane route: `span{x,y}` is 2-dimensional, `{z | v ⬝ᵥ z = 0}` has
dimension `≥ n−1`, so their intersection has dimension `≥ 2 + (n−1) − n = 1`, giving a
nonzero common vector. **That plumbing turned out to be unnecessary.** The same witness is
produced by an explicit two-coefficient construction (`exists_ne_zero_mem_span_pair_dotProduct_eq_zero`
below), in the spirit of preferring elementary, classical tools over machinery when a direct
argument is available:

* if `v ⬝ᵥ x = 0`, `x` itself is already isotropic for `v`;
* otherwise `z := (v⬝ᵥy)·x − (v⬝ᵥx)·y` satisfies `v ⬝ᵥ z = (v⬝ᵥy)(v⬝ᵥx) − (v⬝ᵥx)(v⬝ᵥy) = 0`
  by construction, and is nonzero because its `y`-coefficient `−(v⬝ᵥx)` is nonzero
  (linear independence of `x, y` then forbids both coefficients vanishing without `z = 0`).

This produces the exact witness the finrank count would have supplied — one line of linear
algebra per case instead of a rank-nullity argument through a bundled `LinearMap.ker`
hyperplane — and proves the **general subspace-form statement exactly as targeted**, with no
fallback weakening needed. A bonus found along the way: the hypothesis `0 ≤ c` is never
used — the argument only needs `v ⬝ᵥ z = 0` to kill the rank-one correction term outright, so
positive semidefiniteness of the *sign* of `c` is not load-bearing for this direction. The
hypothesis is retained in the statement below to match the ledger's `M = (A−P) + 2m₀m₀ᵀ`
shape (`c = 2 ≥ 0`) verbatim.

## Contents

* `exists_ne_zero_mem_span_pair_dotProduct_eq_zero` — the isotropic witness: given linearly
  independent `x, y`, there is a nonzero `z ∈ span{x,y}` with `v ⬝ᵥ z = 0`. The elementary
  replacement for the finrank/Grassmann dimension count.
* `dotProduct_mulVec_add_smul_vecMulVec_of_dotProduct_eq_zero` — the rank-one correction
  term vanishes at any `v`-isotropic vector: `z ⬝ᵥ ((A + c•vecMulVec v v) *ᵥ z) = z ⬝ᵥ (A *ᵥ
  z)` when `v ⬝ᵥ z = 0`, via `Matrix.vecMulVec_mulVec : (vecMulVec v v) *ᵥ z = (v⬝ᵥz)•v`.
* `no_two_dim_negative_of_rank_one_psd` — the target theorem: if `A + c•vecMulVec v v` is
  PosSemidef (`c ≥ 0`), no pair of linearly independent `x, y` can have *every* nonzero
  vector of `span{x,y}` strictly negative for `A`'s quadratic form. Combines the two lemmas
  above with `Matrix.PosSemidef.dotProduct_mulVec_nonneg`.

## Source pointers

- `Mathlib.LinearAlgebra.Matrix.PosDef` — `Matrix.PosSemidef`,
  `Matrix.PosSemidef.dotProduct_mulVec_nonneg`, `Matrix.vecMulVec`, `Matrix.vecMulVec_mulVec`,
  `Matrix.add_mulVec`, `Matrix.smul_mulVec`.
- `Mathlib.LinearAlgebra.LinearIndependent.Lemmas` — `LinearIndependent.pair_iff`,
  `LinearIndependent.ne_zero`.
- `Mathlib.LinearAlgebra.Span.Defs` — `Submodule.mem_span_pair`.
- `Mathlib.Algebra.Star.Basic` — `star_trivial` (real numbers have trivial `star`, so
  `Matrix.PosSemidef`'s `star x ⬝ᵥ (M *ᵥ x)` reads directly as `x ⬝ᵥ (M *ᵥ x)`).
- `../../proof.md`, "97 LANDED — THE SZEGŐ PREDICTION FAILED, AND THE FAILURE COLLAPSED THE
  TWO THEOREMS INTO ONE" (2026-07-02, late night) — the informal statement formalized here.
- Sibling module: `ClassicalRH/Confluence/ZeroEnergyBridge.lean` formalizes the OTHER half
  of the same ledger entry (the exact zero-energy bridge identity underlying Theorem 2
  itself); this file is the interlacing collapse of Theorem 1 into Theorem 2.
- Sibling module: `ClassicalRH/Confluence/RankOneCriterion.lean` formalizes a related but
  distinct fact about the same rank-one update (the scalar `F(x)`-criterion via the matrix
  determinant lemma); this file proves the *subspace* (interlacing) statement instead,
  independently, by an elementary witness construction rather than the determinant identity.
-/

namespace ClassicalRH.Confluence.RankOneInterlacing

open Matrix

/-! ## The isotropic witness (replaces the finrank/Grassmann dimension count) -/

/-- **The isotropic witness.** If `x, y` are linearly independent, there is a nonzero vector
`z` in their span with `v ⬝ᵥ z = 0` — the 2-dimensional span `span{x,y}` always meets the
hyperplane `{z | v ⬝ᵥ z = 0}` in a nonzero vector. Proved by an explicit two-coefficient
construction (case split on whether `v ⬝ᵥ x` vanishes), not the abstract Grassmann/finrank
inequality `2 + (n−1) − n = 1`: if `v ⬝ᵥ x = 0`, take `z := x`; otherwise take
`z := (v⬝ᵥy) • x + (−(v⬝ᵥx)) • y`, which lands in the kernel of `v ⬝ᵥ ·` by construction
(`(v⬝ᵥy)(v⬝ᵥx) − (v⬝ᵥx)(v⬝ᵥy) = 0`) and is nonzero because its `y`-coefficient `−(v⬝ᵥx)` is
nonzero, so linear independence of `x, y` forbids the combination vanishing. -/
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

/-! ## The rank-one correction vanishes on an isotropic vector -/

/-- **The rank-one correction vanishes at the isotropic witness.** If `v ⬝ᵥ z = 0`, the
rank-one update `c • vecMulVec v v` contributes nothing to the quadratic form at `z`:
`z ⬝ᵥ ((A + c • vecMulVec v v) *ᵥ z) = z ⬝ᵥ (A *ᵥ z)`. This is where `vecMulVec v v` being
the outer product `v vᵀ` is used: `(v vᵀ) *ᵥ z = (v ⬝ᵥ z) • v`
(`Matrix.vecMulVec_mulVec`), which is annihilated once `v ⬝ᵥ z = 0`. -/
theorem dotProduct_mulVec_add_smul_vecMulVec_of_dotProduct_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (v z : Fin n → ℝ) (c : ℝ) (hz : v ⬝ᵥ z = 0) :
    z ⬝ᵥ ((A + c • Matrix.vecMulVec v v) *ᵥ z) = z ⬝ᵥ (A *ᵥ z) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  simp [hz]

/-! ## The interlacing collapse: Theorem 1 as a corollary of Theorem 2 -/

/-- **Weyl-interlacing corollary** (`proof.md`, "97 LANDED — ... THE FAILURE COLLAPSED THE
TWO THEOREMS INTO ONE"): `M = (A−P) + 2m₀m₀ᵀ ⪰ 0` forces at most one negative direction of
`A−P` — Theorem 1 (the signature law) as a corollary of Theorem 2. Ledger 2026-07-02.

Stated in subspace form: if `A + c • vecMulVec v v` is positive semidefinite (`c ≥ 0`), then
for every pair of linearly independent `x, y`, it is **not** the case that every nonzero
vector of `span{x, y}` is strictly negative for `A`'s quadratic form `z ↦ z ⬝ᵥ (A *ᵥ z)` —
i.e. `A` cannot have a full 2-dimensional negative subspace once its rank-one PSD-completion
exists. (Setting `A := A−P`, `v := m₀`, `c := 2` recovers the ledger's `M ⪰ 0` update
verbatim; "`n_neg(A−P) ≤ 1`" is the eigenvalue-count reading of the same fact.)

Proof: take the isotropic witness `z ∈ span{x,y}`, `z ≠ 0`, `v ⬝ᵥ z = 0`
(`exists_ne_zero_mem_span_pair_dotProduct_eq_zero`). The hypothetical "everywhere negative"
clause forces `z ⬝ᵥ (A *ᵥ z) < 0`. But the rank-one correction vanishes at `z`
(`dotProduct_mulVec_add_smul_vecMulVec_of_dotProduct_eq_zero`), so
`z ⬝ᵥ ((A + c•vecMulVec v v) *ᵥ z) = z ⬝ᵥ (A *ᵥ z) < 0`, contradicting
`Matrix.PosSemidef.dotProduct_mulVec_nonneg` (using `star_trivial` to drop the real `star`).
No eigenvalue/interlacing theorem is invoked by name — the contradiction is read off the
quadratic form directly, exactly as `RankOneCriterion`'s determinant identity does for the
companion scalar statement. Note `0 ≤ c` is not used in the proof (see module docstring). -/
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

end ClassicalRH.Confluence.RankOneInterlacing
