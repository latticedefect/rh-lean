import Mathlib
import Vendor.Whole.Dec14.ZetaLadder.ZetaLadder

/-!
# The shtuka's mass law: the mass numerator divides the cusp determinant, at every rank and every prime

Tom, 2026-12-14: "put it all in the tree". One law for every genus of the shtuka, with no level-by-level work.

**The general theorem** (`adjugate_eq_const_mul`, `mass_dvd_cuspDet`). Let `B : ι → ι → ℤ` be a gluing with constant
row sums `N` (`B 𝟏 = N 𝟏`) and `m : ι → ℤ` a weight with `mᵀB = N mᵀ` (implied by reciprocity `mᵢBᵢⱼ = mⱼBⱼᵢ`,
`left_eigen_of_reciprocal`) and `gcd mᵢ = 1`; `m` need not be positive. Let `L = N·I − B` (`cuspOp`) and
`g = Tr adj L` (`cuspDet`). Then `(∑ᵢ mᵢ) ∣ g`. The proof is the matrix-tree argument:

* the columns of `adj L` are proportional to every right null vector and its rows to every left null vector
  (`adjugate_col_prop`, `adjugate_row_prop`): `v_{i'}·adj_{ij} − vᵢ·adj_{i'j}` is the determinant of `L` with row `j`
  replaced by `v_{i'}eᵢ − vᵢe_{i'}`, a matrix that still kills `v`. No rank hypothesis enters, so the case
  `rank L < n − 1` (where `adj L = 0`) needs no separate treatment.
* With `v = 𝟏` and `w = m`, `adj L = c·𝟏·mᵀ`; a Bézout combination `∑ uⱼmⱼ = 1` puts `c = ∑ uⱼ adj_{i₀j}` in `ℤ`
  (`Finset.gcd_eq_sum_mul`). Then `g = c·∑ᵢ mᵢ` (`cuspDet_eq_const_mul`).

`g` is the sum of `L`'s principal `(n − 1)`-minors (`trace_adjugate_eq_sum_minors`), `(−1)^{n−1}` times the linear
coefficient of `χ_L` (`charpoly_coeff_one`), and when `χ_L = X·∏ₐ(X − μₐ)` it is the product `∏ₐ μₐ` of the cusp gaps
(`trace_adjugate_eq_prod`); `μ` is an eigenvalue of `L` on `v` exactly when `N − μ` is one of `B` (`mulVec_eq_iff`).

**The genus form** (`massNum_dvd_cuspDet`, `genus_mass_law`, `shtuka_mass_law`, `shtuka_siegel_law`): for classes
with automorphism orders `|Autᵢ|` and a gluing reciprocal for `1/|Autᵢ|` (`RH.GluedGenus.BalancedAt`), the numerator
of the mass `∑ 1/|Autᵢ|` divides `g`: over `ℚ`, `adj L = c·(1/|Autⱼ|)` with `c = |Aut_{i₀}|·adj_{i₀i₀} ∈ ℤ`, so
`g = c·mass`. On every rung `8k` of `RH.ShtukaFamily.Shtuka`, at every prime `p`, with Siegel's mass formula as the
hypothesis `mass = siegelMass (8k)`, the numerator of `siegelMass (8k)` divides the cusp determinant of the
`p`-neighbour gluing. The tree's two forms of Siegel's formula agree (`siegelMass_eq`).

* **Rank 16, every `p`** (`aut16`, `aut16_weights`, `mass16_num`, `rank16_mass_law`, `rank16_genus_law`, `rank16_two`,
  `rank16_ramanujan`): `(|Aut E| + |Aut D|)/gcd = 405 + 286 = 691` is the mass numerator, so every reciprocal integer
  gluing of `E₈ ⊕ E₈` and `D₁₆⁺` has its one cusp gap `b + c` divisible by 691, from reciprocity alone. If the matter
  eigenvalue is the `Δ` block `RH.Rank24Ladder.rank16Matter`, the gap is `(1 + p + p² + p³)(1 + p¹¹ − τ(p))`
  (`N16_sub_lam16` for `RH.ExchangeCoupling`'s form), and since `691 ∤ 1 + p²` (`not_dvd_one_add_sq`) this gives
  Ramanujan's congruence `691 ∣ 1 + p¹¹ − τ(p)` for every `p ≢ −1 (mod 691)`: the converse direction of
  `RH.ExchangeCoupling.gap_dvd_691`.
* **Rank 24** (`niemeierAut`, `sum_inv_niemeierAut`, `niemeier_mass_law`, `shtuka24_breaks_law`): every reciprocal
  integer gluing of the 24 Niemeier classes has `131·283·593·617·691²·3617·43867 ∣ g`, that is
  `691 · N₁₂N₁₆N₁₈N₂₀N₂₂ ∣ g` with `N_k` the numerator of `ζ(1 − k)` (`RH.ZetaLadder.siegelMass_24_num_eq_breaks`):
  the breaks of the ζ ladder divide the gaps.
* **Rank 24 at `p = 2`, numerically** (`nebeVenkovT2`, `cuspGaps2`, `cuspGaps2_prod_dvd`, `nebeVenkov_tree_modes`,
  `rank24_two_consistency`): the product of the 23 cusp gaps `N₂₄(2) − λᵢ` from Nebe–Venkov's eigenvalues (cited) is
  divisible by the rank-24 mass numerator; seven of the 24 eigenvalues are the tree's mode traces.
* **Rank 32** (`siegelMass_eq_bT`, `siegelMass_32_num_eq_breaks`, `shtuka32_breaks_law`): the rank-32 mass numerator
  is `3617 · N₁₂N₁₆ ⋯ N₃₀`, read off the ζ ladder's Bernoulli table, and divides every rank-32 cusp determinant.

**Companions** (`exchange_eq`, `exchange_eq_mass`, `pow_eq_photon_add_matter`, `closedWalks_eq`, `closedWalks_eq_mass`,
`trace_pow_eq`): the `n`-class exchange `½∑_{i≠j} πᵢBᵢⱼ/N = ½(1 − ∑ πᵢBᵢᵢ/N)`; and the photon split
`Bᵏ = Nᵏ·𝟏πᵀ + (B − N·𝟏πᵀ)ᵏ` (`k ≥ 1`, exact, no symmetrisation needed), so the closed walks at a class `v` are
`(Bᵏ)ᵥᵥ = Nᵏπᵥ + matter`, with `πᵥ = mᵥ/∑m` the mass weight.

Cited, not proved: Siegel's mass formula in general (a hypothesis of `shtuka_siegel_law` and the rung theorems); the
automorphism orders (Conway–Sloane, as in `RH.Rank24Ladder`); Nebe–Venkov's 24 eigenvalues of `T₂` with
Chenevier–Lannes' parameters (Dummigan–Fretwell's table); that the matter eigenvalue at rank 16 is the `Δ` block
(Chenevier–Lannes); the existence of the reciprocal integer gluings themselves (Kneser), which are hypotheses here.
-/

set_option autoImplicit false

namespace RH.ShtukaMassLaw

open Finset Matrix
open RH.ShtukaFamily (photonPoly photonCount Shtuka)
open RH.Rank24Ladder (bracket rank16Matter niemeier NiemeierClass photonPoly_16_sub_rank16Matter)

/-! ## 1. The adjugate of a matrix with null vectors -/

section Adjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- **The columns of the adjugate are proportional to any null vector**: if `A v = 0` and `v ≠ 0`, then
`v_{i'} adj(A)_{ij} = vᵢ adj(A)_{i'j}`. No rank hypothesis. -/
theorem adjugate_col_prop [IsDomain R] (A : Matrix ι ι R) {v : ι → R} (hv : v ≠ 0) (hA : A *ᵥ v = 0)
    (i i' j : ι) : v i' * A.adjugate i j = v i * A.adjugate i' j := by
  have key : (A.updateRow j (v i' • Pi.single i 1 - v i • Pi.single i' 1)).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    funext k
    by_cases hk : k = j
    · subst hk
      simp only [mulVec, updateRow_self, Pi.zero_apply, sub_dotProduct, smul_dotProduct, single_dotProduct,
        smul_eq_mul, one_mul]
      ring
    · have := congrFun hA k
      simpa only [mulVec, updateRow_ne hk] using this
  have h := det_updateRow_add A j (v i' • Pi.single i 1 - v i • Pi.single i' 1) (v i • Pi.single i' 1)
  rw [sub_add_cancel, key, zero_add, det_updateRow_smul, det_updateRow_smul] at h
  rw [adjugate_apply, adjugate_apply, h]

/-- **The rows of the adjugate are proportional to any left null vector**: if `wᵀA = 0` and `w ≠ 0`, then
`w_{j'} adj(A)_{ij} = wⱼ adj(A)_{ij'}`. -/
theorem adjugate_row_prop [IsDomain R] (A : Matrix ι ι R) {w : ι → R} (hw : w ≠ 0) (hA : w ᵥ* A = 0)
    (i j j' : ι) : w j' * A.adjugate i j = w j * A.adjugate i j' := by
  have h := adjugate_col_prop Aᵀ hw (by rw [mulVec_transpose]; exact hA) j j' i
  rw [← adjugate_transpose] at h
  simpa only [transpose_apply] using h

/-- **The adjugate of a matrix with zero row sums and a left null vector `m` is `c·𝟏·mᵀ`**, with `c` in the ring,
whenever `m` has a Bézout combination `∑ⱼ uⱼmⱼ = 1`. -/
theorem adjugate_eq_const_mul [IsDomain R] (A : Matrix ι ι R) (hrow : A *ᵥ (fun _ => 1) = 0) {m u : ι → R}
    (hleft : m ᵥ* A = 0) (hu : ∑ j, u j * m j = 1) : ∃ c : R, ∀ i j, A.adjugate i j = c * m j := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hu
  have h1 : (fun _ : ι => (1 : R)) ≠ 0 := fun h => one_ne_zero (congrFun h i₀)
  refine ⟨∑ k, u k * A.adjugate i₀ k, fun i j => ?_⟩
  have hcol : A.adjugate i j = A.adjugate i₀ j := by
    simpa using adjugate_col_prop A h1 hrow i i₀ j
  rw [hcol]
  calc A.adjugate i₀ j = A.adjugate i₀ j * ∑ k, u k * m k := by rw [hu, mul_one]
    _ = ∑ k, u k * (m k * A.adjugate i₀ j) := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ = ∑ k, u k * (m j * A.adjugate i₀ k) := by
        exact sum_congr rfl fun k _ => by rw [adjugate_row_prop A hm hleft i₀ j k]
    _ = (∑ k, u k * A.adjugate i₀ k) * m j := by
        rw [sum_mul]; exact sum_congr rfl fun k _ => by ring

/-- And then `Tr adj A = c · ∑ᵢ mᵢ`. -/
theorem trace_adjugate_eq_const_mul [IsDomain R] (A : Matrix ι ι R) (hrow : A *ᵥ (fun _ => 1) = 0)
    {m u : ι → R} (hleft : m ᵥ* A = 0) (hu : ∑ j, u j * m j = 1) :
    ∃ c : R, A.adjugate.trace = c * ∑ i, m i ∧ ∀ i j, A.adjugate i j = c * m j := by
  obtain ⟨c, hc⟩ := adjugate_eq_const_mul A hrow hleft hu
  exact ⟨c, by simp only [trace, Matrix.diag, hc, mul_sum], hc⟩

/-- **Over a field**: any nonzero left null vector `m` gives `adj A = c·𝟏·mᵀ`. -/
theorem adjugate_eq_const_mul_of_field {K : Type*} [Field K] (A : Matrix ι ι K) (hrow : A *ᵥ (fun _ => 1) = 0)
    {m : ι → K} (hm : m ≠ 0) (hleft : m ᵥ* A = 0) : ∃ c : K, ∀ i j, A.adjugate i j = c * m j := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, m j ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (funext h)
  refine adjugate_eq_const_mul A hrow hleft (u := Pi.single j₀ (m j₀)⁻¹) ?_
  simp [Pi.single_apply, hj₀]

end Adjugate

/-! ## 2. The cusp operator and the general theorem -/

section Cusp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The cusp operator `L = N·I − B` of a gluing `B` with photon `N`. -/
def cuspOp (N : R) (B : Matrix ι ι R) : Matrix ι ι R := N • (1 : Matrix ι ι R) - B

/-- The cusp determinant `g = Tr adj(N·I − B)`, the sum of `L`'s principal `(n − 1)`-minors. -/
def cuspDet (N : R) (B : Matrix ι ι R) : R := (cuspOp N B).adjugate.trace

theorem cuspOp_mulVec (N : R) (B : Matrix ι ι R) (v : ι → R) : cuspOp N B *ᵥ v = N • v - B *ᵥ v := by
  rw [cuspOp, sub_mulVec, smul_mulVec, one_mulVec]

theorem vecMul_cuspOp (N : R) (B : Matrix ι ι R) (v : ι → R) : v ᵥ* cuspOp N B = N • v - v ᵥ* B := by
  rw [cuspOp, vecMul_sub, vecMul_smul, vecMul_one]

/-- **The spectra**: `v` is a `λ`-eigenvector of `B` exactly when it is an `(N − λ)`-eigenvector of `L`; the cusp gaps
`N − λₐ` are the eigenvalues of `L`. -/
theorem mulVec_eq_iff (N lam : R) (B : Matrix ι ι R) (v : ι → R) :
    B *ᵥ v = lam • v ↔ cuspOp N B *ᵥ v = (N - lam) • v := by
  rw [cuspOp_mulVec, sub_smul]
  constructor
  · intro h
    rw [h]
  · intro h
    exact sub_right_injective h

/-- The photon: constant row sums `N` make `L 𝟏 = 0`. -/
theorem cuspOp_mulVec_one {N : R} {B : Matrix ι ι R} (hrow : ∀ i, ∑ j, B i j = N) :
    cuspOp N B *ᵥ (fun _ => 1) = 0 := by
  rw [cuspOp_mulVec]
  funext i
  simp [mulVec, dotProduct, hrow]

omit [DecidableEq ι] in
/-- **Reciprocity gives the left eigen equation**: `mᵢBᵢⱼ = mⱼBⱼᵢ` and row sums `N` give `mᵀB = N mᵀ`. -/
theorem left_eigen_of_reciprocal {N : R} {B : Matrix ι ι R} {m : ι → R} (hrow : ∀ i, ∑ j, B i j = N)
    (hrec : ∀ i j, m i * B i j = m j * B j i) (j : ι) : ∑ i, m i * B i j = N * m j := by
  calc ∑ i, m i * B i j = ∑ i, m j * B j i := sum_congr rfl fun i _ => hrec i j
    _ = N * m j := by rw [← mul_sum, hrow, mul_comm]

/-- The left eigen equation makes `m` a left null vector of `L`. -/
theorem vecMul_cuspOp_eq_zero {N : R} {B : Matrix ι ι R} {m : ι → R}
    (hleft : ∀ j, ∑ i, m i * B i j = N * m j) : m ᵥ* cuspOp N B = 0 := by
  rw [vecMul_cuspOp]
  funext j
  simp [vecMul, dotProduct, hleft]

/-- **The structure of the adjugate**: `adj(N·I − B) = c·𝟏·mᵀ` and `g = c·∑ᵢ mᵢ` with `c ∈ ℤ`. -/
theorem cuspDet_eq_const_mul (B : Matrix ι ι ℤ) (N : ℤ) (m : ι → ℤ) (hrow : ∀ i, ∑ j, B i j = N)
    (hleft : ∀ j, ∑ i, m i * B i j = N * m j) (hgcd : univ.gcd m = 1) :
    ∃ c : ℤ, cuspDet N B = c * ∑ i, m i ∧ ∀ i j, (cuspOp N B).adjugate i j = c * m j := by
  obtain ⟨u, hu⟩ := Finset.gcd_eq_sum_mul univ m
  rw [hgcd] at hu
  exact trace_adjugate_eq_const_mul (cuspOp N B) (cuspOp_mulVec_one hrow) (vecMul_cuspOp_eq_zero hleft)
    (u := u) (by rw [hu]; exact sum_congr rfl fun _ _ => mul_comm _ _)

/-- **The mass law.** For a gluing with constant row sums `N`, a weight `m` with `mᵀB = N mᵀ` and `gcd mᵢ = 1`,
`(∑ᵢ mᵢ) ∣ Tr adj(N·I − B)`. -/
theorem mass_dvd_cuspDet (B : Matrix ι ι ℤ) (N : ℤ) (m : ι → ℤ) (hrow : ∀ i, ∑ j, B i j = N)
    (hleft : ∀ j, ∑ i, m i * B i j = N * m j) (hgcd : univ.gcd m = 1) : (∑ i, m i) ∣ cuspDet N B := by
  obtain ⟨c, hc, -⟩ := cuspDet_eq_const_mul B N m hrow hleft hgcd
  exact ⟨c, by rw [hc, mul_comm]⟩

/-- **The mass law from reciprocity**: `mᵢBᵢⱼ = mⱼBⱼᵢ`, row sums `N`, `gcd mᵢ = 1` give `(∑ᵢ mᵢ) ∣ g`. -/
theorem mass_dvd_cuspDet_of_reciprocal (B : Matrix ι ι ℤ) (N : ℤ) (m : ι → ℤ) (hrow : ∀ i, ∑ j, B i j = N)
    (hrec : ∀ i j, m i * B i j = m j * B j i) (hgcd : univ.gcd m = 1) : (∑ i, m i) ∣ cuspDet N B :=
  mass_dvd_cuspDet B N m hrow (left_eigen_of_reciprocal hrow hrec) hgcd

/-- With two classes the cusp determinant is the one gap `b + c`. -/
theorem cuspDet_fin_two (N : R) (B : Matrix (Fin 2) (Fin 2) R) (hrow : ∀ i, ∑ j, B i j = N) :
    cuspDet N B = B 0 1 + B 1 0 := by
  have h0 := hrow 0
  have h1 := hrow 1
  simp only [Fin.sum_univ_two] at h0 h1
  simp only [cuspDet, cuspOp, adjugate_fin_two, trace_fin_two]
  simp
  linear_combination -(h0 + h1)

end Cusp

/-! ## 3. `g` as principal minors, as the linear coefficient of `χ_L`, and as the product of the cusp gaps -/

section Charpoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The `(n − 1)`-subsets of the classes are the complements of single classes. -/
theorem sum_powersetCard_pred [Nonempty ι] {β : Type*} [AddCommMonoid β] (f : Finset ι → β) :
    ∑ s ∈ univ.powersetCard (Fintype.card ι - 1), f s = ∑ i, f (univ.erase i) := by
  symm
  refine sum_bij (fun i _ => univ.erase i) (fun i _ => ?_) (fun a _ b _ h => ?_) (fun s hs => ?_)
    (fun _ _ => rfl)
  · rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_erase_of_mem (mem_univ _), card_univ]⟩
  · by_contra hab
    have : a ∈ univ.erase b := mem_erase.mpr ⟨hab, mem_univ _⟩
    rw [← h] at this
    exact (notMem_erase a univ) this
  · rw [mem_powersetCard] at hs
    have hc : (sᶜ).card = 1 := by
      rw [card_compl, hs.2]
      have := Fintype.card_pos (α := ι)
      omega
    obtain ⟨a, ha⟩ := card_eq_one.mp hc
    refine ⟨a, mem_univ _, ?_⟩
    ext x
    rw [mem_erase]
    constructor
    · rintro ⟨hxa, -⟩
      by_contra hxs
      have : x ∈ sᶜ := mem_compl.mpr hxs
      rw [ha, mem_singleton] at this
      exact hxa this
    · intro hxs
      refine ⟨fun hxa => ?_, mem_univ _⟩
      have : a ∈ sᶜ := by rw [ha]; exact mem_singleton_self a
      exact (mem_compl.mp this) (hxa ▸ hxs)

/-- A diagonal entry of the adjugate is the principal minor that deletes that class. -/
theorem adjugate_self_eq_minor (M : Matrix ι ι R) (i : ι) :
    M.adjugate i i = (M.submatrix (Subtype.val : ↥(univ.erase i) → ι) Subtype.val).det := by
  rw [adjugate_apply, ← det_piecewise_one_eq_submatrix_det]
  congr 1
  ext k l
  by_cases hk : k = i
  · subst hk
    simp [Finset.piecewise, updateRow_self, Matrix.row, one_apply, Pi.single_apply, eq_comm]
  · simp [Finset.piecewise, hk, Matrix.row]

/-- **`g` is the sum of the principal `(n − 1)`-minors.** -/
theorem trace_adjugate_eq_sum_minors [Nonempty ι] (M : Matrix ι ι R) :
    M.adjugate.trace = ∑ s ∈ univ.powersetCard (Fintype.card ι - 1),
      (M.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  rw [sum_powersetCard_pred (fun s : Finset ι => (M.submatrix (Subtype.val : s → ι) Subtype.val).det)]
  simp only [trace, Matrix.diag, adjugate_self_eq_minor]

/-- **`g` is the linear coefficient of the characteristic polynomial**:
`χ_M(X) = ⋯ + (−1)^{n−1} Tr adj(M) · X + (−1)ⁿ det M`. -/
theorem charpoly_coeff_one [Nonempty ι] (M : Matrix ι ι R) :
    M.charpoly.coeff 1 = (-1) ^ (Fintype.card ι - 1) * M.adjugate.trace := by
  have hn := Fintype.card_pos (α := ι)
  have h := charpoly_coeff_eq_sum_minors M (Fintype.card ι - 1) (by omega)
  rw [show Fintype.card ι - (Fintype.card ι - 1) = 1 by omega] at h
  rw [h, trace_adjugate_eq_sum_minors]

open Polynomial in
/-- **When the spectrum splits, `g` is the product of the cusp gaps**: if `χ_L = X · ∏ₐ (X − μₐ)` (the photon's zero
and the gaps `μₐ = N − λₐ`), then `Tr adj L = ∏ₐ μₐ`. -/
theorem trace_adjugate_eq_prod [Nonempty ι] [Nontrivial R] (M : Matrix ι ι R) (s : Multiset R)
    (hs : M.charpoly = X * (s.map fun μ => X - C μ).prod) : M.adjugate.trace = s.prod := by
  have hq : (s.map fun μ => X - C μ).prod ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun μ _ => monic_X_sub_C μ).ne_zero
  have hcard : Multiset.card s = Fintype.card ι - 1 := by
    have h1 := M.charpoly_natDegree_eq_dim
    rw [hs, natDegree_X_mul hq, natDegree_multiset_prod_X_sub_C_eq_card] at h1
    omega
  have h := charpoly_coeff_one M
  rw [hs, show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_zero_eq_eval_zero, eval_multiset_prod,
    Multiset.map_map] at h
  have hneg : (s.map ((fun p : R[X] => p.eval 0) ∘ fun μ => X - C μ)) = s.map Neg.neg := by
    apply Multiset.map_congr rfl
    intro μ _
    simp
  rw [hneg, Multiset.prod_map_neg, hcard] at h
  have hu : ((-1 : R) ^ (Fintype.card ι - 1)) * (-1) ^ (Fintype.card ι - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc M.adjugate.trace = (-1) ^ (Fintype.card ι - 1) * ((-1) ^ (Fintype.card ι - 1) * M.adjugate.trace) := by
        rw [← mul_assoc, hu, one_mul]
    _ = (-1) ^ (Fintype.card ι - 1) * ((-1) ^ (Fintype.card ι - 1) * s.prod) := by rw [h]
    _ = s.prod := by rw [← mul_assoc, hu, one_mul]

end Charpoly

/-! ## 4. The genus form: the numerator of the mass divides the cusp determinant -/

section Genus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `q.num ∣ x` whenever `x = c · q` with `x, c` integers. -/
theorem num_dvd_of_eq_mul {q : ℚ} {x c : ℤ} (h : (x : ℚ) = c * q) : q.num ∣ x := by
  have h1 : (x : ℚ) * q.den = c * q.num := by
    rw [h, mul_assoc, Rat.mul_den_eq_num]
  have h2 : x * (q.den : ℤ) = c * q.num := by exact_mod_cast h1
  have hcop : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact q.reduced
  exact hcop.dvd_of_dvd_mul_right ⟨c, by rw [h2, mul_comm]⟩

/-- **The mass law for a genus.** Classes `ι` with automorphism orders `aut`, a gluing `B` with constant row sums `N`,
reciprocal for the masses `1/|Autᵢ|` (`Bᵢⱼ |Autⱼ| = Bⱼᵢ |Autᵢ|`): the numerator of the mass `∑ᵢ 1/|Autᵢ|` divides the
cusp determinant `Tr adj(N·I − B)`. -/
theorem massNum_dvd_cuspDet (aut : ι → ℕ) (haut : ∀ i, 0 < aut i) (B : Matrix ι ι ℤ) (N : ℤ)
    (hrow : ∀ i, ∑ j, B i j = N) (hrec : ∀ i j, B i j * aut j = B j i * aut i) :
    (∑ i, (1 : ℚ) / aut i).num ∣ cuspDet N B := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [cuspDet, trace]
  let f := Int.castRingHom ℚ
  let Bq : Matrix ι ι ℚ := f.mapMatrix B
  have hL : f.mapMatrix (cuspOp N B) = cuspOp (N : ℚ) Bq := by
    ext i j
    simp only [Bq, f, cuspOp, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, eq_intCast]
    split_ifs <;> push_cast <;> ring
  let w : ι → ℚ := fun i => 1 / aut i
  have hautq : ∀ i, (aut i : ℚ) ≠ 0 := fun i => by exact_mod_cast (haut i).ne'
  have hw : w ≠ 0 := fun h => by
    have := congrFun h i₀
    simp [w, hautq i₀] at this
  have hrowq : ∀ i, ∑ j, Bq i j = N := fun i => by
    simp only [Bq, f, RingHom.mapMatrix_apply, map_apply, eq_intCast]
    exact_mod_cast hrow i
  have hrecq : ∀ i j, w i * Bq i j = w j * Bq j i := by
    intro i j
    have hq : (B i j : ℚ) * aut j = B j i * aut i := by exact_mod_cast hrec i j
    simp only [w, Bq, f, RingHom.mapMatrix_apply, map_apply, eq_intCast]
    field_simp [hautq i, hautq j]
    linear_combination hq
  obtain ⟨c, hc⟩ := adjugate_eq_const_mul_of_field (cuspOp (N : ℚ) Bq) (cuspOp_mulVec_one hrowq) hw
    (vecMul_cuspOp_eq_zero (left_eigen_of_reciprocal hrowq hrecq))
  have hadj : ∀ i j, ((cuspOp N B).adjugate i j : ℚ) = c * w j := by
    intro i j
    rw [← hc, ← hL, ← RingHom.map_adjugate]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rfl
  refine num_dvd_of_eq_mul (c := aut i₀ * (cuspOp N B).adjugate i₀ i₀) ?_
  have hcc : ((aut i₀ * (cuspOp N B).adjugate i₀ i₀ : ℤ) : ℚ) = c := by
    push_cast
    rw [hadj i₀ i₀]
    simp only [w]
    field_simp [hautq i₀]
  rw [hcc, cuspDet, trace, mul_sum]
  push_cast
  exact sum_congr rfl fun i _ => by rw [Matrix.diag, hadj i i]

/-- The `p`-neighbour gluing of a glued genus as an integer matrix. -/
def nbrZ (G : RH.GluedGenus) (p : ℕ) : Matrix G.ι G.ι ℤ := Matrix.of fun i j => (G.nbr p i j : ℤ)

/-- **The mass law on a glued genus**: if every class has `N` neighbours at `p` and the gluing is reciprocal
(`RH.GluedGenus.BalancedAt`), the numerator of the mass divides the cusp determinant. -/
theorem genus_mass_law (G : RH.GluedGenus) (p N : ℕ) (hrow : ∀ i, ∑ j, G.nbr p i j = N)
    (hbal : G.BalancedAt p) : G.mass.num ∣ cuspDet (N : ℤ) (nbrZ G p) :=
  massNum_dvd_cuspDet G.aut G.aut_pos _ _ (fun i => by simp only [nbrZ, of_apply]; exact_mod_cast hrow i)
    (fun i j => by simp only [nbrZ, of_apply]; exact_mod_cast hbal i j)

/-- **Every rung `8k`, every prime `p`**: on the shtuka of rank `8k`, a reciprocal `p`-neighbour gluing (with Kneser's
`photonCount (8k) p` neighbours per class) has the numerator of the mass dividing its cusp determinant. -/
theorem shtuka_mass_law {k : ℕ} (S : Shtuka k) {p : ℕ} (hp : p.Prime) (hbal : S.G.BalancedAt p) :
    S.G.mass.num ∣ cuspDet (photonCount (8 * k) p : ℤ) (nbrZ S.G p) :=
  genus_mass_law S.G p _ (S.kneser p hp) hbal

/-- **With Siegel's mass formula** (the hypothesis `mass = siegelMass (8k)`, cited): the numerator of Siegel's mass,
a product of Bernoulli numerators, divides the cusp determinant at every prime. -/
theorem shtuka_siegel_law {k : ℕ} (S : Shtuka k) {p : ℕ} (hp : p.Prime) (hbal : S.G.BalancedAt p)
    (hsiegel : S.G.mass = RH.GluedGenus.siegelMass (8 * k)) :
    (RH.GluedGenus.siegelMass (8 * k)).num ∣ cuspDet (photonCount (8 * k) p : ℤ) (nbrZ S.G p) :=
  hsiegel ▸ shtuka_mass_law S hp hbal

theorem prod_Icc_one_eq_prod_range (f : ℕ → ℚ) (n : ℕ) : ∏ j ∈ Icc 1 n, f j = ∏ j ∈ range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]

/-- The tree's two forms of Siegel's mass agree: `RH.GluedGenus.siegelMass = RH.Rank24Ladder.siegelMass`. -/
theorem siegelMass_eq (n : ℕ) : RH.GluedGenus.siegelMass n = RH.Rank24Ladder.siegelMass n := by
  unfold RH.GluedGenus.siegelMass RH.Rank24Ladder.siegelMass
  rw [prod_Icc_one_eq_prod_range]
  push_cast
  rfl

end Genus

/-! ## 5. Rank 16: 691 in every gap, from reciprocity alone -/

section Rank16

/-- The automorphism orders of the rank-16 classes `E₈ ⊕ E₈` and `D₁₆⁺` (as in `RH.GluedGenus.rank16`). -/
def aut16 : Fin 2 → ℕ := ![2 * 696729600 ^ 2, 2 ^ 15 * Nat.factorial 16]

theorem aut16_pos : ∀ i, 0 < aut16 i := by
  intro i
  fin_cases i <;> simp [aut16, Nat.factorial_pos]

/-- They are `RH.ExchangeCoupling.autE` and `autD`. -/
theorem aut16_eq : (aut16 0 : ℝ) = RH.ExchangeCoupling.autE ∧ (aut16 1 : ℝ) = RH.ExchangeCoupling.autD := by
  refine ⟨?_, ?_⟩ <;> norm_num [aut16, RH.ExchangeCoupling.autE, RH.ExchangeCoupling.autD, Nat.factorial]

/-- **`(|Aut E| + |Aut D|)/gcd = 405 + 286 = 691`**: the integer weights are `m_E = 286`, `m_D = 405`. -/
theorem aut16_weights :
    aut16 0 / Nat.gcd (aut16 0) (aut16 1) = 405 ∧ aut16 1 / Nat.gcd (aut16 0) (aut16 1) = 286 ∧
      (aut16 0 + aut16 1) / Nat.gcd (aut16 0) (aut16 1) = 691 := by
  decide +kernel

/-- The rank-16 mass `1/|Aut E| + 1/|Aut D|` is Siegel's, `691/277667181515243520000`. -/
theorem mass16_eq : ∑ i, (1 : ℚ) / aut16 i = RH.Rank24Ladder.siegelMass 16 := by
  rw [RH.Rank24Ladder.siegelMass_16, Fin.sum_univ_two]
  simp [aut16, Nat.factorial]
  norm_num

theorem mass16_num : (∑ i, (1 : ℚ) / aut16 i).num = 691 := by
  rw [mass16_eq, RH.Rank24Ladder.siegelMass_16]
  decide +kernel

/-- **Rank 16, every prime**: any reciprocal integer gluing of `E₈ ⊕ E₈` and `D₁₆⁺` (row sums `N`,
`b·|Aut D| = c·|Aut E|`) has its one cusp gap `b + c` divisible by 691. -/
theorem rank16_mass_law (B : Matrix (Fin 2) (Fin 2) ℤ) (N : ℤ) (hrow : ∀ i, ∑ j, B i j = N)
    (hrec : B 0 1 * aut16 1 = B 1 0 * aut16 0) : (691 : ℤ) ∣ B 0 1 + B 1 0 := by
  have h := massNum_dvd_cuspDet aut16 aut16_pos B N hrow (by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hrec
    · exact hrec.symm
    · rfl)
  rwa [mass16_num, cuspDet_fin_two N B hrow] at h

/-- **The same on the tree's rank-16 genus** (`RH.GluedGenus.rank16`), at every `p` where the gluing is reciprocal
with constant row sums. -/
theorem rank16_genus_law (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p N : ℕ)
    (hrow : ∀ i, ∑ j, (RH.GluedGenus.rank16 nbrOdd).nbr p i j = N)
    (hbal : (RH.GluedGenus.rank16 nbrOdd).BalancedAt p) :
    691 ∣ (RH.GluedGenus.rank16 nbrOdd).nbr p 0 1 + (RH.GluedGenus.rank16 nbrOdd).nbr p 1 0 := by
  have h := genus_mass_law _ p N hrow hbal
  have hm : (RH.GluedGenus.rank16 nbrOdd).mass.num = 691 := mass16_num
  have hrowZ : ∀ i, ∑ j, nbrZ (RH.GluedGenus.rank16 nbrOdd) p i j = (N : ℤ) := fun i => by
    simp only [nbrZ, of_apply]
    exact_mod_cast hrow i
  rw [hm, cuspDet_fin_two _ _ hrowZ] at h
  simp only [nbrZ, of_apply] at h
  exact_mod_cast h

/-- **At `p = 2`** the tree's measured gluing `nbr16Two` gives `18225 + 12870 = 31095`, divisible by 691 from
reciprocity (`RH.GluedGenus.balancedAt_rank16_two`). -/
theorem rank16_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    691 ∣ (RH.GluedGenus.rank16 nbrOdd).nbr 2 0 1 + (RH.GluedGenus.rank16 nbrOdd).nbr 2 1 0 ∧
      (RH.GluedGenus.rank16 nbrOdd).nbr 2 0 1 + (RH.GluedGenus.rank16 nbrOdd).nbr 2 1 0 = 31095 := by
  refine ⟨rank16_genus_law nbrOdd 2 32895 (fun i => ?_) (RH.GluedGenus.balancedAt_rank16_two nbrOdd), ?_⟩
  · fin_cases i <;> simp [RH.GluedGenus.nbr16Two, Fin.sum_univ_two]
  · simp [RH.GluedGenus.nbr16Two]

/-- `691 ≡ 3 (mod 4)`: `−1` is not a square mod 691, so `691 ∤ 1 + x²`. -/
theorem not_dvd_one_add_sq (x : ℤ) : ¬ (691 : ℤ) ∣ 1 + x ^ 2 := by
  intro h
  have h1 : ((1 + x ^ 2 : ℤ) : ZMod 691) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  push_cast at h1
  have key : ∀ y : ZMod 691, 1 + y ^ 2 ≠ 0 := by decide +kernel
  exact key _ h1

/-- `RH.ExchangeCoupling`'s gap: `N₁₆(p) − λ₁₆(p) = (1 + p + p² + p³)(1 + p¹¹ − τ)`. -/
theorem N16_sub_lam16 (p τ : ℝ) :
    RH.ExchangeCoupling.N16 p - RH.ExchangeCoupling.lam16 p τ = (1 + p + p ^ 2 + p ^ 3) * (1 + p ^ 11 - τ) := by
  unfold RH.ExchangeCoupling.N16 RH.ExchangeCoupling.lam16
  ring

/-- `[4]_p = (1 + p)(1 + p²)`. -/
theorem bracket_four (x : ℤ) : bracket 4 x = (1 + x) * (1 + x ^ 2) := by
  simp [bracket, sum_range_succ]
  ring

/-- **Ramanujan's congruence from reciprocity.** If a reciprocal integer gluing of the rank-16 classes has row sums
`N₁₆(p) = photonPoly 16 p` and its matter eigenvalue `N − (b + c)` is the `Δ` block `rank16Matter τ p`
(Chenevier–Lannes; cited), then `691 ∣ (1 + p + p² + p³)(1 + p¹¹ − τ)`, and `691 ∣ 1 + p¹¹ − τ` whenever
`p ≢ −1 (mod 691)`. The converse direction of `RH.ExchangeCoupling.gap_dvd_691`. -/
theorem rank16_ramanujan (B : Matrix (Fin 2) (Fin 2) ℤ) (p τ : ℤ) (hrow : ∀ i, ∑ j, B i j = photonPoly 16 p)
    (hrec : B 0 1 * aut16 1 = B 1 0 * aut16 0)
    (hmatter : photonPoly 16 p - (B 0 1 + B 1 0) = rank16Matter τ p) :
    (691 : ℤ) ∣ bracket 4 p * (1 + p ^ 11 - τ) ∧ (¬ (691 : ℤ) ∣ 1 + p → (691 : ℤ) ∣ 1 + p ^ 11 - τ) := by
  have hgap : B 0 1 + B 1 0 = bracket 4 p * (1 + p ^ 11 - τ) := by
    rw [← photonPoly_16_sub_rank16Matter, ← hmatter]
    ring
  have h := rank16_mass_law B _ hrow hrec
  rw [hgap] at h
  refine ⟨h, fun hn => ?_⟩
  have hp : Prime (691 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  rw [bracket_four] at h
  rcases hp.dvd_or_dvd h with h1 | h1
  · rcases hp.dvd_or_dvd h1 with h2 | h2
    · exact absurd h2 hn
    · exact absurd h2 (not_dvd_one_add_sq p)
  · exact h1

end Rank16

/-! ## 6. Rank 24: the Niemeier genus, and the breaks of the ζ ladder in every gap -/

section Rank24

open UpperHalfPlane ModularForm Polynomial
open RH.LeechLock (tau f16)
open RH.Rank24Ladder (f18 f20 f22 ikedaMode deltaMode sym2Mode)

/-- The automorphism orders of the 24 classes (23 Niemeier lattices and Leech), `RH.Rank24Ladder.niemeier`. -/
def niemeierAut (i : Fin niemeier.length) : ℕ := (niemeier.get i).aut

theorem niemeierAut_pos : ∀ i, 0 < niemeierAut i := by
  decide +kernel

/-- **`∑ 1/|Aut L|` over the 24 classes is Siegel's rank-24 mass** (`RH.Rank24Ladder.mass_eq_sum_inv_aut`). -/
theorem sum_inv_niemeierAut : ∑ i, (1 : ℚ) / niemeierAut i = RH.Rank24Ladder.siegelMass 24 := by
  rw [← RH.Rank24Ladder.mass_eq_sum_inv_aut, ← List.sum_ofFn]
  congr 1

/-- **Rank 24, every prime**: any reciprocal integer gluing of the 24 Niemeier classes with constant row sums has
`131·283·593·617·691²·3617·43867 ∣ g`, that is `691·N₁₂N₁₆N₁₈N₂₀N₂₂ ∣ g` with `N_k` the numerator of `ζ(1 − k)`. -/
theorem niemeier_mass_law (B : Matrix (Fin niemeier.length) (Fin niemeier.length) ℤ) (N : ℤ)
    (hrow : ∀ i, ∑ j, B i j = N) (hrec : ∀ i j, B i j * niemeierAut j = B j i * niemeierAut i) :
    (1027637932586061520960267 : ℤ) ∣ cuspDet N B ∧
      691 * ((RH.ZetaLadder.zetaNeg 12).num * (RH.ZetaLadder.zetaNeg 16).num * (RH.ZetaLadder.zetaNeg 18).num *
        (RH.ZetaLadder.zetaNeg 20).num * (RH.ZetaLadder.zetaNeg 22).num) ∣ cuspDet N B := by
  have h := massNum_dvd_cuspDet niemeierAut niemeierAut_pos B N hrow hrec
  rw [sum_inv_niemeierAut] at h
  refine ⟨?_, ?_⟩
  · rwa [RH.Rank24Ladder.siegelMass_24_num_den.1] at h
  · rwa [RH.ZetaLadder.siegelMass_24_num_eq_breaks] at h

/-- **The rung `k = 3` of the shtuka**: with Siegel's mass formula (cited) as the hypothesis, the breaks of the ζ
ladder below 24, `691·N₁₂N₁₆N₁₈N₂₀N₂₂`, divide the cusp determinant of every reciprocal `p`-neighbour gluing. -/
theorem shtuka24_breaks_law (S : Shtuka 3) {p : ℕ} (hp : p.Prime) (hbal : S.G.BalancedAt p)
    (hsiegel : S.G.mass = RH.GluedGenus.siegelMass 24) :
    691 * ((RH.ZetaLadder.zetaNeg 12).num * (RH.ZetaLadder.zetaNeg 16).num * (RH.ZetaLadder.zetaNeg 18).num *
        (RH.ZetaLadder.zetaNeg 20).num * (RH.ZetaLadder.zetaNeg 22).num) ∣
      cuspDet (photonCount 24 p : ℤ) (nbrZ S.G p) := by
  have h := shtuka_mass_law S hp hbal
  rw [hsiegel, siegelMass_eq, RH.ZetaLadder.siegelMass_24_num_eq_breaks] at h
  exact h

/-- Nebe–Venkov's 24 eigenvalues of `T₂` on the Niemeier genus, in descending order (cited: Dummigan–Fretwell,
arXiv:2003.08703, §3; Arthur parameters by Chenevier–Lannes). The first is the photon `N₂₄(2)`. -/
def nebeVenkovT2 : List ℤ :=
  [8390655, 4192830, 2098332, 1049832, 533160, 519120, 268560, 244800, 145152, 126000, 99792, 91152, 89640, 69552,
    51552, 45792, 35640, 21600, 17280, 5040, -7920, -16128, -48528, -98280]

/-- The 23 cusp gaps at `p = 2`: `N₂₄(2) − λᵢ`, `i = 2, …, 24`. -/
def cuspGaps2 : List ℤ := nebeVenkovT2.tail.map fun l => 8390655 - l

theorem cuspGaps2_length : cuspGaps2.length = 23 ∧ nebeVenkovT2.length = 24 := ⟨rfl, rfl⟩

/-- The photon count at rank 24, `p = 2`, is the first eigenvalue. -/
theorem photonCount_24_two : (photonCount 24 2 : ℤ) = 8390655 := by
  simp [photonCount, sum_range_succ]

/-- **Seven of Nebe–Venkov's eigenvalues are the tree's mode traces** (`RH.Rank24Ladder.modes_two`,
`leech_row_eigen`): entries 1, 2, 3, 5, 11, 13, 24. -/
theorem nebeVenkov_tree_modes :
    ((nebeVenkovT2.getD 0 0 : ℤ) : ℂ) = photonPoly 24 (2 : ℂ) ∧
      ((nebeVenkovT2.getD 1 0 : ℤ) : ℂ) = sym2Mode (tau 2) (2 : ℂ) ∧
      ((nebeVenkovT2.getD 2 0 : ℤ) : ℂ) = ikedaMode 2 ((qExpansion 1 f22).coeff 2) (2 : ℂ) ∧
      ((nebeVenkovT2.getD 4 0 : ℤ) : ℂ) = ikedaMode 4 ((qExpansion 1 f20).coeff 2) (2 : ℂ) ∧
      ((nebeVenkovT2.getD 10 0 : ℤ) : ℂ) = ikedaMode 6 ((qExpansion 1 f18).coeff 2) (2 : ℂ) ∧
      ((nebeVenkovT2.getD 12 0 : ℤ) : ℂ) = ikedaMode 8 ((qExpansion 1 f16).coeff 2) (2 : ℂ) ∧
      ((nebeVenkovT2.getD 23 0 : ℤ) : ℂ) = deltaMode (tau 2) (2 : ℂ) := by
  obtain ⟨h0, h12, h16, h18, h20, h22⟩ := RH.Rank24Ladder.modes_two
  have hs := RH.Rank24Ladder.leech_row_eigen.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, show nebeVenkovT2.getD 0 0 = 8390655 from rfl]; norm_num
  · rw [hs, show nebeVenkovT2.getD 1 0 = 4192830 from rfl]; norm_num
  · rw [h22, show nebeVenkovT2.getD 2 0 = 2098332 from rfl]; norm_num
  · rw [h20, show nebeVenkovT2.getD 4 0 = 533160 from rfl]; norm_num
  · rw [h18, show nebeVenkovT2.getD 10 0 = 99792 from rfl]; norm_num
  · rw [h16, show nebeVenkovT2.getD 12 0 = 89640 from rfl]; norm_num
  · rw [h12, show nebeVenkovT2.getD 23 0 = -98280 from rfl]; norm_num

/-- **The rank-24 mass numerator divides the product of the 23 cusp gaps at `p = 2`.** -/
theorem cuspGaps2_prod_dvd : (1027637932586061520960267 : ℤ) ∣ cuspGaps2.prod := by
  decide +kernel

/-- And so the breaks of the ζ ladder below 24 divide it. -/
theorem cuspGaps2_prod_dvd_breaks :
    691 * ((RH.ZetaLadder.zetaNeg 12).num * (RH.ZetaLadder.zetaNeg 16).num * (RH.ZetaLadder.zetaNeg 18).num *
        (RH.ZetaLadder.zetaNeg 20).num * (RH.ZetaLadder.zetaNeg 22).num) ∣ cuspGaps2.prod := by
  rw [← RH.ZetaLadder.siegelMass_24_num_eq_breaks, RH.Rank24Ladder.siegelMass_24_num_den.1]
  exact cuspGaps2_prod_dvd

/-- **The law and the table agree at `p = 2`**: for a reciprocal integer gluing of the Niemeier classes with
`N₂₄(2)` neighbours per class whose cusp operator has Nebe–Venkov's gaps as its nonzero spectrum (cited), the cusp
determinant is the product of the 23 gaps, and the law alone puts the mass numerator in it. -/
theorem rank24_two_consistency (B : Matrix (Fin niemeier.length) (Fin niemeier.length) ℤ)
    (hrow : ∀ i, ∑ j, B i j = 8390655) (hrec : ∀ i j, B i j * niemeierAut j = B j i * niemeierAut i)
    (hspec : (cuspOp (8390655 : ℤ) B).charpoly = X * (((cuspGaps2 : Multiset ℤ)).map fun μ => X - C μ).prod) :
    cuspDet (8390655 : ℤ) B = cuspGaps2.prod ∧ (1027637932586061520960267 : ℤ) ∣ cuspDet (8390655 : ℤ) B := by
  have : Nonempty (Fin niemeier.length) := ⟨⟨0, by decide⟩⟩
  refine ⟨?_, (niemeier_mass_law B _ hrow hrec).1⟩
  rw [cuspDet, trace_adjugate_eq_prod _ _ hspec, Multiset.prod_coe]

end Rank24

/-! ## 6b. Rank 32: the breaks of weights 12 to 30 -/

section Rank32

open RH.ZetaLadder (zetaNeg bT)

/-- Siegel's mass from the ζ ladder's Bernoulli table, at every rank `4 ≤ n ≤ 102`. -/
theorem siegelMass_eq_bT {n : ℕ} (h4 : 4 ≤ n) (hn : n ≤ 102) :
    RH.Rank24Ladder.siegelMass n =
      |bT (n / 2)| / n * ∏ j ∈ range (n / 2 - 1), |bT (2 * (j + 1))| / (4 * (j + 1)) := by
  unfold RH.Rank24Ladder.siegelMass
  rw [RH.ZetaLadder.bernoulli_eq_bT (by omega) (by omega)]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [RH.ZetaLadder.bernoulli_eq_bT (by omega) (by omega)]

/-- **The rank-32 mass numerator is `3617` times the breaks of weights 12 to 30**:
`3617 · N₁₂N₁₆N₁₈N₂₀N₂₂N₂₄N₂₆N₂₈N₃₀`. -/
theorem siegelMass_32_num_eq_breaks :
    (RH.Rank24Ladder.siegelMass 32).num = 3617 * ((zetaNeg 12).num * (zetaNeg 16).num * (zetaNeg 18).num *
      (zetaNeg 20).num * (zetaNeg 22).num * (zetaNeg 24).num * (zetaNeg 26).num * (zetaNeg 28).num *
      (zetaNeg 30).num) := by
  obtain ⟨h12, h16, h18, h20, h22, h24, h26, h28, h30, -, -⟩ := RH.ZetaLadder.breaks_primes
  rw [h12, h16, h18, h20, h22, h24, h26, h28, h30, siegelMass_eq_bT (by norm_num) (by norm_num)]
  decide +kernel

/-- **The rung `k = 4` of the shtuka**: with Siegel's mass formula (cited), `3617 · N₁₂N₁₆ ⋯ N₃₀` divides the cusp
determinant of every reciprocal `p`-neighbour gluing of the rank-32 genus. -/
theorem shtuka32_breaks_law (S : Shtuka 4) {p : ℕ} (hp : p.Prime) (hbal : S.G.BalancedAt p)
    (hsiegel : S.G.mass = RH.GluedGenus.siegelMass 32) :
    3617 * ((zetaNeg 12).num * (zetaNeg 16).num * (zetaNeg 18).num * (zetaNeg 20).num * (zetaNeg 22).num *
      (zetaNeg 24).num * (zetaNeg 26).num * (zetaNeg 28).num * (zetaNeg 30).num) ∣
      cuspDet (photonCount 32 p : ℤ) (nbrZ S.G p) := by
  have h := shtuka_mass_law S hp hbal
  rw [hsiegel, siegelMass_eq, siegelMass_32_num_eq_breaks] at h
  exact h

end Rank32

/-! ## 7. Companions: the `n`-class exchange and the photon's share of the closed walks -/

section Walks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- **The `n`-class exchange**: at weights `π` with `∑ πᵢ = 1`, the share of steps that change class is
`½ ∑_{i≠j} πᵢBᵢⱼ/N = ½(1 − ∑ πᵢBᵢᵢ/N)`. -/
theorem exchange_eq {B : Matrix ι ι K} {N : K} (hN : N ≠ 0) (hrow : ∀ i, ∑ j, B i j = N) {π : ι → K}
    (hπ : ∑ i, π i = 1) :
    1 / 2 * ∑ i, ∑ j ∈ univ.erase i, π i * B i j / N = 1 / 2 * (1 - ∑ i, π i * B i i / N) := by
  congr 1
  have h : ∀ i, ∑ j ∈ univ.erase i, π i * B i j / N = π i - π i * B i i / N := by
    intro i
    rw [sum_erase_eq_sub (mem_univ i), ← sum_div, ← mul_sum, hrow, mul_div_cancel_right₀ _ hN]
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, hπ]

/-- The same at the mass weights `π = m/∑m`. -/
theorem exchange_eq_mass {B : Matrix ι ι K} {N : K} (hN : N ≠ 0) (hrow : ∀ i, ∑ j, B i j = N) {m : ι → K}
    (hm : ∑ i, m i ≠ 0) :
    1 / 2 * ∑ i, ∑ j ∈ univ.erase i, m i / (∑ k, m k) * B i j / N =
      1 / 2 * (1 - ∑ i, m i / (∑ k, m k) * B i i / N) :=
  exchange_eq hN hrow (by rw [← sum_div, div_self hm])

/-- The photon projector `P = 𝟏 πᵀ`. -/
def photonProj (π : ι → K) : Matrix ι ι K := Matrix.of fun _ j => π j

/-- **The photon split**: with row sums `N`, `πᵀB = N πᵀ` and `∑ π = 1`, `Bᵏ = Nᵏ·𝟏πᵀ + (B − N·𝟏πᵀ)ᵏ` for `k ≥ 1`. -/
theorem pow_eq_photon_add_matter {B : Matrix ι ι K} {N : K} (hrow : ∀ i, ∑ j, B i j = N) {π : ι → K}
    (hπ : ∑ i, π i = 1) (hleft : ∀ j, ∑ i, π i * B i j = N * π j) (k : ℕ) :
    B ^ (k + 1) = N ^ (k + 1) • photonProj π + (B - N • photonProj π) ^ (k + 1) := by
  set P := photonProj π with hPdef
  set R := B - N • P with hR
  have hPP : P * P = P := by
    ext i j
    simp [hPdef, photonProj, mul_apply, ← sum_mul, hπ]
  have hBP : B * P = N • P := by
    ext i j
    simp [hPdef, photonProj, mul_apply, ← sum_mul, hrow]
  have hPB : P * B = N • P := by
    ext i j
    simp [hPdef, photonProj, mul_apply, hleft]
  have hRP : R * P = 0 := by rw [hR, sub_mul, hBP, smul_mul_assoc, hPP, sub_self]
  have hPR : P * R = 0 := by rw [hR, mul_sub, hPB, mul_smul_comm, hPP, sub_self]
  have hB : B = N • P + R := by rw [hR]; abel
  induction k with
  | zero => simp only [zero_add, pow_one]; exact hB
  | succ k ih =>
    have hRkP : R ^ (k + 1) * P = 0 := by rw [pow_succ, mul_assoc, hRP, mul_zero]
    rw [pow_succ B (k + 1), ih]
    conv_lhs => rw [hB]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hPP, hPR, hRkP, smul_zero, add_zero, zero_add,
      smul_smul]
    rw [← pow_succ', ← pow_succ]

/-- **The photon's share of the closed walks**: `(Bᵏ)ᵥᵥ = Nᵏ πᵥ + ((B − N·𝟏πᵀ)ᵏ)ᵥᵥ` (`k ≥ 1`). -/
theorem closedWalks_eq {B : Matrix ι ι K} {N : K} (hrow : ∀ i, ∑ j, B i j = N) {π : ι → K}
    (hπ : ∑ i, π i = 1) (hleft : ∀ j, ∑ i, π i * B i j = N * π j) (k : ℕ) (v : ι) :
    (B ^ (k + 1)) v v = N ^ (k + 1) * π v + ((B - N • photonProj π) ^ (k + 1)) v v := by
  rw [pow_eq_photon_add_matter hrow hπ hleft k]
  simp [photonProj]

/-- Summed over the classes: `Tr Bᵏ = Nᵏ + Tr (B − N·𝟏πᵀ)ᵏ`. -/
theorem trace_pow_eq {B : Matrix ι ι K} {N : K} (hrow : ∀ i, ∑ j, B i j = N) {π : ι → K}
    (hπ : ∑ i, π i = 1) (hleft : ∀ j, ∑ i, π i * B i j = N * π j) (k : ℕ) :
    (B ^ (k + 1)).trace = N ^ (k + 1) + ((B - N • photonProj π) ^ (k + 1)).trace := by
  rw [pow_eq_photon_add_matter hrow hπ hleft k, trace_add, trace_smul]
  simp [photonProj, trace, hπ]

/-- **At the mass weights**: for a reciprocal gluing (`mᵢBᵢⱼ = mⱼBⱼᵢ`), the photon's share of the closed walks at
`v` is `Nᵏ πᵥ` with `πᵥ = mᵥ/∑m`. -/
theorem closedWalks_eq_mass {B : Matrix ι ι K} {N : K} (hrow : ∀ i, ∑ j, B i j = N) {m : ι → K}
    (hm : ∑ i, m i ≠ 0) (hrec : ∀ i j, m i * B i j = m j * B j i) (k : ℕ) (v : ι) :
    (B ^ (k + 1)) v v = N ^ (k + 1) * (m v / ∑ i, m i) +
      ((B - N • photonProj fun i => m i / ∑ i, m i) ^ (k + 1)) v v := by
  refine closedWalks_eq hrow (by rw [← sum_div, div_self hm]) (fun j => ?_) k v
  have h := left_eigen_of_reciprocal hrow hrec j
  calc ∑ i, m i / (∑ l, m l) * B i j = (∑ i, m i * B i j) / ∑ l, m l := by
        rw [sum_div]; exact sum_congr rfl fun i _ => by ring
    _ = N * (m j / ∑ i, m i) := by rw [h]; ring

end Walks

end RH.ShtukaMassLaw
