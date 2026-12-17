import Mathlib
import Plans.Nov17.LatticeClasses
set_option maxHeartbeats 4000000

/-!
# Ramanujan for a half-step family from Eichler–Shimura and Weil (2026-11-19)

The algebra that finishes the FLT chain of `NOTES.md` (steps 3, 4 and 5) and lands it in
`YangMills.HalfStepFamily.Ramanujan` (`ym_gap_newer/LatticeClasses.lean`). No FLT import: the FLT theorems are the
hypotheses of the two doors at the end.

* `realPoly P ℓ`: the resultant in `X` of `P(X)` and `X² − YX + ℓ`, a polynomial in `Y` over `ℤ`.
* `realPoly_root`: if every complex root of `P` has norm `√ℓ`, every complex root of `realPoly P ℓ` is real and at most
  `2√ℓ` in absolute value.
* `realPoly_aeval_eq_zero`: on an abelian group, `σ² − Tσ + ℓ = 0` (Eichler–Shimura) and `P(σ) = 0` (Weil), with `σ`
  onto, give `realPoly P ℓ (T) = 0`.
* `norm_sq_le_of_aeval_eq_zero`: for a self-adjoint `A` and `R(A)u = 0`, `‖Au‖² ≤ c‖u‖²` when every real root of `R` has
  square at most `c`.
* `ramanujan_of_aeval`: the same for a mass-balanced count matrix on the mass-zero vectors (conjugating by `√mass`).
* `ramanujan_of_weil`, `ramanujan_of_eichlerShimura_weil`: the doors into `HalfStepFamily.Ramanujan`.
-/

open Polynomial Matrix

namespace RH.FLTRamanujan

/-- `X² − Y X + ℓ` over `ℤ[Y]`: the Eichler–Shimura quadratic with `T_ℓ` as the variable `Y`. -/
noncomputable def esQuad (ℓ : ℕ) : (ℤ[X])[X] := X ^ 2 - C (X : ℤ[X]) * X + C (C (ℓ : ℤ))

/-- The resultant in `X` of `P(X)` and `X² − Y X + ℓ`: a polynomial in `Y` that `T_ℓ` satisfies whenever its Frobenius
satisfies `P` and the Eichler–Shimura relation. -/
noncomputable def realPoly (P : ℤ[X]) (ℓ : ℕ) : ℤ[X] :=
  (P.map (C : ℤ →+* ℤ[X])).resultant (esQuad ℓ) P.natDegree 2

/-- If every complex root of the monic `P` has norm `√ℓ`, every complex root of `realPoly P ℓ` is real with absolute
value at most `2√ℓ`. On the proof path: it turns Weil's bound for Frobenius into Ramanujan's bound for `T_ℓ`. -/
theorem realPoly_root (P : ℤ[X]) (hP : P.Monic) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hroots : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ)
    (y : ℂ) (hy : ((realPoly P ℓ).map (Int.castRingHom ℂ)).IsRoot y) :
    y.im = 0 ∧ |y.re| ≤ 2 * Real.sqrt ℓ := by
  set φ : ℤ[X] →+* ℂ := eval₂RingHom (Int.castRingHom ℂ) y with hφ
  have h1 : φ (realPoly P ℓ) = 0 := by
    rw [IsRoot, eval_map] at hy
    simpa [φ] using hy
  have h2 : ((P.map C).map φ).resultant ((esQuad ℓ).map φ) P.natDegree 2 = 0 := by
    rw [resultant_map_map]; exact h1
  have hPφ : (P.map C).map φ = P.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]; congr 1; ext x; simp [φ]
  have hgφ : (esQuad ℓ).map φ = X ^ 2 - C y * X + C (ℓ : ℂ) := by
    simp [esQuad, φ]
  rw [hPφ, hgφ] at h2
  set Pc := P.map (Int.castRingHom ℂ) with hPc_def
  set g : ℂ[X] := X ^ 2 - C y * X + C (ℓ : ℂ) with hg_def
  have hPc : Pc.Monic := hP.map _
  have hgdeg : g.natDegree = 2 := by
    rw [hg_def]; compute_degree!
  have hg : g.Monic := by
    rw [Monic, leadingCoeff, hgdeg, hg_def]; simp
  have hPdeg : Pc.natDegree = P.natDegree := hP.natDegree_map _
  rw [← hPdeg, ← hgdeg] at h2
  rw [resultant_eq_prod_roots_sub Pc g hPc hg (IsAlgClosed.splits _) (IsAlgClosed.splits _),
    Multiset.prod_eq_zero_iff, Multiset.mem_map] at h2
  obtain ⟨⟨α, β⟩, hmem, hab⟩ := h2
  rw [Multiset.mem_product] at hmem
  obtain ⟨hα, hβ⟩ := hmem
  have hαβ : α = β := sub_eq_zero.mp hab
  subst hαβ
  have hαP : Pc.IsRoot α := (mem_roots hPc.ne_zero).mp hα
  have hαg : g.IsRoot α := (mem_roots hg.ne_zero).mp hβ
  have hnorm : ‖α‖ = Real.sqrt ℓ := hroots α hαP
  have hα0 : α ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm
    exact (Real.sqrt_pos.mpr (by exact_mod_cast hℓ)).ne' hnorm.symm
  have hquad : α ^ 2 - y * α + ℓ = 0 := by
    have := hαg; rw [IsRoot, hg_def] at this; simpa using this
  have hℓc : (ℓ : ℂ) = α * (starRingEnd ℂ) α := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, Real.sq_sqrt (by positivity)]
    push_cast; rfl
  have hy' : y = α + (starRingEnd ℂ) α := by
    have : α * (α + (starRingEnd ℂ) α - y) = 0 := by
      linear_combination hquad - hℓc
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hα0
    · linear_combination -h
  rw [hy', Complex.add_conj]
  refine ⟨by simp, ?_⟩
  simp only [Complex.ofReal_re]
  rw [abs_mul, abs_two]
  have := Complex.abs_re_le_norm α
  rw [hnorm] at this
  linarith

/-- On an abelian group, `σ² − Tσ + ℓ = 0` with `σ` onto makes `T` commute with `σ`. -/
theorem commute_of_es {G : Type*} [AddCommGroup G] (ℓ : ℕ) (σ T : Module.End ℤ G)
    (hσ : Function.Surjective σ) (hES : ∀ x, σ (σ x) - T (σ x) + ℓ • x = 0) : Commute T σ := by
  have hrel : T * σ = σ * σ + (ℓ : Module.End ℤ G) := by
    ext x; have := hES x; simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.natCast_apply]
    rw [sub_add_eq_add_sub, sub_eq_zero] at this; exact this.symm
  have hD : (σ * T - T * σ) * σ = 0 := by
    rw [sub_mul, mul_assoc, hrel, mul_add, add_mul, (Nat.cast_commute ℓ σ).eq]; noncomm_ring
  show T * σ = σ * T
  ext x
  obtain ⟨x', rfl⟩ := hσ x
  have := congrArg (fun f : Module.End ℤ G => f x') hD
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.zero_apply] at this
  simp only [Module.End.mul_apply]
  exact (sub_eq_zero.mp this).symm

theorem commute_aeval {A : Type*} [Ring A] (T σ : A) (hc : Commute T σ) (a : ℤ[X]) :
    Commute (aeval T a) σ := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n c =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left c σ).mul_left (hc.pow_left n)

/-- On an abelian group, if `σ` is onto, `σ² − Tσ + ℓ = 0` (Eichler–Shimura) and `P(σ) = 0` (Weil), then
`realPoly P ℓ` kills `T`. On the proof path: FLT's `frobeniusQuadratic_tateModule_jZero` and its Weil polynomial for
`X_H` mod `ℓ` go in as `hES` and `hP`. -/
theorem realPoly_aeval_eq_zero {G : Type*} [AddCommGroup G] (P : ℤ[X]) (ℓ : ℕ)
    (σ T : Module.End ℤ G) (hσ : Function.Surjective σ)
    (hES : ∀ x, σ (σ x) - T (σ x) + ℓ • x = 0)
    (hP : ∀ x, aeval σ P x = 0) :
    ∀ x, aeval T (realPoly P ℓ) x = 0 := by
  have hc := commute_of_es ℓ σ T hσ hES
  have hrel : σ * σ - T * σ + (ℓ : Module.End ℤ G) = 0 := by
    ext x; have := hES x; simpa [Module.End.mul_apply] using this
  have hP0 : aeval σ P = 0 := by ext x; exact hP x
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree) (n := 2)
    (P.map (C : ℤ →+* ℤ[X])) (esQuad ℓ) (by rw [natDegree_map_eq_of_injective (C_injective)])
    (by unfold esQuad; compute_degree) (Or.inr two_ne_zero)
  let ev : (ℤ[X])[X] →+* Module.End ℤ G :=
    eval₂RingHom' (aeval T).toRingHom σ (fun a => commute_aeval T σ hc a)
  have hev := congrArg ev hpq
  have h1 : ev (P.map (C : ℤ →+* ℤ[X])) = aeval σ P := by
    simp only [ev, eval₂RingHom'_apply, eval₂_map]
    rw [aeval_def]; congr 1; exact RingHom.ext_int _ _
  have h2 : ev (esQuad ℓ) = 0 := by
    simp only [ev, eval₂RingHom'_apply, esQuad, eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    rw [← hrel]; simp [sq]
  have h3 : ev (C ((P.map (C : ℤ →+* ℤ[X])).resultant (esQuad ℓ) P.natDegree 2)) =
      aeval T (realPoly P ℓ) := by
    simp [ev, realPoly]
  rw [map_add, map_mul, map_mul, h1, h2, hP0, h3] at hev
  intro x
  rw [← hev]; simp

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem repr_pow_apply (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n)
    (k : ℕ) (v : E) (i : Fin n) :
    ((hA.eigenvectorBasis hn).repr ((A ^ k) v)).ofLp i =
      hA.eigenvalues hn i ^ k * ((hA.eigenvectorBasis hn).repr v).ofLp i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, hA.eigenvectorBasis_apply_self_apply, ih]
    simp only [RCLike.ofReal_real_eq_id, id]; ring

theorem repr_aeval_apply (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n)
    (R : ℝ[X]) (v : E) (i : Fin n) :
    ((hA.eigenvectorBasis hn).repr (aeval A R v)).ofLp i =
      R.eval (hA.eigenvalues hn i) * ((hA.eigenvectorBasis hn).repr v).ofLp i := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, PiLp.add_apply, hp, hq, eval_add, add_mul]
  | monomial k c =>
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, PiLp.smul_apply,
      repr_pow_apply A hA hn, eval_monomial, smul_eq_mul]; ring

/-- For a self-adjoint `A` and a vector `u` with `R(A)u = 0`: `‖Au‖² ≤ c‖u‖²` when every real root of `R` has square
at most `c`. -/
theorem norm_sq_le_of_aeval_eq_zero (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (R : ℝ[X]) (c : ℝ)
    (hR : ∀ μ : ℝ, R.IsRoot μ → μ ^ 2 ≤ c) (u : E) (hu : aeval A R u = 0) :
    ‖A u‖ ^ 2 ≤ c * ‖u‖ ^ 2 := by
  set b := hA.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have hnorm : ∀ v : E, ‖v‖ ^ 2 = ∑ i, ((b.repr v).ofLp i) ^ 2 := by
    intro v
    rw [← b.repr.norm_map v, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, hnorm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hA.eigenvectorBasis_apply_self_apply]
  simp only [RCLike.ofReal_real_eq_id, id]
  have h0 := congrArg (fun w => (b.repr w).ofLp i) hu
  simp only [map_zero, PiLp.zero_apply] at h0
  rw [repr_aeval_apply A hA rfl R u i] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · have := hR _ h
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  · rw [h]; simp

end Spectral

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pow_toEuclideanLin_apply (M : Matrix ι ι ℝ) (k : ℕ) (x : EuclideanSpace ℝ ι) :
    ((Matrix.toEuclideanLin M) ^ k) x = WithLp.toLp 2 ((M ^ k) *ᵥ x.ofLp) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Matrix.toEuclideanLin_apply, pow_succ', ← Matrix.mulVec_mulVec]

theorem aeval_toEuclideanLin_apply (M : Matrix ι ι ℝ) (R : ℝ[X]) (x : EuclideanSpace ℝ ι) :
    aeval (Matrix.toEuclideanLin M) R x = WithLp.toLp 2 (aeval M R *ᵥ x.ofLp) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, map_add, Matrix.add_mulVec]; rfl
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      pow_toEuclideanLin_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec]; rfl

theorem conj_pow_eq (D Di C : Matrix ι ι ℝ) (h1 : Di * D = 1) (h2 : D * Di = 1) (k : ℕ) :
    (D * C * Di) ^ k = D * C ^ k * Di := by
  induction k with
  | zero => simp [h2]
  | succ k ih =>
    rw [pow_succ, ih]
    calc D * C ^ k * Di * (D * C * Di) = D * C ^ k * (Di * D) * C * Di := by noncomm_ring
      _ = D * C ^ (k + 1) * Di := by rw [h1, mul_one, pow_succ]; noncomm_ring

theorem conj_aeval_eq (D Di C : Matrix ι ι ℝ) (h1 : Di * D = 1) (h2 : D * Di = 1) (R : ℝ[X]) :
    aeval (D * C * Di) R = D * aeval C R * Di := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]; noncomm_ring
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, conj_pow_eq D Di C h1 h2, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_mul_assoc]

/-- A count matrix balanced by positive masses, and a polynomial `R` that kills it on the mass-zero vectors and whose
real roots have square at most `4q`: then `Σ mᵢ (Σⱼ countᵢⱼ uⱼ)² ≤ 4q Σ mᵢ uᵢ²` on the mass-zero vectors. -/
theorem ramanujan_of_aeval (q : ℕ) (count : ι → ι → ℕ) (mass : ι → ℝ) (hmass : ∀ i, 0 < mass i)
    (hbal : ∀ i j, mass i * (count i j : ℝ) = mass j * (count j i : ℝ)) (R : ℝ[X])
    (hR : ∀ μ : ℝ, R.IsRoot μ → μ ^ 2 ≤ 4 * q)
    (hkill : ∀ u : ι → ℝ, ∑ i, mass i * u i = 0 →
      aeval (Matrix.of fun i j => (count i j : ℝ)) R *ᵥ u = 0)
    (u : ι → ℝ) (hu : ∑ i, mass i * u i = 0) :
    ∑ i, mass i * (∑ j, (count i j : ℝ) * u j) ^ 2 ≤ 4 * (q : ℝ) * ∑ i, mass i * u i ^ 2 := by
  set C : Matrix ι ι ℝ := Matrix.of fun i j => (count i j : ℝ)
  set d : ι → ℝ := fun i => Real.sqrt (mass i)
  have hd : ∀ i, 0 < d i := fun i => Real.sqrt_pos.mpr (hmass i)
  have hd2 : ∀ i, d i ^ 2 = mass i := fun i => Real.sq_sqrt (hmass i).le
  set D : Matrix ι ι ℝ := Matrix.diagonal d
  set Di : Matrix ι ι ℝ := Matrix.diagonal fun i => (d i)⁻¹
  have h1 : Di * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact inv_mul_cancel₀ (hd i).ne'
  have h2 : D * Di = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (hd i).ne'
  set A : Matrix ι ι ℝ := D * C * Di
  have hAij : ∀ i j, A i j = d i * C i j * (d j)⁻¹ := by
    intro i j; simp [A, D, Di, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hherm : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial, hAij, hAij]
    have hi := (hd i).ne'; have hj := (hd j).ne'
    field_simp
    have := hbal i j
    simp only [C, Matrix.of_apply]
    nlinarith [hd2 i, hd2 j]
  have hsymm : (Matrix.toEuclideanLin A).IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp hherm
  set v : ι → ℝ := D *ᵥ u
  have hv : ∀ i, v i = d i * u i := fun i => by simp [v, D, Matrix.mulVec_diagonal]
  have hkill' : aeval (Matrix.toEuclideanLin A) R (WithLp.toLp 2 v) = 0 := by
    rw [aeval_toEuclideanLin_apply, conj_aeval_eq D Di C h1 h2]
    simp only [v, Matrix.mulVec_mulVec]
    rw [show D * aeval C R * Di * D = D * aeval C R by rw [mul_assoc, h1, mul_one],
      ← Matrix.mulVec_mulVec, hkill u hu, Matrix.mulVec_zero]; rfl
  have key := norm_sq_le_of_aeval_eq_zero _ hsymm R (4 * q) hR _ hkill'
  have hnorm : ∀ w : ι → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i, w i ^ 2 := by
    intro w; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Real.norm_eq_abs, sq_abs]
  rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, hnorm, hnorm] at key
  have hAv : A *ᵥ v = D *ᵥ (C *ᵥ u) := by
    simp only [A, v, Matrix.mulVec_mulVec]; rw [mul_assoc (D * C) Di D, h1, mul_one]
  rw [hAv] at key
  convert key using 2 with i _
  · rw [Matrix.mulVec_diagonal, mul_pow, hd2]
    simp [C, Matrix.mulVec, dotProduct]
  · apply Finset.sum_congr rfl; intro i _
    rw [hv, mul_pow, hd2]

end Family

/-- In an algebraically closed field of characteristic not `r`, a nonzero integer vector is seen by a homomorphism into
the `r`-power roots of unity. On the proof path: FLT's toric part of `J₀(p)` is `Hom(X_Σ, κ̄ˣ)`; this is what lets a
polynomial that kills `T_ℓ` on its `r`-power torsion kill the supersingular matrix on the lattice `X_Σ` itself. -/
theorem exists_hom_ne_zero (K : Type*) [Field K] [IsAlgClosed K] (r : ℕ) (hr : 1 < r) (hrK : (r : K) ≠ 0)
    {ι : Type*} (D : ι → ℤ) (hD : D ≠ 0) :
    ∃ (n : ℕ) (φ : (ι → ℤ) →+ Additive Kˣ), r ^ n • φ = 0 ∧ φ D ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
    by_contra h; push Not at h; exact hD (funext h)
  set n := (D x).natAbs with hn
  have hlt : n < r ^ n := Nat.lt_pow_self hr
  have h0 : r ^ n ≠ 0 := pow_ne_zero _ (by omega)
  have : NeZero ((r ^ n : ℕ) : K) := ⟨by push_cast; exact pow_ne_zero _ hrK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (r ^ n)
  obtain ⟨u, hu⟩ : ∃ u : Kˣ, IsPrimitiveRoot u (r ^ n) := ⟨_, hζ.isUnit_unit' h0⟩
  let φ : (ι → ℤ) →+ Additive Kˣ :=
    { toFun := fun D' => Additive.ofMul (u ^ (D' x))
      map_zero' := by simp
      map_add' := fun a b => by simp [_root_.zpow_add] }
  refine ⟨n, φ, ?_, ?_⟩
  · refine AddMonoidHom.ext fun D' => ?_
    show r ^ n • φ D' = 0
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    show (u ^ (D' x)) ^ (r ^ n) = 1
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hu.pow_eq_one, _root_.one_zpow]
  · intro h
    have h1 : u ^ (D x) = 1 := by
      have := congrArg Additive.toMul h; simpa [φ] using this
    rw [hu.zpow_eq_one_iff_dvd] at h1
    have := Int.natAbs_dvd_natAbs.mpr h1
    rw [Int.natAbs_natCast] at this
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) this) (by omega)

/-- **Door: Weil's polynomial gives Ramanujan for a half-step family.** If a monic `P ∈ ℤ[X]` has every complex root of
norm `√q` and `realPoly P q` kills the family's count matrix on the mass-zero vectors, the family satisfies
`HalfStepFamily.Ramanujan`. On the proof path: the step from the FLT chain (Eichler–Shimura and Weil, through
`realPoly_aeval_eq_zero`) into ym's family, whose `contracts` and `poincare` then give the walk's positivity. -/
theorem ramanujan_of_weil {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι)
    (P : ℤ[X]) (hP : P.Monic) (hq : 0 < F.q)
    (hroots : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt F.q)
    (hkill : ∀ u : ι → ℝ, ∑ i, F.mass i * u i = 0 →
      aeval (Matrix.of fun i j => (F.count i j : ℝ)) ((realPoly P F.q).map (Int.castRingHom ℝ)) *ᵥ u = 0) :
    F.Ramanujan := by
  intro u hu
  refine ramanujan_of_aeval F.q F.count F.mass F.mass_pos F.balance _ ?_ hkill u hu
  intro μ hμ
  have hc : ((realPoly P F.q).map (Int.castRingHom ℂ)).IsRoot (μ : ℂ) := by
    have : (Int.castRingHom ℂ) = (Complex.ofRealHom).comp (Int.castRingHom ℝ) := RingHom.ext_int _ _
    rw [this, ← Polynomial.map_map, IsRoot, eval_map, ← Complex.ofRealHom_eq_coe, eval₂_at_apply,
      IsRoot.def.mp hμ, map_zero]
  obtain ⟨-, hb⟩ := realPoly_root P hP F.q hq hroots _ hc
  simp only [Complex.ofReal_re] at hb
  have hs : Real.sqrt (F.q : ℝ) ^ 2 = F.q := Real.sq_sqrt (by positivity)
  nlinarith [abs_nonneg μ, sq_abs μ, Real.sqrt_nonneg (F.q : ℝ)]

/-- **Door: Eichler–Shimura and Weil on any abelian group, with a Hecke-equivariant copy of the family's cusp space,
give Ramanujan for the family.** `σ` (Frobenius) is onto with `σ² − Tσ + q = 0` and `P(σ) = 0`, `P` monic with every
complex root of norm `√q`; `htransfer` says every integer polynomial that kills `T` kills the count matrix on the
mass-zero vectors. On the proof path: `hES` is FLT's `frobeniusQuadratic_tateModule_jZero`, `hPσ` and `hroots` its Weil
polynomial for `X_H` mod `q` carried to `J₀` by the reduction theorems and the `JH ⊤ ≃ JZero` bridge, `htransfer` its
toric part of `J₀(p)` as the supersingular character lattice (`exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC`)
with the supersingular matrix read as the family's count. -/
theorem ramanujan_of_eichlerShimura_weil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : YangMills.HalfStepFamily ι) (P : ℤ[X]) (hP : P.Monic) (hq : 0 < F.q)
    (hroots : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt F.q)
    {G : Type*} [AddCommGroup G] (σ T : Module.End ℤ G) (hσ : Function.Surjective σ)
    (hES : ∀ x, σ (σ x) - T (σ x) + F.q • x = 0) (hPσ : ∀ x, aeval σ P x = 0)
    (htransfer : ∀ R : ℤ[X], (∀ x, aeval T R x = 0) → ∀ u : ι → ℝ, ∑ i, F.mass i * u i = 0 →
      aeval (Matrix.of fun i j => (F.count i j : ℝ)) (R.map (Int.castRingHom ℝ)) *ᵥ u = 0) :
    F.Ramanujan :=
  ramanujan_of_weil F P hP hq hroots
    (htransfer _ (realPoly_aeval_eq_zero P F.q σ T hσ hES hPσ))

section Weighted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An integer matrix that kills every sum-zero integer vector kills every sum-zero real vector. -/
theorem real_kill_of_int_kill (N : Matrix ι ι ℤ) (hN : ∀ D : ι → ℤ, ∑ i, D i = 0 → N *ᵥ D = 0)
    (v : ι → ℝ) (hv : ∑ i, v i = 0) : (N.map (Int.castRingHom ℝ)) *ᵥ v = 0 := by
  have hcol : ∀ k i j, N k i = N k j := by
    intro k i j
    have := congrFun (hN (Pi.single i 1 - Pi.single j 1) (by simp [Finset.sum_sub_distrib])) k
    simp [Matrix.mulVec_sub, Matrix.mulVec_single] at this
    linarith
  ext k
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · simp [Matrix.mulVec, dotProduct]
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [show ∑ i, (Int.castRingHom ℝ) (N k i) * v i = (N k i₀ : ℝ) * ∑ i, v i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hcol k i i₀]; rfl]
    rw [hv, mul_zero]

theorem aeval_map_int (T : Matrix ι ι ℤ) (R : ℤ[X]) :
    (aeval T R).map (Int.castRingHom ℝ) = aeval (T.map (Int.castRingHom ℝ)) (R.map (Int.castRingHom ℝ)) := by
  have h : (algebraMap ℝ (Matrix ι ι ℝ)).comp (Int.castRingHom ℝ) =
      ((Int.castRingHom ℝ).mapMatrix (m := ι)).comp (algebraMap ℤ (Matrix ι ι ℤ)) := RingHom.ext_int _ _
  have := Polynomial.map_aeval_eq_aeval_map h R T
  simpa using this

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

/-- If a polynomial kills `T` on the sum-zero integer vectors, it kills the family's count on the mass-zero vectors. -/
theorem familyOf_kill (ℓ : ℕ) (T : Matrix ι ι ℤ) (hT : ∀ i j, 0 ≤ T i j) (w : ι → ℕ+)
    (hsymm : ∀ i j, (w i : ℤ) * T i j = (w j : ℤ) * T j i) (hcol : ∀ i, ∑ j, T j i = (ℓ : ℤ) + 1)
    (R : ℤ[X]) (hR : ∀ D : ι → ℤ, ∑ i, D i = 0 → aeval T R *ᵥ D = 0)
    (u : ι → ℝ) (hu : ∑ i, (familyOf ℓ T hT w hsymm hcol).mass i * u i = 0) :
    aeval (Matrix.of fun i j => ((familyOf ℓ T hT w hsymm hcol).count i j : ℝ))
      (R.map (Int.castRingHom ℝ)) *ᵥ u = 0 := by
  set Tr : Matrix ι ι ℝ := T.map (Int.castRingHom ℝ)
  have hC : (Matrix.of fun i j => ((familyOf ℓ T hT w hsymm hcol).count i j : ℝ)) = Trᵀ := by
    ext i j
    simp only [familyOf, Matrix.of_apply, Matrix.transpose_apply, Tr, Matrix.map_apply, eq_intCast]
    exact_mod_cast Int.toNat_of_nonneg (hT j i)
  set M : Matrix ι ι ℝ := Matrix.diagonal fun i => 1 / ((w i : ℕ) : ℝ)
  set Mi : Matrix ι ι ℝ := Matrix.diagonal fun i => ((w i : ℕ) : ℝ)
  have hw : ∀ i, (0 : ℝ) < ((w i : ℕ) : ℝ) := fun i => by positivity
  have h1 : M * Mi = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    field_simp [(hw i).ne']
  have h2 : Mi * M = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    field_simp [(hw i).ne']
  have hTt : Trᵀ = Mi * Tr * M := by
    ext i j
    simp only [Matrix.transpose_apply, Tr, Mi, M, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply,
      eq_intCast]
    have hs : ((w i : ℕ) : ℝ) * (T i j : ℝ) = ((w j : ℕ) : ℝ) * (T j i : ℝ) := by exact_mod_cast hsymm i j
    field_simp [(hw j).ne']
    linarith
  rw [hC, hTt, conj_aeval_eq Mi M Tr h1 h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← aeval_map_int]
  have hv : ∑ i, (M *ᵥ u) i = 0 := by
    rw [← hu]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [M, Matrix.mulVec_diagonal, familyOf]
  rw [real_kill_of_int_kill _ hR _ hv, Matrix.mulVec_zero]

/-- **Door: Weil's polynomial killing a weighted-symmetric Hecke matrix on the degree-zero lattice gives Ramanujan for
its family.** On the proof path: with FLT's degeneracy duality (`T₂ ℓ`, `wV`) and Eichler–Shimura and Weil on the toric
part of `J₀(M q')`, this is `HalfStepFamily.Ramanujan` at every level `M q'` and every prime `ℓ ∤ M q'`. -/
theorem familyOf_ramanujan (ℓ : ℕ) (T : Matrix ι ι ℤ) (hT : ∀ i j, 0 ≤ T i j) (w : ι → ℕ+)
    (hsymm : ∀ i j, (w i : ℤ) * T i j = (w j : ℤ) * T j i) (hcol : ∀ i, ∑ j, T j i = (ℓ : ℤ) + 1)
    (hℓ : 0 < ℓ) (P : ℤ[X]) (hP : P.Monic)
    (hroots : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ)
    (hkillT : ∀ D : ι → ℤ, ∑ i, D i = 0 → aeval T (realPoly P ℓ) *ᵥ D = 0) :
    (familyOf ℓ T hT w hsymm hcol).Ramanujan :=
  ramanujan_of_weil _ P hP hℓ hroots (familyOf_kill ℓ T hT w hsymm hcol _ hkillT)

end Weighted

end RH.FLTRamanujan
