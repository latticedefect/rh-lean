import Plans.Dec13.Rank16Defs

/-!
# The reduction: the rank-16 global holonomy from the cyclotomic character, `ρ_Δ` and the Chenevier–Lannes spectrum

`eigen_cases`: with `CLSpectrum`, every Hecke eigen-system of the rank-16 genus is the constants' (`N16`) or
`(405, −286)`'s (`mu16`); at `p = 2` the eigenvalues `32895 ≠ 1800` separate them. `globalHolonomy_rank16`: with a
cyclotomic character `ε` and Deligne's `ρ_Δ` at one `ℓ`, the representations `⊕_{j=0}^{14} εʲ ⊕ ε⁷` and
`ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³) ⊕ ⊕_{j=4}^{10} εʲ ⊕ ε⁷` are continuous, of dimension `16`, with Frobenius traces `N16 p` and
`mu16 p`: `GlobalHolonomy (rank16 nbrOdd)`.
-/

set_option autoImplicit false

namespace RH.Rank16Holonomy

open RH.GluedGenus

/-! ## The eigen-systems -/

/-- If `f = c • v` with `c ≠ 0`, `v 0 ≠ 0`, `M v = μ v` and `M f = ν f`, then `ν = μ`: an eigenvalue is read off a
nonzero coordinate. Used by `eigen_cases` to transport `CLSpectrum` to an eigenvector. -/
theorem eig_eq_of_smul {M : Matrix (Fin 2) (Fin 2) ℚ} {v f : Fin 2 → ℚ} {c μ ν : ℚ} (hf : f = c • v)
    (hv0 : v 0 ≠ 0) (hc : c ≠ 0) (hM : M.mulVec v = μ • v) (hMf : M.mulVec f = ν • f) : ν = μ := by
  subst hf
  rw [Matrix.mulVec_smul, hM] at hMf
  have h0 := congrFun hMf 0
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  have h' : (ν - μ) * (c * v 0) = 0 := by linear_combination -h0
  rcases mul_eq_zero.1 h' with h | h
  · linarith
  · exact absurd h (mul_ne_zero hc hv0)

/-- With the spectrum, every eigen-system is one of the two. -/
theorem eigen_cases (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) (f : Fin 2 → ℚ) (a : ℕ → ℚ)
    (h : IsHeckeEigen (rank16 nbrOdd) f a) :
    (∀ p, p.Prime → a p = N16 p) ∨ (∀ p, p.Prime → a p = mu16 p) := by
  obtain ⟨hf0, hT⟩ := h
  have h2 := hT 2 Nat.prime_two
  have e0 : (14670 : ℚ) * f 0 + 18225 * f 1 = a 2 * f 0 := by
    have := congrFun h2 0
    simpa [heckeAt, rank16, nbr16Two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have e1 : (12870 : ℚ) * f 0 + 20025 * f 1 = a 2 * f 1 := by
    have := congrFun h2 1
    simpa [heckeAt, rank16, nbr16Two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hA : (a 2 - 1800) * (f 0 - f 1) = 0 := by linear_combination e1 - e0
  have hB : (a 2 - 32895) * (286 * f 0 + 405 * f 1) = 0 := by linear_combination -286 * e0 - 405 * e1
  by_cases hxy : f 0 = f 1
  · have hfeq : f = f 0 • ![1, 1] := by
      funext i; fin_cases i <;> simp [hxy]
    have hx : f 0 ≠ 0 := by
      intro hx; apply hf0; rw [hfeq, hx, zero_smul]
    left
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      rw [N16_two]
      have h691 : (286 * f 0 + 405 * f 1) ≠ 0 := by
        rw [← hxy]; intro h; apply hx; linarith
      have := (mul_eq_zero.1 hB).resolve_right h691
      linarith
    · exact eig_eq_of_smul hfeq (by simp) hx (hCL p hp hp2).1 (hT p hp)
  · have hl2 : a 2 = 1800 := by
      have := (mul_eq_zero.1 hA).resolve_right (sub_ne_zero.2 hxy)
      linarith
    have hlin : 286 * f 0 + 405 * f 1 = 0 := by
      refine (mul_eq_zero.1 hB).resolve_left ?_
      rw [hl2]; norm_num
    have hfeq : f = (f 0 / 405) • ![405, -286] := by
      funext i; fin_cases i
      · simp
      · simp; linarith
    have hx : f 0 ≠ 0 := by
      intro hx; apply hxy; rw [hx]; linarith
    right
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      rw [mu16_two, hl2]
    · exact eig_eq_of_smul hfeq (by simp) (div_ne_zero hx (by norm_num)) (hCL p hp hp2).2 (hT p hp)

/-! ## Building representations: diagonal characters, twists, direct sums, reindexing -/

/-- The trace is invariant under reindexing. -/
theorem trace_reindex_eq {R ι κ : Type*} [AddCommMonoid R] [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A : Matrix ι ι R) : Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => A i i)

/-- The trace of a block matrix is the sum of the traces of its diagonal blocks. -/
theorem trace_fromBlocks_eq {R m n : Type*} [AddCommMonoid R] [Fintype m] [Fintype n] (A : Matrix m m R)
    (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- `σ ↦ diag(χ(σ)^{e i})`: the direct sum of the powers `χ^{e i}` of a character. -/
noncomputable def diagRep {G K ι : Type*} [Group G] [Field K] [Fintype ι] [DecidableEq ι] (χ : G →* Kˣ)
    (e : ι → ℕ) : G →* Matrix ι ι K where
  toFun σ := Matrix.diagonal fun i => (χ σ : K) ^ (e i)
  map_one' := by simp
  map_mul' a b := by simp [Matrix.diagonal_mul_diagonal, mul_pow]

theorem diagRep_apply {G K ι : Type*} [Group G] [Field K] [Fintype ι] [DecidableEq ι] (χ : G →* Kˣ)
    (e : ι → ℕ) (σ : G) : diagRep χ e σ = Matrix.diagonal fun i => (χ σ : K) ^ (e i) := rfl

/-- `σ ↦ blockDiag(χ(σ)^k ρ(σ))_{k < 4}`: the twist `ρ ⊗ (1 ⊕ χ ⊕ χ² ⊕ χ³)`. -/
noncomputable def twistRep {G K : Type*} [Group G] [Field K] (χ : G →* Kˣ)
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) : G →* Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) K where
  toFun σ := Matrix.blockDiagonal fun k : Fin 4 => ((χ σ : K) ^ (k : ℕ)) • ρ σ
  map_one' := by simp; exact Matrix.blockDiagonal_one
  map_mul' a b := by
    rw [← Matrix.blockDiagonal_mul]
    congr 1; funext k
    simp only [map_mul, Units.val_mul, mul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring

theorem twistRep_apply {G K : Type*} [Group G] [Field K] (χ : G →* Kˣ)
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (σ : G) :
    twistRep χ ρ σ = Matrix.blockDiagonal fun k : Fin 4 => ((χ σ : K) ^ (k : ℕ)) • ρ σ := rfl

/-- `σ ↦ ρ₁(σ) ⊕ ρ₂(σ)`: the direct sum of two matrix representations. -/
noncomputable def sumRep {G K m n : Type*} [Group G] [Field K] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (ρ₁ : G →* Matrix m m K) (ρ₂ : G →* Matrix n n K) : G →* Matrix (m ⊕ n) (m ⊕ n) K where
  toFun σ := Matrix.fromBlocks (ρ₁ σ) 0 0 (ρ₂ σ)
  map_one' := by simp [Matrix.fromBlocks_one]
  map_mul' a b := by simp [Matrix.fromBlocks_multiply]

theorem sumRep_apply {G K m n : Type*} [Group G] [Field K] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (ρ₁ : G →* Matrix m m K) (ρ₂ : G →* Matrix n n K) (σ : G) :
    sumRep ρ₁ ρ₂ σ = Matrix.fromBlocks (ρ₁ σ) 0 0 (ρ₂ σ) := rfl

/-- A continuous matrix representation of the absolute Galois group of `ℚ` on any index type of cardinality `n`,
with Frobenius traces `a p` outside `S`, gives `HasGaloisRep n a` (reindexed to `Fin n`, made a unit-valued hom). -/
theorem hasGaloisRep_of_matrixRep {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (hcard : Fintype.card ι = n) (a : ℕ → ℚ) (ℓ : ℕ) [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix ι ι (PadicAlgCl ℓ)) (S : Finset ℕ)
    (hc : Continuous fun σ => ρ σ)
    (htr : ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ) = algebraMap ℚ (PadicAlgCl ℓ) (a p)) :
    HasGaloisRep n a := by
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hcard
  refine ⟨ℓ, inferInstance,
    (((Matrix.reindexRingEquiv (PadicAlgCl ℓ) e).toMonoidHom).comp ρ).toHomUnits, S, ?_, ?_⟩
  · exact hc.matrix_reindex e e
  · intro p hp hS σ hσ
    rw [MonoidHom.coe_toHomUnits]
    exact (trace_reindex_eq e (ρ σ)).trans (htr p hp hS σ hσ)

/-! ## The two representations -/

/-- `⊕_{j=0}^{14} εʲ ⊕ ε⁷` has Frobenius traces `N16 p` outside `{ℓ}`: the constants' eigen-system has a Galois
representation. -/
theorem hasGaloisRep_N16 (ℓ : ℕ) [Fact ℓ.Prime] (χ : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ)
    (hχc : Continuous fun σ => (χ σ : PadicAlgCl ℓ))
    (hχF : ∀ p, p.Prime → p ≠ ℓ → ∀ σ, IsFrobeniusAt σ p → (χ σ : PadicAlgCl ℓ) = p) :
    HasGaloisRep 16 N16 := by
  refine hasGaloisRep_of_matrixRep (ι := Fin 15 ⊕ Fin 1) 16 (by simp) N16 ℓ
    (diagRep χ (Sum.elim (fun j => (j : ℕ)) (fun _ => 7))) {ℓ} ?_ ?_
  · simp only [diagRep_apply]
    exact Continuous.matrix_diagonal (continuous_pi fun i => hχc.pow _)
  · intro p hp hS σ hσ
    have hpℓ : p ≠ ℓ := by simpa using hS
    rw [diagRep_apply, Matrix.trace_diagonal, Fintype.sum_sum_type, hχF p hp hpℓ σ hσ]
    simp [N16, Fin.sum_univ_succ, Finset.sum_range_succ]
    ring

/-- `ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³) ⊕ ⊕_{j=4}^{10} εʲ ⊕ ε⁷` has Frobenius traces `mu16 p` outside `S ∪ {ℓ}`: the
`(405, −286)` eigen-system has a Galois representation. -/
theorem hasGaloisRep_mu16 (ℓ : ℕ) [Fact ℓ.Prime] (χ : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ)
    (hχc : Continuous fun σ => (χ σ : PadicAlgCl ℓ))
    (hχF : ∀ p, p.Prime → p ≠ ℓ → ∀ σ, IsFrobeniusAt σ p → (χ σ : PadicAlgCl ℓ) = p)
    (ρΔ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ)
    (hΔc : Continuous fun σ => (ρΔ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)))
    (hΔF : ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρΔ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (tau p)) :
    HasGaloisRep 16 mu16 := by
  refine hasGaloisRep_of_matrixRep (ι := (Fin 2 × Fin 4) ⊕ (Fin 7 ⊕ Fin 1)) 16 (by simp) mu16 ℓ
    (sumRep (twistRep χ ((Units.coeHom _).comp ρΔ))
      (diagRep χ (Sum.elim (fun j => (j : ℕ) + 4) (fun _ => 7)))) (insert ℓ S) ?_ ?_
  · simp only [sumRep_apply, twistRep_apply, diagRep_apply, MonoidHom.coe_comp, Function.comp_apply,
      Units.coeHom_apply]
    refine Continuous.matrix_fromBlocks ?_ continuous_const continuous_const ?_
    · exact Continuous.matrix_blockDiagonal (continuous_pi fun k => (hχc.pow _).smul hΔc)
    · exact Continuous.matrix_diagonal (continuous_pi fun i => hχc.pow _)
  · intro p hp hS σ hσ
    have hpℓ : p ≠ ℓ := fun h => hS (Finset.mem_insert.2 (Or.inl h))
    have hpS : p ∉ S := fun h => hS (Finset.mem_insert_of_mem h)
    rw [sumRep_apply, trace_fromBlocks_eq, twistRep_apply, diagRep_apply, Matrix.trace_blockDiagonal,
      Matrix.trace_diagonal, Fintype.sum_sum_type]
    simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, Matrix.trace_smul,
      hΔF p hp hpS σ hσ, hχF p hp hpℓ σ hσ, smul_eq_mul]
    simp [mu16, Fin.sum_univ_succ, Finset.sum_range_succ]
    ring

/-! ## The reduction -/

/-- **The reduction.** -/
theorem globalHolonomy_rank16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hχ : CyclotomicAt ℓ) (hD : DeligneDelta ℓ) :
    GlobalHolonomy (rank16 nbrOdd) := by
  obtain ⟨χ, hχc, hχF⟩ := hχ
  obtain ⟨ρΔ, S, hΔc, hΔF⟩ := hD
  intro f a h
  rcases eigen_cases nbrOdd hCL f a h with hN | hM
  · exact HasGaloisRep.congr (fun p hp => (hN p hp).symm) (hasGaloisRep_N16 ℓ χ hχc hχF)
  · exact HasGaloisRep.congr (fun p hp => (hM p hp).symm) (hasGaloisRep_mu16 ℓ χ hχc hχF ρΔ S hΔc hΔF)

end RH.Rank16Holonomy
