import Plans.Dec12.GluedGenus

/-!
# The holonomy of E8, closed

The open field of the glued genus, `GlobalHolonomy`, for the genus of rank 8: its gluing eigenvalue at `p` is the number of
isotropic lines of `E8 / p E8`, `1 + p + ⋯ + p⁶ + p³`, and the representation with those Frobenius traces is
`σ ↦ diag(χ(σ)^0, …, χ(σ)^6, χ(σ)^3)`, `χ` the `ℓ`-adic cyclotomic character (Mathlib's, continuous for the Krull topology).
At a Frobenius element at `p ≠ ℓ`, `χ = p` (`cycChar_frob`, from Mathlib's `AlgHom.IsArithFrobAt.apply_of_pow_eq_one` on
the roots of unity of `ℓ`-power order). So `GlobalHolonomy rank8` holds (`globalHolonomy_rank8`).
-/

namespace RH.GluedGenus

/-- The `ℓ`-adic cyclotomic character of `Gal(ℚ̄/ℚ)`. -/
noncomputable def cycChar (ℓ : ℕ) [Fact ℓ.Prime] : Field.absoluteGaloisGroup ℚ →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure ℚ) ℓ).comp
    (MulSemiringAction.toRingAut (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (AlgebraicClosure ℚ))

theorem continuous_cycChar (ℓ : ℕ) [Fact ℓ.Prime] : Continuous (cycChar ℓ) :=
  cyclotomicCharacter.continuous ℓ ℚ (AlgebraicClosure ℚ)


/-- A Frobenius element at `p` raises roots of unity of order prime to `p` to the `p`-th power. -/
theorem frob_rootOfUnity {σ : Field.absoluteGaloisGroup ℚ} {p m : ℕ} (hp : p.Prime) (hσ : IsFrobeniusAt σ p)
    (hm : ¬ p ∣ m) {t : AlgebraicClosure ℚ} (ht : t ^ m = 1) :
    (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) t = t ^ p := by
  obtain ⟨Q, hQ, hu, hF⟩ := hσ
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero p))
  have hint : IsIntegral ℤ t := ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hmpos.ne',
    by simp [ht]⟩
  let ζ : Zbar := ⟨t, hint⟩
  have hζ : ζ ^ m = 1 := Subtype.ext (by simp [ζ, ht])
  have hmQ : ((m : ℕ) : Zbar) ∉ Q := by
    intro h
    have : ((m : ℤ)) ∈ Q.under ℤ := by simpa [Ideal.mem_comap] using h
    rw [hu, Ideal.mem_span_singleton] at this
    exact hm (Int.natCast_dvd_natCast.mp this)
  have h1 := hF.apply_of_pow_eq_one hζ hmQ
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    have : Fact p.Prime := ⟨hp⟩
    rw [hu, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  rw [hcard] at h1
  have h2 := congrArg (algebraMap Zbar (AlgebraicClosure ℚ)) h1
  rw [map_pow] at h2
  have h3 := algebraMap_restrictToZbar σ ζ
  exact h3.symm.trans h2

/-- At a Frobenius element at `p ≠ ℓ` the `ℓ`-adic cyclotomic character is `p`. -/
theorem cycChar_frob (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime)
    (hpl : p ≠ ℓ) (hσ : IsFrobeniusAt σ p) : ((cycChar ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = p := by
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  have hdvd : ¬ p ∣ ℓ ^ n := fun h =>
    hpl ((Nat.prime_dvd_prime_iff_eq hp hℓ.out).1 (hp.dvd_of_dvd_pow h))
  change PadicInt.toZModPow n ((cyclotomicCharacter (AlgebraicClosure ℚ) ℓ
    (MulSemiringAction.toRingAut (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (AlgebraicClosure ℚ)
      (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = _
  rw [cyclotomicCharacter.toZModPow, map_natCast]
  symm
  apply modularCyclotomicCharacter.unique
  intro t ht
  have ht' : (t : AlgebraicClosure ℚ) ^ (ℓ ^ n) = 1 := by
    rw [mem_rootsOfUnity] at ht
    simpa using congrArg Units.val ht
  change (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) (t : AlgebraicClosure ℚ) =
    (t : AlgebraicClosure ℚ) ^ (p : ZMod (ℓ ^ n)).val
  rw [frob_rootOfUnity hp hσ hdvd ht', ZMod.val_natCast]
  conv_lhs => rw [← Nat.div_add_mod p (ℓ ^ n), pow_add, pow_mul, ht', one_pow, one_mul]

/-- `ℤ_ℓ → ℚ̄_ℓ`. -/
noncomputable def toPadicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] : ℤ_[ℓ] →+* PadicAlgCl ℓ :=
  (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])

theorem continuous_toPadicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] : Continuous (toPadicAlgCl ℓ) :=
  (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val

/-- The `ℓ`-adic cyclotomic character with values in `ℚ̄_ℓ`. -/
noncomputable def cycU (ℓ : ℕ) [Fact ℓ.Prime] : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ :=
  (Units.map (toPadicAlgCl ℓ).toMonoidHom).comp (cycChar ℓ)

theorem continuous_cycU (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous (fun σ => ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) :=
  (continuous_toPadicAlgCl ℓ).comp (Units.continuous_val.comp (continuous_cycChar ℓ))

/-- The diagonal representation `σ ↦ diag(χ(σ)^{k i})`, `χ` the `ℓ`-adic cyclotomic character. -/
noncomputable def diagCyc (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (k : Fin n → ℕ) :
    Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ) where
  toFun σ := ⟨Matrix.diagonal fun i => ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ k i,
    Matrix.diagonal fun i => (((cycU ℓ σ)⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ k i,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       rw [← mul_pow, Units.mul_inv, one_pow],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       rw [← mul_pow, Units.inv_mul, one_pow]⟩
  map_one' := by
    ext : 1
    simp
  map_mul' σ τ := by
    ext : 1
    simp [Matrix.diagonal_mul_diagonal, mul_pow]

theorem diagCyc_val (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (k : Fin n → ℕ) (σ : Field.absoluteGaloisGroup ℚ) :
    (diagCyc ℓ k σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.diagonal fun i => ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ k i := rfl

theorem continuous_diagCyc (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (k : Fin n → ℕ) :
    Continuous (fun σ => (diagCyc ℓ k σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) := by
  simp only [diagCyc_val]
  exact Continuous.matrix_diagonal (continuous_pi fun i => (continuous_cycU ℓ).pow (k i))

theorem trace_diagCyc_frob (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (k : Fin n → ℕ) {σ : Field.absoluteGaloisGroup ℚ}
    {p : ℕ} (hp : p.Prime) (hpl : p ≠ ℓ) (hσ : IsFrobeniusAt σ p) :
    Matrix.trace (diagCyc ℓ k σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = ∑ i, (p : PadicAlgCl ℓ) ^ k i := by
  rw [diagCyc_val, Matrix.trace_diagonal]
  have : ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = p := by
    change toPadicAlgCl ℓ ((cycChar ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = _
    rw [cycChar_frob ℓ hp hpl hσ, map_natCast]
  simp [this]

/-- The exponents of the rank-8 representation: `ε⁰, …, ε⁶, ε³`. -/
def e8Exps : Fin 8 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 3]

/-- `∑ᵢ p^{e8Exps i}` is the neighbour count of `E8`. -/
theorem sum_e8Exps (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) :
    ∑ i, (p : PadicAlgCl ℓ) ^ e8Exps i = algebraMap ℚ (PadicAlgCl ℓ) (e8Neighbours p : ℚ) := by
  rw [map_natCast]
  simp [e8Exps, e8Neighbours, Fin.sum_univ_eight, Finset.sum_range_succ]

/-- At every prime `ℓ`, the representation `ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³` of `Gal(ℚ̄/ℚ)` is continuous and has Frobenius trace
`e8Neighbours p` at every prime `p ≠ ℓ`. On the gluing picture it is the holonomy of the rank-8 genus at `ℓ`. -/
theorem diagCyc_e8 (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous (fun σ => (diagCyc ℓ e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → p ≠ ℓ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (diagCyc ℓ e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl ℓ)) =
        algebraMap ℚ (PadicAlgCl ℓ) (e8Neighbours p : ℚ) :=
  ⟨continuous_diagCyc ℓ e8Exps, fun p hp hpl σ hσ => by
    rw [trace_diagCyc_frob ℓ e8Exps hp hpl hσ, sum_e8Exps]⟩

/-- The gluing eigen-system of `E8` has a Galois representation (at `ℓ = 2`, away from `{2}`). -/
theorem hasGaloisRep_e8 : HasGaloisRep 8 (fun p => (e8Neighbours p : ℚ)) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨2, h2, diagCyc 2 e8Exps, {2}, (diagCyc_e8 2).1, fun p hp hS σ hσ => ?_⟩
  exact (diagCyc_e8 2).2 p hp (by simpa using hS) σ hσ

/-- **The global holonomy of the rank-8 genus holds**: every eigen-system of its gluing operators is the system of
Frobenius traces of a continuous 8-dimensional `ℓ`-adic representation of `Gal(ℚ̄/ℚ)`. -/
theorem globalHolonomy_rank8 : GlobalHolonomy rank8 :=
  globalHolonomy_rank8_iff.2 hasGaloisRep_e8

/-- An eigen-system of the rank-8 gluing has eigenvalue `e8Neighbours p` at every prime `p`. -/
theorem eigenvalue_rank8 {f : rank8.ι → ℚ} {a : ℕ → ℚ} (h : IsHeckeEigen rank8 f a) {p : ℕ} (hp : p.Prime) :
    a p = e8Neighbours p := by
  obtain ⟨hf, ha⟩ := h
  have h0 : f 0 ≠ 0 := by
    intro h0
    apply hf
    funext i
    rw [Subsingleton.elim i 0, h0]
    rfl
  have := congrFun (ha p hp) 0
  simp [heckeAt, rank8, Matrix.mulVec, dotProduct] at this
  exact (this.resolve_right h0).symm

end RH.GluedGenus

#print axioms RH.GluedGenus.frob_rootOfUnity
#print axioms RH.GluedGenus.cycChar_frob
#print axioms RH.GluedGenus.continuous_diagCyc
#print axioms RH.GluedGenus.trace_diagCyc_frob
#print axioms RH.GluedGenus.diagCyc_e8
#print axioms RH.GluedGenus.hasGaloisRep_e8
#print axioms RH.GluedGenus.globalHolonomy_rank8
#print axioms RH.GluedGenus.eigenvalue_rank8
