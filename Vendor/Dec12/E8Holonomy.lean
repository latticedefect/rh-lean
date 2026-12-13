-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: E8Holonomy): the module laid out at Gate A as Plans.Dec12.E8Holonomy, minus the
-- declarations frozen in ['Def_U64_E8Holonomy'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Dec12.GluedGenus
import Definitions.Def_U64_E8Holonomy
import Definitions.Def_U64_GluedGenus

/-!
# The holonomy of E8, closed

The open field of the glued genus, `GlobalHolonomy`, for the genus of rank 8: its gluing eigenvalue at `p` is the number of
isotropic lines of `E8 / p E8`, `1 + p + ⋯ + p⁶ + p³`, and the representation with those Frobenius traces is
`σ ↦ diag(χ(σ)^0, …, χ(σ)^6, χ(σ)^3)`, `χ` the `ℓ`-adic cyclotomic character (Mathlib's, continuous for the Krull topology).
At a Frobenius element at `p ≠ ℓ`, `χ = p` (`cycChar_frob`, from Mathlib's `AlgHom.IsArithFrobAt.apply_of_pow_eq_one` on
the roots of unity of `ℓ`-power order). So `GlobalHolonomy rank8` holds (`globalHolonomy_rank8`).
-/

namespace RH.GluedGenus




theorem continuous_cycChar_vendored (ℓ : ℕ) [Fact ℓ.Prime] : Continuous (cycChar ℓ) :=
  cyclotomicCharacter.continuous ℓ ℚ (AlgebraicClosure ℚ)


/-- A Frobenius element at `p` raises roots of unity of order prime to `p` to the `p`-th power. -/
theorem frob_rootOfUnity_vendored {σ : Field.absoluteGaloisGroup ℚ} {p m : ℕ} (hp : p.Prime) (hσ : IsFrobeniusAt σ p)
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
  have h3 := algebraMap_restrictToZbar_vendored σ ζ
  exact h3.symm.trans h2

/-- At a Frobenius element at `p ≠ ℓ` the `ℓ`-adic cyclotomic character is `p`. -/
theorem cycChar_frob_vendored (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime)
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
  rw [frob_rootOfUnity_vendored hp hσ hdvd ht', ZMod.val_natCast]
  conv_lhs => rw [← Nat.div_add_mod p (ℓ ^ n), pow_add, pow_mul, ht', one_pow, one_mul]




theorem continuous_toPadicAlgCl_vendored (ℓ : ℕ) [Fact ℓ.Prime] : Continuous (toPadicAlgCl ℓ) :=
  (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val




theorem continuous_cycU_vendored (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous (fun σ => ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) :=
  (continuous_toPadicAlgCl_vendored ℓ).comp (Units.continuous_val.comp (continuous_cycChar_vendored ℓ))




theorem diagCyc_val_vendored (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (k : Fin n → ℕ) (σ : Field.absoluteGaloisGroup ℚ) :
    (diagCyc ℓ k σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.diagonal fun i => ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ k i := rfl

theorem continuous_diagCyc_vendored (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (k : Fin n → ℕ) :
    Continuous (fun σ => (diagCyc ℓ k σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) := by
  simp only [diagCyc_val_vendored]
  exact Continuous.matrix_diagonal (continuous_pi fun i => (continuous_cycU_vendored ℓ).pow (k i))

theorem trace_diagCyc_frob_vendored (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (k : Fin n → ℕ) {σ : Field.absoluteGaloisGroup ℚ}
    {p : ℕ} (hp : p.Prime) (hpl : p ≠ ℓ) (hσ : IsFrobeniusAt σ p) :
    Matrix.trace (diagCyc ℓ k σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = ∑ i, (p : PadicAlgCl ℓ) ^ k i := by
  rw [diagCyc_val_vendored, Matrix.trace_diagonal]
  have : ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = p := by
    change toPadicAlgCl ℓ ((cycChar ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = _
    rw [cycChar_frob_vendored ℓ hp hpl hσ, map_natCast]
  simp [this]




/-- `∑ᵢ p^{e8Exps i}` is the neighbour count of `E8`. -/
theorem sum_e8Exps_vendored (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) :
    ∑ i, (p : PadicAlgCl ℓ) ^ e8Exps i = algebraMap ℚ (PadicAlgCl ℓ) (e8Neighbours p : ℚ) := by
  rw [map_natCast]
  simp [e8Exps, e8Neighbours, Fin.sum_univ_eight, Finset.sum_range_succ]

/-- At every prime `ℓ`, the representation `ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³` of `Gal(ℚ̄/ℚ)` is continuous and has Frobenius trace
`e8Neighbours p` at every prime `p ≠ ℓ`. On the gluing picture it is the holonomy of the rank-8 genus at `ℓ`. -/
theorem diagCyc_e8_vendored (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous (fun σ => (diagCyc ℓ e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → p ≠ ℓ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (diagCyc ℓ e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl ℓ)) =
        algebraMap ℚ (PadicAlgCl ℓ) (e8Neighbours p : ℚ) :=
  ⟨continuous_diagCyc_vendored ℓ e8Exps, fun p hp hpl σ hσ => by
    rw [trace_diagCyc_frob_vendored ℓ e8Exps hp hpl hσ, sum_e8Exps_vendored]⟩

/-- The gluing eigen-system of `E8` has a Galois representation (at `ℓ = 2`, away from `{2}`). -/
theorem hasGaloisRep_e8_vendored : HasGaloisRep 8 (fun p => (e8Neighbours p : ℚ)) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨2, h2, diagCyc 2 e8Exps, {2}, (diagCyc_e8_vendored 2).1, fun p hp hS σ hσ => ?_⟩
  exact (diagCyc_e8_vendored 2).2 p hp (by simpa using hS) σ hσ

/-- **The global holonomy of the rank-8 genus holds**: every eigen-system of its gluing operators is the system of
Frobenius traces of a continuous 8-dimensional `ℓ`-adic representation of `Gal(ℚ̄/ℚ)`. -/
theorem globalHolonomy_rank8_vendored : GlobalHolonomy rank8 :=
  globalHolonomy_rank8_iff_vendored.2 hasGaloisRep_e8_vendored

/-- An eigen-system of the rank-8 gluing has eigenvalue `e8Neighbours p` at every prime `p`. -/
theorem eigenvalue_rank8_vendored {f : rank8.ι → ℚ} {a : ℕ → ℚ} (h : IsHeckeEigen rank8 f a) {p : ℕ} (hp : p.Prime) :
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

#print axioms RH.GluedGenus.frob_rootOfUnity_vendored
#print axioms RH.GluedGenus.cycChar_frob_vendored
#print axioms RH.GluedGenus.continuous_diagCyc_vendored
#print axioms RH.GluedGenus.trace_diagCyc_frob_vendored
#print axioms RH.GluedGenus.diagCyc_e8_vendored
#print axioms RH.GluedGenus.hasGaloisRep_e8_vendored
#print axioms RH.GluedGenus.globalHolonomy_rank8_vendored
#print axioms RH.GluedGenus.eigenvalue_rank8_vendored
