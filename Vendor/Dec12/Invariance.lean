-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/Invariance.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Invariance): the module laid out at Gate A as Plans.Dec12.Invariance, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit65. Do not edit; regenerate.
import Vendor.Dec12.FrobBridge
import Vendor.Dec12.Intertwiner
import Definitions.Def_U65_FrobBridge
import Definitions.Def_U65_Intertwiner
import Theorems.Thm_RH_GluedGenus_isFrobeniusAt_iff
import Theorems.Thm_RH_GluedGenus_isOpen_galE

/-!
# Trace invariance under conjugation, from Chebotarev

The extension of an irreducible representation `ρ` of `Gal(ℚ̄/ℚ(√-D))` to `Gal(ℚ̄/ℚ)` (`Intertwiner`) needs the traces of
`ρ` to be invariant under conjugation by `g₀`. Here they are, when `ρ` has Frobenius traces `a p`:
- `isFrobeniusAt_conj`: a conjugate `g σ g⁻¹` of a Frobenius element at `p` is a Frobenius element at `p` (at the image
  of the prime by `g`);
- `eq_of_frob_galE`: two continuous functions on `Gal(ℚ̄/ℚ(√-D))` that agree at its Frobenius elements outside a finite
  set agree everywhere (Chebotarev, `chebotarev_frob`, inside the open subgroup);
- `trace_conj_invariant`: so `h ↦ tr ρ(g₀ h g₀⁻¹)` and `h ↦ tr ρ(h)` are equal;
- `exists_extension_of_frob`: an irreducible continuous `ρ` with Frobenius traces `a p` extends to `Gal(ℚ̄/ℚ)`.
-/

namespace RH.GluedGenus

/-- **A conjugate of a Frobenius element is a Frobenius element at the same prime.** If `σ` is a Frobenius element at
`p` at the prime `Q` of the algebraic integers, `g σ g⁻¹` is one at the prime `g(Q)`. -/
theorem isFrobeniusAt_conj_vendored {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hσ : IsFrobeniusAt σ p)
    (g : Field.absoluteGaloisGroup ℚ) : IsFrobeniusAt (g * σ * g⁻¹) p := by
  obtain ⟨Q, hQ, hu, hF⟩ := (isFrobeniusAt_iff hp).1 hσ
  let φ : Zbar →+* Zbar := (restrictToZbar g⁻¹ : Zbar ≃ₐ[ℤ] Zbar).toRingEquiv.toRingHom
  have hφ : ∀ x, φ x = restrictToZbar g⁻¹ x := fun _ => rfl
  have hmul : ∀ a b : Field.absoluteGaloisGroup ℚ, ∀ x, restrictToZbar (a * b) x =
      restrictToZbar a (restrictToZbar b x) := fun a b x => by
    have h := map_mul (galRestrict ℤ ℚ (AlgebraicClosure ℚ) Zbar)
      (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from a) (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from b)
    exact congrArg (fun e : Zbar ≃ₐ[ℤ] Zbar => e x) h
  have hone : ∀ x, restrictToZbar 1 x = x := fun x => by
    have h := map_one (galRestrict ℤ ℚ (AlgebraicClosure ℚ) Zbar)
    exact congrArg (fun e : Zbar ≃ₐ[ℤ] Zbar => e x) h
  have hinv : ∀ x, restrictToZbar g⁻¹ (restrictToZbar g x) = x := fun x => by
    rw [← hmul, inv_mul_cancel, hone]
  refine (isFrobeniusAt_iff hp).2 ⟨Q.comap φ, Ideal.comap_isPrime _ _, ?_, fun x => ?_⟩
  · rw [Ideal.under, Ideal.comap_comap]
    convert hu using 2
    exact RingHom.ext_int _ _
  · rw [Ideal.mem_comap, map_sub, map_pow, hφ, hφ, hmul, hmul, hinv]
    exact hF _

/-- **Chebotarev inside `Gal(ℚ̄/ℚ(√-D))`.** Two continuous functions on it, into a Hausdorff space, that agree at every
Frobenius element at the primes outside a finite set agree everywhere. -/
theorem eq_of_frob_galE_vendored {X : Type*} [TopologicalSpace X] [T2Space X] {D : ℕ} {f₁ f₂ : galE D → X}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (S : Finset ℕ)
    (h : ∀ p, p.Prime → p ∉ S → ∀ σ : galE D, IsFrobeniusAt σ p → f₁ σ = f₂ σ) : f₁ = f₂ := by
  by_contra hne
  obtain ⟨σ0, hσ0⟩ := Function.ne_iff.1 hne
  have hU : IsOpen {τ : galE D | f₁ τ ≠ f₂ τ} := (isClosed_eq h₁ h₂).isOpen_compl
  have hU' : IsOpen (((↑) : galE D → Field.absoluteGaloisGroup ℚ) '' {τ : galE D | f₁ τ ≠ f₂ τ}) :=
    (isOpen_galE D).isOpenMap_subtype_val _ hU
  obtain ⟨p, hpS, hp, σ, ⟨τ, hτ, rfl⟩, hσ⟩ := chebotarev_frob_vendored hU' ⟨σ0, σ0, hσ0, rfl⟩ S
  exact hτ (h p hp hpS τ hσ)

/-- **Trace invariance.** A continuous representation `ρ` of `Gal(ℚ̄/ℚ(√-D))` whose Frobenius elements at the primes
`p ∤ 2Dℓ` have trace `a p` has `tr ρ(g₀ h g₀⁻¹) = tr ρ(h)` for every `h` and every `g₀ ∈ Gal(ℚ̄/ℚ)`. -/
theorem trace_conj_invariant_vendored {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ D : ℕ} [Fact ℓ.Prime] (hD : 0 < D)
    (g0 : Field.absoluteGaloisGroup ℚ) (ρ : galE D →* Matrix.GeneralLinearGroup ι (PadicAlgCl ℓ))
    (hρ : Continuous fun h => (ρ h : Matrix ι ι (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr : ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ → ∀ σ : galE D, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix ι ι (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)) (h : galE D) :
    Matrix.trace (ρ (conjE hD g0 h) : Matrix ι ι (PadicAlgCl ℓ)) =
      Matrix.trace (ρ h : Matrix ι ι (PadicAlgCl ℓ)) := by
  have hc : Continuous (conjE hD g0) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hne : 2 * D * ℓ ≠ 0 := by
    have := (Fact.out : ℓ.Prime).pos
    positivity
  refine congrFun (eq_of_frob_galE_vendored (f₁ := fun h => Matrix.trace (ρ (conjE hD g0 h) : Matrix ι ι (PadicAlgCl ℓ)))
    (f₂ := fun h => Matrix.trace (ρ h : Matrix ι ι (PadicAlgCl ℓ)))
    (hρ.comp hc).matrix_trace hρ.matrix_trace (2 * D * ℓ).primeFactors ?_) h
  intro p hp hpS σ hσ
  have hpd : ¬ p ∣ 2 * D * ℓ := fun hd => hpS (Nat.mem_primeFactors.2 ⟨hp, hd, hne⟩)
  have hconj : IsFrobeniusAt ((conjE hD g0 σ : galE D) : Field.absoluteGaloisGroup ℚ) p :=
    isFrobeniusAt_conj_vendored hp hσ g0
  rw [htr p hp hpd _ hconj, htr p hp hpd σ hσ]

/-- **The extension from Frobenius traces.** A continuous irreducible representation `ρ` of `Gal(ℚ̄/ℚ(√-D))` into
`GL_n(ℚ̄_ℓ)` (its image spans all matrices) whose Frobenius elements at `p ∤ 2Dℓ` have trace `a p` extends to a
continuous representation of `Gal(ℚ̄/ℚ)`, equal to `ρ` on `Gal(ℚ̄/ℚ(√-D))`. On the proof path it is the descent step of
`QuadraticDescent` for an irreducible representation over one field, short of choosing the sign at the inert primes. -/
theorem exists_extension_of_frob_vendored {n ℓ D : ℕ} [Fact ℓ.Prime] (hD : 0 < D) {g0 : Field.absoluteGaloisGroup ℚ}
    (hg0 : g0 ∉ galE D) (ρ : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ : Continuous fun h => (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hirr : Submodule.span (PadicAlgCl ℓ) (Set.range fun h => (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (a : ℕ → ℚ) (htr : ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ → ∀ σ : galE D, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)) :
    ∃ ρ' : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
      Continuous (fun σ => (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧ ∀ h : galE D, ρ' h = ρ h :=
  exists_extension_of_irreducible_vendored hD hg0 ρ hρ hirr (trace_conj_invariant_vendored hD g0 ρ hρ a htr)

end RH.GluedGenus

#print axioms RH.GluedGenus.isFrobeniusAt_conj_vendored
#print axioms RH.GluedGenus.eq_of_frob_galE_vendored
#print axioms RH.GluedGenus.trace_conj_invariant_vendored
#print axioms RH.GluedGenus.exists_extension_of_frob_vendored
