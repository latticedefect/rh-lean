import Plans.Dec12.GluedGenus
import Lib.ClassField.Chebotarev.FrobeniusFilter

/-!
# The bridge from grh-compact's Frobenius to ours, and Chebotarev for our Frobenius elements

grh-compact (copied and repaired in `grh_port/`) proves Chebotarev's theorem in existence form for its own objects: the
field `Ω = AlgebraicClosure ℚ`, its places `ValuationSubring Ω`, and Frobenius elements `IsFrob A q σ` in valuation-ring
form. Our holonomy reads traces at `IsFrobeniusAt σ p`: Mathlib's `IsArithFrobAt` on the algebraic integers, in Mathlib's
absolute Galois group.

- `isFrobeniusAt_of_isFrob`: a Frobenius element at a place `A` over `p`, in their sense, is one in ours, at the prime of
  algebraic integers of `A`-value `< 1` (`primeBelow A`, prime, lying over `p`). It holds for any `Algebra ℚ Ω`
  structure on their side (`toAbs` reads their element as ours).
- `chebotarev_frob`: every nonempty open set of `Gal(ℚ̄/ℚ)` contains a Frobenius element at some prime outside any
  finite set. It is their `chebotarev`, run with the `Algebra ℚ` structure of Mathlib's absolute Galois group, so that
  their `Gal(Ω/ℚ)` and its Krull topology are ours.
-/

open NumberField

namespace RH.GluedGenus


section Instance

variable [Algebra ℚ Ω]

/-- The ring automorphism underlying an element of their `Gal(Ω/ℚ)`, on `AlgebraicClosure ℚ`. -/
noncomputable def toAbsRing (σ : Ω ≃ₐ[ℚ] Ω) : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ := σ.toRingEquiv

/-- An element of their `Gal(Ω/ℚ)` as an element of Mathlib's absolute Galois group of `ℚ`: the same ring automorphism
of the same field (every ring automorphism fixes `ℚ`). -/
noncomputable def toAbs (σ : Ω ≃ₐ[ℚ] Ω) : Field.absoluteGaloisGroup ℚ :=
  AlgEquiv.ofRingEquiv (f := toAbsRing σ) fun q =>
    DFunLike.congr_fun (RingHom.ext_rat ((toAbsRing σ).toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)))
      (algebraMap ℚ (AlgebraicClosure ℚ))) q

theorem toAbs_apply (σ : Ω ≃ₐ[ℚ] Ω) (x : AlgebraicClosure ℚ) :
    (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from toAbs σ) x = σ x := rfl

omit [Algebra ℚ Ω] in
/-- Algebraic integers have value at most 1 at every place of `Ω`. -/
theorem val_le_one_of_isIntegral (A : ValuationSubring Ω) {x : Ω} (hx : IsIntegral ℤ x) : A.valuation x ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := A))
  rw [← hy]
  exact y.2

/-- The algebraic integers inside a place `A` of `Ω`. -/
noncomputable def zbarToA (A : ValuationSubring Ω) : Zbar →+* A where
  toFun z := ⟨(z : AlgebraicClosure ℚ), (ValuationSubring.valuation_le_one_iff A _).1
    (val_le_one_of_isIntegral A ((mem_integralClosure_iff ℤ _).1 z.2))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- An algebraic integer as an element of `Ω`. -/
def zΩ (z : Zbar) : Ω := (z : AlgebraicClosure ℚ)

/-- The prime of the algebraic integers below a place `A` of `Ω`: the integers of value `< 1`. -/
noncomputable def primeBelow (A : ValuationSubring Ω) : Ideal Zbar :=
  (IsLocalRing.maximalIdeal A).comap (zbarToA A)

omit [Algebra ℚ Ω] in
theorem mem_primeBelow {A : ValuationSubring Ω} {z : Zbar} : z ∈ primeBelow A ↔ A.valuation (zΩ z) < 1 := by
  rw [primeBelow, Ideal.mem_comap]
  exact A.valuation_lt_one_iff (zbarToA A z)

instance (A : ValuationSubring Ω) : (primeBelow A).IsPrime := Ideal.comap_isPrime _ _

omit [Algebra ℚ Ω] in
theorem zΩ_intCast (n : ℤ) : zΩ (n : Zbar) = (n : Ω) := by
  show ((n : Zbar) : AlgebraicClosure ℚ) = (n : AlgebraicClosure ℚ)
  push_cast
  rfl

/-- A place `A` of `Ω` over the prime `v` of `ℚ` (their `IsPlaceOver`): an integer `n` has `A`-value `< 1` exactly when it
lies in `v`. -/
theorem val_intCast_lt_one_iff {A : ValuationSubring Ω} {v : FinPlace ℚ} (hA : IsPlaceOver A v) (n : ℤ) :
    A.valuation (n : Ω) < 1 ↔ (n : 𝓞 ℚ) ∈ v.asIdeal := by
  have h := hA (n : 𝓞 ℚ)
  have e : algebraMap ℚ Ω (algebraMap (𝓞 ℚ) ℚ (n : 𝓞 ℚ)) = (n : Ω) := by simp
  rwa [e] at h

/-- The prime below a place over `v` lies over the rational prime `v.q`. -/
theorem under_primeBelow {A : ValuationSubring Ω} {v : FinPlace ℚ} (hA : IsPlaceOver A v) (hp : v.q.Prime) :
    (primeBelow A).under ℤ = Ideal.span {(v.q : ℤ)} := by
  have hmem : ∀ n : ℤ, n ∈ (primeBelow A).under ℤ ↔ (n : 𝓞 ℚ) ∈ v.asIdeal := fun n => by
    have e : (algebraMap ℤ Zbar) n = (n : Zbar) := eq_intCast _ n
    rw [Ideal.under, Ideal.mem_comap, mem_primeBelow, e, zΩ_intCast]
    exact val_intCast_lt_one_iff hA n
  have hpmem : ((v.q : ℕ) : ℤ) ∈ (primeBelow A).under ℤ := by
    rw [hmem]
    exact_mod_cast Ideal.absNorm_mem v.asIdeal
  have hne : (primeBelow A).under ℤ ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, hmem, Int.cast_one]
    exact fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hpr : (Ideal.span {((v.q : ℕ) : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.mp hp)
  have hmax : (Ideal.span {((v.q : ℕ) : ℤ)}).IsMaximal :=
    hpr.isMaximal (by simp [hp.ne_zero])
  exact (hmax.eq_of_le hne ((Ideal.span_singleton_le_iff_mem _).2 hpmem)).symm

/-- **The bridge.** A Frobenius element at a place `A` of `Ω` over the prime `v` of `ℚ`, in grh-compact's valuation-ring
form `IsFrob`, is an arithmetic Frobenius element at `v.q` in ours (`IsFrobeniusAt`: Mathlib's `IsArithFrobAt` on the
algebraic integers), at the prime of algebraic integers below `A`. On the proof path it lets grh-compact's Chebotarev
produce our Frobenius elements, for the descent hypothesis of the holonomy. -/
theorem isFrobeniusAt_of_isFrob {A : ValuationSubring Ω} {v : FinPlace ℚ} (hA : IsPlaceOver A v) (hp : v.q.Prime)
    {σ : Ω ≃ₐ[ℚ] Ω} (hσ : IsFrob A v.q σ) : IsFrobeniusAt (toAbs σ) v.q := by
  refine (isFrobeniusAt_iff hp).2 ⟨primeBelow A, inferInstance, under_primeBelow hA hp, fun x => ?_⟩
  rw [mem_primeBelow]
  have hx : A.valuation (zΩ x) ≤ 1 := val_le_one_of_isIntegral A ((mem_integralClosure_iff ℤ _).1 x.2)
  have key := hσ.2 (zΩ x) hx
  have h1 : ((restrictToZbar (toAbs σ) x : Zbar) : AlgebraicClosure ℚ) = σ (zΩ x) :=
    algebraMap_restrictToZbar (toAbs σ) x
  have e : zΩ (restrictToZbar (toAbs σ) x - x ^ v.q) = σ • zΩ x - zΩ x ^ v.q := by
    show ((restrictToZbar (toAbs σ) x : AlgebraicClosure ℚ) - (x : AlgebraicClosure ℚ) ^ v.q) =
      σ (zΩ x) - zΩ x ^ v.q
    rw [h1]
    rfl
  rw [e]
  exact key

end Instance

/-- **Chebotarev for our Frobenius elements.** Every nonempty open set `W` of `Gal(ℚ̄/ℚ)` contains, for any finite set `S`
of primes, a Frobenius element at some prime `p ∉ S`. On the proof path it is the density step of the descent hypothesis
`QuadraticDescent`: traces of continuous representations that agree at Frobenius elements agree on open sets. -/
theorem chebotarev_frob {W : Set (Field.absoluteGaloisGroup ℚ)} (hW : IsOpen W) (hne : W.Nonempty) (S : Finset ℕ) :
    ∃ p ∉ S, p.Prime ∧ ∃ σ ∈ W, IsFrobeniusAt σ p := by
  let inst : Algebra ℚ Ω := @AlgebraicClosure.instAlgebra ℚ _ ℚ _ (Algebra.id ℚ)
  have hfin : {v : FinPlace ℚ | v.q ≤ S.sup id}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 ℚ) (S.sup id)).preimage
      (fun a _ b _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
  obtain ⟨v, hvS, hvp, A, hA, σ, hσW, hσ, -⟩ := @chebotarev ℚ _ _ inst W hW hne _ hfin
  exact ⟨v.q, fun h => hvS (Finset.le_sup (f := id) h), hvp, σ, hσW, isFrobeniusAt_of_isFrob hA hvp hσ⟩

/-- **Traces are determined by Frobenius traces.** Two continuous representations of `Gal(ℚ̄/ℚ)` into `GL_n(ℚ̄_ℓ)` whose
Frobenius elements have the same traces `a p` at the primes outside finite sets have the same trace at every element.
On the proof path it is the trace-agreement half of the descent hypothesis `QuadraticDescent`, and it says the traces
of the holonomy at `ℓ` are determined by the gluing eigenvalues. -/
theorem trace_eq_of_frob {n ℓ : ℕ} [Fact ℓ.Prime] {a : ℕ → ℚ}
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)} {S₁ S₂ : Finset ℕ}
    (h₁ : Continuous fun σ => (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (h₂ : Continuous fun σ => (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (t₁ : ∀ p, p.Prime → p ∉ S₁ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (t₂ : ∀ p, p.Prime → p ∉ S₂ → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (σ : Field.absoluteGaloisGroup ℚ) :
    Matrix.trace (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.trace (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
  by_contra hne
  have hU : IsOpen {τ : Field.absoluteGaloisGroup ℚ | Matrix.trace (ρ₁ τ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) ≠
      Matrix.trace (ρ₂ τ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))} :=
    (isClosed_eq h₁.matrix_trace h₂.matrix_trace).isOpen_compl
  obtain ⟨p, hpS, hp, τ, hτU, hτ⟩ := chebotarev_frob hU ⟨σ, hne⟩ (S₁ ∪ S₂)
  exact hτU ((t₁ p hp (fun h => hpS (Finset.mem_union_left _ h)) τ hτ).trans
    (t₂ p hp (fun h => hpS (Finset.mem_union_right _ h)) τ hτ).symm)

end RH.GluedGenus

#print axioms RH.GluedGenus.val_le_one_of_isIntegral
#print axioms RH.GluedGenus.mem_primeBelow
#print axioms RH.GluedGenus.under_primeBelow
#print axioms RH.GluedGenus.isFrobeniusAt_of_isFrob
#print axioms RH.GluedGenus.chebotarev_frob
#print axioms RH.GluedGenus.trace_eq_of_frob
