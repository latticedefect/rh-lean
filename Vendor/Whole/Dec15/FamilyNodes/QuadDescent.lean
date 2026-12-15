import Vendor.Dec12.SignChoice
import Vendor.Whole.Dec13.RhoDelta.AdmissibleFields
import Lib.GaloisRep.Pseudocharacter.FibreSum
import Theorems.Thm_RH_GluedGenus_isFrobeniusAt_iff
import Theorems.Thm_RH_GluedGenus_algebraMap_restrictToZbar
import Theorems.Thm_RH_GluedGenus_exists_extension_of_frob
import Theorems.Thm_RH_GluedGenus_sign_choice_two_fields
import Theorems.Thm_RH_GluedGenus_sign_eq_four_fields
import Theorems.Thm_RH_GluedGenus_trace_eq_two_fields
import Theorems.Thm_RH_GluedGenus_exists_mem_galE_not_mem_of_squarefree
import Theorems.Thm_RH_GluedGenus_eq_of_isSquare_mul
import Theorems.Thm_RH_GluedGenus_mem_galE_iff
import Theorems.Thm_RH_GluedGenus_isTraceNondeg_of_span_top'

/-!
# The quadratic descent, for strongly irreducible systems

`RH.GluedGenus.QuadraticDescent n ℓ` asks: if for every squarefree `D > 0` a system `a` is the Frobenius traces of a
continuous `n`-dimensional representation of `Gal(ℚ̄/ℚ(√-D))` at `ℓ` (`p ∤ 2Dℓ`), it is the Frobenius traces of one of
`Gal(ℚ̄/ℚ)`. This file proves it for every `a` that is **strongly irreducible over one `ℚ(√-D₀)`**: its representation
over `ℚ(√-D₀)` stays irreducible (its image spans all matrices) on every biquadratic `Gal(ℚ̄/ℚ(√-D₀, √-D))`
(`hasGaloisRep_of_stronglyIrreducible`). Rank 0 and rank 1 need nothing more (`quadraticDescent_zero`,
`quadraticDescent_one`).

The proof assembles the glued-genus pieces of 12 December:
* `exists_extension_of_frob` (Brauer–Nesbitt, Schur, Chebotarev): the representation over `ℚ(√-D₀)` extends to `ρ̃`;
* `sign_choice_two_fields`: against every second field `ℚ(√-D)`, `tr ρ_D = c_D · tr ρ̃` off `Gal(ℚ̄/ℚ(√-D₀))`;
* `sign_eq_four_fields`: all the `c_D` are one `c`, through the fourth field `D''' = sqfree(D₀ D₁ D)`;
* `ρ̂ = ρ̃` or `ρ̃ ⊗ χ_{D₀}` (the sign character), as `c = 1` or `-1`, has the trace of `ρ_D` on every `Gal(ℚ̄/ℚ(√-D))`.

The pieces the 12 December notes listed as missing, proved here:
* the index-2 hypothesis (`index_subgroupOf_galE`);
* the semisimplicity of the second field's representation (`span_eq_top_of_trace_eq`: a representation with the traces of
  an irreducible one is irreducible, by counting dimensions);
* the Frobenius step: a Frobenius element at an odd prime `p` fixes `√-D` for `D` the squarefree part of `p − 1`
  (`frob_mem_galE`), so every Frobenius element at `p ∤ 2ℓ` lies in some `Gal(ℚ̄/ℚ(√-D))` with `p ∤ D`;
* the decidable-equality transport between the port's classical `GL` and `HasGaloisRep`'s (`exists_glTransport`).

Not here: the reducible case (`n ≥ 2` and no strongly irreducible reference field).
-/

set_option autoImplicit false

namespace RH.FamilyNodes

open RH.GluedGenus RH.RhoDelta

/-! ## Transport between the two decidable equalities on the index type -/

/-- A representation into `GL` for one decidable equality on `ι` is a representation into `GL` for any other, with the same
matrices. The port's files make `Classical.decEq` an instance; `HasGaloisRep` was elaborated with `instDecidableEqFin`. -/
theorem exists_glTransport {ι : Type} [Fintype ι] {k : Type} [CommRing k] {G : Type*} [Group G]
    {i₁ : DecidableEq ι} [i₂ : DecidableEq ι] (ρ : G →* @Matrix.GeneralLinearGroup ι k i₁ _ _) :
    ∃ ρ' : G →* @Matrix.GeneralLinearGroup ι k i₂ _ _,
      ∀ g, (ρ' g : Matrix ι ι k) = (ρ g : Matrix ι ι k) := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact ⟨ρ, fun _ => rfl⟩

/-- `HasGaloisRepOverAt` with the `GL` of this file. -/
theorem exists_rep_of_overAt {ℓ D n : ℕ} [Fact ℓ.Prime] {a : ℕ → ℚ} (h : HasGaloisRepOverAt ℓ D n a) :
    ∃ ρ : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
      Continuous (fun σ => (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
      ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ → ∀ σ : galE D, IsFrobeniusAt σ p →
        Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p) := by
  obtain ⟨ρ, hc, ht⟩ := h
  obtain ⟨ρ', hρ'⟩ := exists_glTransport ρ
  refine ⟨ρ', ?_, fun p hp hpd σ hσ => ?_⟩
  · have e : (fun σ => (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) =
        fun σ => (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) :=
      funext hρ'
    rw [e]; exact hc
  · rw [hρ']; exact ht p hp hpd σ hσ

/-! ## A representation with the traces of an irreducible one is irreducible -/

section Span

variable {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G]

theorem eq_zero_of_trace_mul_eq_zero {r : G →* Matrix.GeneralLinearGroup ι k}
    (hirr : Submodule.span k (Set.range fun g => (r g : Matrix ι ι k)) = ⊤) {y : Matrix ι ι k}
    (hy : ∀ g, (y * (r g : Matrix ι ι k)).trace = 0) : y = 0 := by
  have hall : ∀ z : Matrix ι ι k, (y * z).trace = 0 := by
    intro z
    have hz : z ∈ Submodule.span k (Set.range fun g => (r g : Matrix ι ι k)) := hirr ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem _ hm => obtain ⟨g, rfl⟩ := hm; exact hy g
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mul_add, Matrix.trace_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mul_smul, Matrix.trace_smul, ha, smul_zero]
  exact Matrix.ext_iff_trace_mul_right.2 fun z => by rw [hall z, Matrix.zero_mul, Matrix.trace_zero]

theorem trace_linearCombination_mul (r : G →* Matrix.GeneralLinearGroup ι k) (c : G →₀ k) (h : G) :
    ((Finsupp.linearCombination k (fun g => (r g : Matrix ι ι k)) c) * (r h : Matrix ι ι k)).trace =
      c.sum (fun g a => a * ((r (g * h) : Matrix ι ι k)).trace) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Matrix.trace_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, map_mul, Units.val_mul]

/-- **Irreducibility is read off the traces.** If `r₁` is irreducible (its image spans all matrices) and `r₂` has the
same traces, `r₂` is irreducible: a linear relation among the `r₂(g)` is one among the `r₁(g)`, because the trace form of
all matrices is non-degenerate, so the span of the `r₂(g)` is at least as big. -/
theorem span_eq_top_of_trace_eq {r₁ r₂ : G →* Matrix.GeneralLinearGroup ι k}
    (hirr : Submodule.span k (Set.range fun g => (r₁ g : Matrix ι ι k)) = ⊤)
    (ht : ∀ g, (r₂ g : Matrix ι ι k).trace = (r₁ g : Matrix ι ι k).trace) :
    Submodule.span k (Set.range fun g => (r₂ g : Matrix ι ι k)) = ⊤ := by
  set L₁ := Finsupp.linearCombination k (fun g => (r₁ g : Matrix ι ι k))
  set L₂ := Finsupp.linearCombination k (fun g => (r₂ g : Matrix ι ι k))
  have hker : LinearMap.ker L₂ ≤ LinearMap.ker L₁ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    refine eq_zero_of_trace_mul_eq_zero hirr fun h => ?_
    rw [trace_linearCombination_mul r₁ c h]
    have e := trace_linearCombination_mul r₂ c h
    rw [hc, Matrix.zero_mul, Matrix.trace_zero] at e
    simp only [ht] at e
    exact e.symm
  have h1 : LinearMap.range L₁ = ⊤ := by rw [Finsupp.range_linearCombination]; exact hirr
  rw [← Finsupp.range_linearCombination]
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  let φ := (LinearMap.ker L₂).liftQ L₁ hker
  have hφ : LinearMap.range φ = ⊤ := by rw [Submodule.range_liftQ, h1]
  let e := L₂.quotKerEquivRange
  have : Module.Finite k ((G →₀ k) ⧸ LinearMap.ker L₂) := Module.Finite.equiv e.symm
  calc Module.finrank k (Matrix ι ι k) = Module.finrank k (LinearMap.range φ) := by
        rw [hφ, finrank_top]
    _ ≤ Module.finrank k ((G →₀ k) ⧸ LinearMap.ker L₂) := LinearMap.finrank_range_le φ
    _ = Module.finrank k (LinearMap.range L₂) := e.finrank_eq

end Span

/-! ## The index-2 facts and the Frobenius step -/

/-- An element of `Gal(ℚ̄/ℚ(√-D'))` outside `Gal(ℚ̄/ℚ(√-D))` makes `Gal(ℚ̄/ℚ(√-D)) ∩ Gal(ℚ̄/ℚ(√-D'))` of index 2 in
`Gal(ℚ̄/ℚ(√-D'))`. -/
theorem index_subgroupOf_galE {D D' : ℕ} (hD : 0 < D) {x : Field.absoluteGaloisGroup ℚ} (hx' : x ∈ galE D')
    (hx : x ∉ galE D) : ((galE D).subgroupOf (galE D')).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨x, hx'⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  have h := Subgroup.mul_mem_iff_of_index_two (index_galE hD) (a := (b : Field.absoluteGaloisGroup ℚ)) (b := x)
  by_cases hb : (b : Field.absoluteGaloisGroup ℚ) ∈ galE D
  · exact Or.inr ⟨hb, fun h' => hx (h.1 h' |>.1 hb)⟩
  · exact Or.inl ⟨h.2 ⟨fun h' => absurd h' hb, fun h' => absurd h' hx⟩, hb⟩

/-- **A Frobenius element at an odd prime fixes a square root of `1 − p`.** If `y² = 1 − p` and `σ` is a Frobenius
element at an odd prime `p`, then `σ y = y`: `σ y ≡ yᵖ = y (1 − p)^{(p−1)/2} ≡ y` modulo a prime over `p`, and `σ y = −y`
would put `2y`, hence `4y² = 4 − 4p`, hence `4`, in that prime. -/
theorem frob_fix_of_sq {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ : IsFrobeniusAt σ p) {y : AlgebraicClosure ℚ} (hy : y ^ 2 = 1 - (p : AlgebraicClosure ℚ)) :
    (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) y = y := by
  set τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ with hτdef
  have hτ2 : (τ y - y) * (τ y + y) = 0 := by
    have : τ y ^ 2 = y ^ 2 := by rw [← map_pow, hy, map_sub, map_one, map_natCast]
    linear_combination this
  rcases mul_eq_zero.1 hτ2 with h | h
  · linear_combination h
  exfalso
  have hneg : τ y = -y := by linear_combination h
  have hint : IsIntegral ℤ y := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C ((p : ℤ) - 1), Polynomial.monic_X_pow_add_C _ two_ne_zero, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hy, map_sub, map_one, map_natCast]
    ring
  let yZ : Zbar := ⟨y, hint⟩
  obtain ⟨Q, hQ, hu, hF⟩ := (isFrobeniusAt_iff hp).1 hσ
  have hres : restrictToZbar σ yZ = -yZ := by
    apply Subtype.ext
    have e := algebraMap_restrictToZbar σ yZ
    exact e.trans hneg
  have hyZ2 : yZ ^ 2 = 1 - (p : Zbar) := Subtype.ext (by simpa using hy)
  have hpQ : (p : Zbar) ∈ Q := by
    have : ((p : ℤ)) ∈ Q.under ℤ := by rw [hu]; exact Ideal.subset_span rfl
    simpa [Ideal.under, Ideal.mem_comap] using this
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := (hp.eq_two_or_odd'.resolve_left hp2)
  have hpow' : yZ ^ p = yZ * (yZ ^ 2) ^ m := by rw [hm, pow_succ, pow_mul]; ring
  have hpow : yZ ^ p - yZ = yZ * ((1 - (p : Zbar)) ^ m - 1) := by
    rw [hpow', hyZ2]; ring
  have hdvd : (1 - (p : Zbar)) - 1 ∣ (1 - (p : Zbar)) ^ m - 1 := by
    simpa using sub_dvd_pow_sub_pow (1 - (p : Zbar)) 1 m
  have h1 : (1 - (p : Zbar)) ^ m - 1 ∈ Q := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc]
    exact Q.mul_mem_right c (by simpa using Q.neg_mem hpQ)
  have h2 : yZ ^ p - yZ ∈ Q := by rw [hpow]; exact Q.mul_mem_left _ h1
  have h3 := hF yZ
  rw [hres] at h3
  have h4 : -(2 * yZ) ∈ Q := by
    have := Q.add_mem h3 h2
    rwa [show -yZ - yZ ^ p + (yZ ^ p - yZ) = -(2 * yZ) by ring] at this
  have h5 : (4 : Zbar) ∈ Q := by
    have e1 := Q.mul_mem_left (-(2 * yZ)) h4
    have e2 := Q.mul_mem_left 4 hpQ
    have := Q.add_mem e1 e2
    rwa [show -(2 * yZ) * -(2 * yZ) + 4 * (p : Zbar) = 4 by
      rw [show -(2 * yZ) * -(2 * yZ) = 4 * yZ ^ 2 by ring, hyZ2]; ring] at this
  have h6 : ((4 : ℕ) : ℤ) ∈ Q.under ℤ := by
    simpa [Ideal.under, Ideal.mem_comap] using h5
  rw [hu, Ideal.mem_span_singleton] at h6
  have h7 : p ∣ 2 ^ 2 := by exact_mod_cast h6
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h7))

/-- **The Frobenius step.** If `s² D = p − 1`, a Frobenius element at the odd prime `p` lies in `Gal(ℚ̄/ℚ(√-D))`:
`s √-D` squares to `1 − p`. -/
theorem frob_mem_galE {σ : Field.absoluteGaloisGroup ℚ} {p s D : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ : IsFrobeniusAt σ p) (hsD : s ^ 2 * D = p - 1) : σ ∈ galE D := by
  have hs : s ≠ 0 := by
    rintro rfl
    have := hp.two_le
    simp at hsD
    omega
  rw [mem_galE_iff]
  have hy : ((s : AlgebraicClosure ℚ) * sqrtNeg D) ^ 2 = 1 - (p : AlgebraicClosure ℚ) := by
    rw [mul_pow, sqrtNeg_sq]
    have e : ((s ^ 2 * D : ℕ) : AlgebraicClosure ℚ) = ((p - 1 : ℕ) : AlgebraicClosure ℚ) := by rw [hsD]
    push_cast [Nat.cast_sub hp.one_le] at e
    linear_combination -e
  have h := frob_fix_of_sq hp hp2 hσ hy
  rw [map_mul, map_natCast] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hs) h

/-- Every Frobenius element at a prime `p ∤ 2ℓ` lies in some `Gal(ℚ̄/ℚ(√-D))` with `D` squarefree and `p ∤ 2Dℓ`. -/
theorem exists_galE_of_frob {σ : Field.absoluteGaloisGroup ℚ} {p ℓ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpℓ : p ≠ ℓ)
    (hℓ : ℓ.Prime) (hσ : IsFrobeniusAt σ p) :
    ∃ D, Squarefree D ∧ ¬ p ∣ 2 * D * ℓ ∧ σ ∈ galE D := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  obtain ⟨D, s, hD0, -, hsD, hsq⟩ := Nat.sq_mul_squarefree_of_pos hp1
  refine ⟨D, hsq, fun hd => ?_, frob_mem_galE hp hp2 hσ hsD⟩
  rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
  · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd)
    · have hDp : D ∣ p - 1 := ⟨s ^ 2, by rw [← hsD, mul_comm]⟩
      have := Nat.le_of_dvd hp1 (dvd_trans hd hDp)
      omega
  · exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).1 hd)

/-! ## The descent -/

section Descent

local notation "Gℚ" => Field.absoluteGaloisGroup ℚ

/-- The descent for one system `a`: if `a` has a representation over every `ℚ(√-D)` at `ℓ`, it has one over `ℚ`.
`QuadraticDescent n ℓ` is this for every `a` (`quadraticDescent_iff`). -/
def DescendsAt (n ℓ : ℕ) [Fact ℓ.Prime] (a : ℕ → ℚ) : Prop :=
  (∀ D, Squarefree D → 0 < D → HasGaloisRepOverAt ℓ D n a) → HasGaloisRep n a

theorem quadraticDescent_iff {n ℓ : ℕ} [Fact ℓ.Prime] : QuadraticDescent n ℓ ↔ ∀ a, DescendsAt n ℓ a := Iff.rfl

/-- **Strongly irreducible over `ℚ(√-D₀)`.** `a` is the Frobenius traces (`p ∤ 2D₀ℓ`) of a continuous representation
`ρ₀` of `Gal(ℚ̄/ℚ(√-D₀))` at `ℓ` that stays irreducible (its image spans all matrices) on `Gal(ℚ̄/ℚ(√-D₀, √-D))` for every
squarefree `D` (for `D = D₀`, on `Gal(ℚ̄/ℚ(√-D₀))` itself). It fails when `ρ₀` is induced from a biquadratic field, and
for every sum of two or more pieces. It holds, for instance, when the image of `ρ₀` is open (Lie irreducible). By
`span_eq_top_of_trace_eq` it is a property of the traces `a`, not of the chosen `ρ₀`. -/
def StronglyIrreducibleAt (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (a : ℕ → ℚ) : Prop :=
  ∃ D₀, Squarefree D₀ ∧ ∃ ρ₀ : galE D₀ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
    Continuous (fun σ => (ρ₀ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
    (∀ p, p.Prime → ¬ p ∣ 2 * D₀ * ℓ → ∀ σ : galE D₀, IsFrobeniusAt σ p →
      Matrix.trace (ρ₀ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)) ∧
    ∀ D, Squarefree D → Submodule.span (PadicAlgCl ℓ)
      (Set.range fun κ : (galE D).subgroupOf (galE D₀) => (ρ₀ (κ : galE D₀) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤

/-- The irreducibility of `StronglyIrreducibleAt`, read on an extension `ρ̃` of `ρ₀`, in the form
`sign_choice_two_fields` asks (any group; `H`, `K` are `Gal(ℚ̄/ℚ(√-D₀))`, `Gal(ℚ̄/ℚ(√-D))`). -/
theorem span_ext_eq {G : Type} [Group G] {H K : Subgroup G} {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : Type} [Field k] (ρ₀ : H →* Matrix.GeneralLinearGroup ι k) (ρt : G →* Matrix.GeneralLinearGroup ι k)
    (hext : ∀ h : H, ρt h = ρ₀ h)
    (hspan : Submodule.span k (Set.range fun κ : K.subgroupOf H => (ρ₀ (κ : H) : Matrix ι ι k)) = ⊤) :
    Submodule.span k (Set.range fun κ : H.subgroupOf K => (ρt ((κ : K) : G) : Matrix ι ι k)) = ⊤ := by
  refine eq_top_iff.2 (hspan.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨κ, rfl⟩
  refine ⟨⟨⟨(κ : H), Subgroup.mem_subgroupOf.1 κ.2⟩, Subgroup.mem_subgroupOf.2 (κ : H).2⟩, ?_⟩
  show (ρt ((κ : H) : G) : Matrix ι ι k) = _
  rw [hext]

/-- **The gluing.** From a strongly irreducible `ρ₀` over `ℚ(√-D₀)` and representations `ρ_D` over every `ℚ(√-D)` with the
same Frobenius traces, one continuous `ρ̂` of `Gal(ℚ̄/ℚ)` has the trace of `ρ₀` on `Gal(ℚ̄/ℚ(√-D₀))` and the trace of `ρ_D`
on every `Gal(ℚ̄/ℚ(√-D))`. -/
theorem exists_glue {n ℓ : ℕ} [Fact ℓ.Prime] (a : ℕ → ℚ) {D₀ : ℕ} (hD₀ : Squarefree D₀)
    (ρ₀ : galE D₀ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hc₀ : Continuous (fun σ => (ρ₀ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (htr₀ : ∀ p, p.Prime → ¬ p ∣ 2 * D₀ * ℓ → ∀ σ : galE D₀, IsFrobeniusAt σ p →
      Matrix.trace (ρ₀ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hspan : ∀ D, Squarefree D → Submodule.span (PadicAlgCl ℓ)
      (Set.range fun κ : (galE D).subgroupOf (galE D₀) => (ρ₀ (κ : galE D₀) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (ρ : ∀ D, Squarefree D → galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hc : ∀ D hD, Continuous (fun σ => (ρ D hD σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (htr : ∀ D hD, ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ → ∀ σ : galE D, IsFrobeniusAt σ p →
      Matrix.trace (ρ D hD σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)) :
    ∃ ρh : Gℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
      Continuous (fun σ => (ρh σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
      (∀ σ : galE D₀, Matrix.trace (ρh σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = Matrix.trace (ρ₀ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
      ∀ D (hD : Squarefree D), D ≠ D₀ → ∀ σ : galE D,
        Matrix.trace (ρh σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = Matrix.trace (ρ D hD σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, continuous_const, fun σ => by simp only [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty],
      fun D hD _ σ => by simp only [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty]⟩
  have pos : ∀ {D : ℕ}, Squarefree D → 0 < D := fun hD => Nat.pos_of_ne_zero hD.ne_zero
  have hD₀p := pos hD₀
  obtain ⟨D₁, hD₁, hne₁⟩ : ∃ D₁, Squarefree D₁ ∧ D₁ ≠ D₀ := by
    by_cases h1 : D₀ = 1
    · exact ⟨2, Nat.squarefree_two, by omega⟩
    · exact ⟨1, squarefree_one, Ne.symm h1⟩
  obtain ⟨g0, -, -, hg0⟩ := exists_mem_galE_not_mem_of_squarefree hD₀ hD₁ hD₁ (Ne.symm hne₁) (Ne.symm hne₁)
  have hirr₀ : Submodule.span (PadicAlgCl ℓ) (Set.range fun h : galE D₀ => (ρ₀ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤ := by
    refine eq_top_iff.2 ((hspan D₀ hD₀).symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨κ, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨ρt, hct, hext⟩ := exists_extension_of_frob hD₀p hg0 ρ₀ hc₀ hirr₀ a htr₀
  have htrt : ∀ p, p.Prime → ¬ p ∣ 2 * D₀ * ℓ → ∀ σ, σ ∈ galE D₀ → IsFrobeniusAt σ p →
      Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p) := fun p hp hpd σ hσ hF => by
    have e : ρt σ = ρ₀ ⟨σ, hσ⟩ := hext ⟨σ, hσ⟩
    rw [e]; exact htr₀ p hp hpd ⟨σ, hσ⟩ hF
  -- on `Gal(ℚ̄/ℚ(√-D₀)) ∩ Gal(ℚ̄/ℚ(√-D))` the traces of `ρ̃` and `ρ_D` agree (Chebotarev)
  have htwo : ∀ D (hD : Squarefree D) (σ : Gℚ) (h₀ : σ ∈ galE D₀) (h : σ ∈ galE D),
      Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = Matrix.trace (ρ D hD ⟨σ, h⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
    intro D hD σ h₀ h
    have e : ρt σ = ρ₀ ⟨σ, h₀⟩ := hext ⟨σ, h₀⟩
    rw [e]
    exact trace_eq_two_fields hD₀p (pos hD) ρ₀ hc₀ (ρ D hD) (hc D hD) a htr₀ (htr D hD) σ h₀ h
  -- the sign against each second field
  have hsign : ∀ D (hD : Squarefree D), D ≠ D₀ → ∃ c : PadicAlgCl ℓ, c * c = 1 ∧
      ∀ σ : galE D, (σ : Gℚ) ∉ galE D₀ →
        Matrix.trace (ρ D hD σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = c * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
    intro D hD hne
    obtain ⟨x, hx1, -, hx⟩ := exists_mem_galE_not_mem_of_squarefree hD₀ hD hD (Ne.symm hne) (Ne.symm hne)
    have hK := index_subgroupOf_galE hD₀p hx1 hx
    have hirr := span_ext_eq ρ₀ ρt hext (hspan D hD)
    have hss : IsTraceNondeg ((ρ D hD).comp ((galE D₀).subgroupOf (galE D)).subtype) := by
      apply isTraceNondeg_of_span_top'
      exact span_eq_top_of_trace_eq
        (r₁ := (ρt.comp (galE D).subtype).comp ((galE D₀).subgroupOf (galE D)).subtype) hirr
        (fun κ => (htwo D hD _ (Subgroup.mem_subgroupOf.1 κ.2) (κ : galE D).2).symm)
    exact sign_choice_two_fields hn hD₀p (pos hD) ρt hct (ρ D hD) (hc D hD) a htrt (htr D hD) hK hirr hss
  obtain ⟨c, hcc, hc₁⟩ := hsign D₁ hD₁ hne₁
  -- one sign for every second field, through the fourth field
  have hall : ∀ D (hD : Squarefree D), D ≠ D₀ → ∀ σ : galE D, (σ : Gℚ) ∉ galE D₀ →
      Matrix.trace (ρ D hD σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = c * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
    intro D hD hne
    by_cases h1 : D = D₁
    · subst h1; exact hc₁
    obtain ⟨cD, -, hcD⟩ := hsign D hD hne
    obtain ⟨D₃, s, -, -, hs, hD₃⟩ :=
      Nat.sq_mul_squarefree_of_pos (Nat.mul_pos (Nat.mul_pos hD₀p (pos hD₁)) (pos hD))
    have hne₃ : D₃ ≠ D₀ := by
      rintro rfl
      have e : D₃ * (D₁ * D) = D₃ * (s * s) := by rw [← mul_assoc, ← hs]; ring
      exact h1 (eq_of_isSquare_mul hD₁ hD ⟨s, Nat.eq_of_mul_eq_mul_left hD₀p e⟩).symm
    obtain ⟨c₃, -, hc₃⟩ := hsign D₃ hD₃ hne₃
    obtain ⟨x, hx1, hx2, hx⟩ :=
      exists_mem_galE_not_mem_of_squarefree hD₀ hD₁ hD (Ne.symm hne₁) (Ne.symm hne)
    have heq := sign_eq_four_fields hn hD₀p (pos hD₁) (pos hD) hs.symm ρt (ρ D₁ hD₁) (hc D₁ hD₁) (ρ D hD)
      (hc D hD) (ρ D₃ hD₃) (hc D₃ hD₃) a (htr D₁ hD₁) (htr D hD) (htr D₃ hD₃) c cD c₃ hc₁ hcD hc₃ x hx1 hx2 hx
      (span_ext_eq ρ₀ ρt hext (hspan D₁ hD₁)) (span_ext_eq ρ₀ ρt hext (hspan D hD))
    rw [heq]; exact hcD
  have hc2 : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by linear_combination hcc
    rcases mul_eq_zero.1 this with h | h
    · left; linear_combination h
    · right; linear_combination h
  obtain ⟨ρh, hch, hon, hoff⟩ : ∃ ρh : Gℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
      Continuous (fun σ => (ρh σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
      (∀ σ, σ ∈ galE D₀ → Matrix.trace (ρh σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
      (∀ σ, σ ∉ galE D₀ → Matrix.trace (ρh σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = c * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) := by
    rcases hc2 with rfl | rfl
    · exact ⟨ρt, hct, fun _ _ => rfl, fun σ _ => (one_mul _).symm⟩
    · have hval : ∀ σ, (twistByChar (signChar ℓ hD₀p) ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
          ((signChar ℓ hD₀p σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) • (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := fun σ => by
        simp [twistByChar, Units.smul_def]
      refine ⟨twistByChar (signChar ℓ hD₀p) ρt, ?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
      · rw [funext hval]; exact (continuous_signChar ℓ hD₀p).smul hct
      · rw [hval, signChar_of_mem ℓ hD₀p hσ]; simp
      · rw [hval, signChar_of_not_mem ℓ hD₀p hσ]; simp
  refine ⟨ρh, hch, fun σ => ?_, fun D hD hne σ => ?_⟩
  · rw [hon σ σ.2]
    exact congrArg (fun x : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ) => Matrix.trace (x : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (hext σ)
  · by_cases h₀ : (σ : Gℚ) ∈ galE D₀
    · rw [hon σ h₀]; exact htwo D hD σ h₀ σ.2
    · rw [hoff σ h₀, hall D hD hne σ h₀]

/-- **The quadratic descent for a strongly irreducible system.** If `a` is strongly irreducible over some `ℚ(√-D₀)` at
`ℓ`, and has a representation at `ℓ` over every `ℚ(√-D)`, it is the Frobenius traces of a continuous representation of
`Gal(ℚ̄/ℚ)` at `ℓ`, at every prime `p ∉ {2, ℓ}`. -/
theorem hasGaloisRep_of_stronglyIrreducible {n ℓ : ℕ} [hℓ : Fact ℓ.Prime] {a : ℕ → ℚ}
    (hirr : StronglyIrreducibleAt ℓ n a) : DescendsAt n ℓ a := by
  intro h
  obtain ⟨D₀, hD₀, ρ₀, hc₀, htr₀, hspan⟩ := hirr
  have hrep : ∀ D, Squarefree D → ∃ ρ : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
      Continuous (fun σ => (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
      ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ → ∀ σ : galE D, IsFrobeniusAt σ p →
        Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p) :=
    fun D hD => exists_rep_of_overAt (h D hD (Nat.pos_of_ne_zero hD.ne_zero))
  choose ρ hc htr using hrep
  obtain ⟨ρh, hch, h₀, hD⟩ := exists_glue a hD₀ ρ₀ hc₀ htr₀ hspan ρ hc htr
  obtain ⟨ρ', hρ'⟩ := exists_glTransport (i₂ := instDecidableEqFin n) ρh
  refine ⟨ℓ, hℓ, ρ', {2, ℓ}, ?_, fun p hp hpS σ hσ => ?_⟩
  · rw [funext hρ']; exact hch
  · rw [hρ']
    have hp2 : p ≠ 2 := fun e => hpS (by simp [e])
    have hpℓ : p ≠ ℓ := fun e => hpS (by simp [e])
    obtain ⟨D, hDsq, hpd, hσD⟩ := exists_galE_of_frob hp hp2 hpℓ hℓ.out hσ
    by_cases hDD : D = D₀
    · subst hDD
      exact (h₀ ⟨σ, hσD⟩).trans (htr₀ p hp hpd ⟨σ, hσD⟩ hσ)
    · exact (hD D hDsq hDD ⟨σ, hσD⟩).trans (htr D hDsq p hp hpd ⟨σ, hσD⟩ hσ)

/-- In rank at most one every representation is strongly irreducible: its image contains `1`, which spans the matrices. -/
theorem stronglyIrreducible_of_le_one {n ℓ : ℕ} [Fact ℓ.Prime] (hn : n ≤ 1) {a : ℕ → ℚ}
    (h : HasGaloisRepOverAt ℓ 1 n a) : StronglyIrreducibleAt ℓ n a := by
  obtain ⟨ρ₀, hc₀, htr₀⟩ := exists_rep_of_overAt h
  refine ⟨1, squarefree_one, ρ₀, hc₀, htr₀, fun D _ => eq_top_iff.2 fun M _ => ?_⟩
  have h1 : (1 : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) ∈ Submodule.span (PadicAlgCl ℓ)
      (Set.range fun κ : (galE D).subgroupOf (galE 1) => (ρ₀ (κ : galE 1) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) :=
    Submodule.subset_span ⟨1, by simp⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · rw [Subsingleton.elim M 0]; exact Submodule.zero_mem _
  · have hM : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ)) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hM]; exact Submodule.smul_mem _ _ h1

/-- **The quadratic descent in rank 1**, with no further hypothesis: `QuadraticDescent 1 ℓ`. -/
theorem quadraticDescent_one (ℓ : ℕ) [Fact ℓ.Prime] : QuadraticDescent 1 ℓ := fun _ h =>
  hasGaloisRep_of_stronglyIrreducible (stronglyIrreducible_of_le_one le_rfl (h 1 squarefree_one one_pos)) h

/-- **The quadratic descent in rank 0**: `QuadraticDescent 0 ℓ`. -/
theorem quadraticDescent_zero (ℓ : ℕ) [Fact ℓ.Prime] : QuadraticDescent 0 ℓ := fun _ h =>
  hasGaloisRep_of_stronglyIrreducible (stronglyIrreducible_of_le_one (Nat.zero_le 1) (h 1 squarefree_one one_pos)) h

/-- **What `QuadraticDescent` still needs.** It holds as soon as it holds for the systems that are not strongly
irreducible over any `ℚ(√-D₀)`. -/
theorem quadraticDescent_of_reducible {n ℓ : ℕ} [Fact ℓ.Prime]
    (hred : ∀ a, ¬ StronglyIrreducibleAt ℓ n a → DescendsAt n ℓ a) : QuadraticDescent n ℓ := fun a => by
  by_cases h : StronglyIrreducibleAt ℓ n a
  · exact hasGaloisRep_of_stronglyIrreducible h
  · exact hred a h

end Descent

end RH.FamilyNodes
