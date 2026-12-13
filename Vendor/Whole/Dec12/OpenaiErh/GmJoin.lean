import Vendor.Whole.Dec12.OpenaiErh.AlpoLevel
import Vendor.Whole.Dec12.OpenaiErh.LevelJoin

/-!
# The join with Alpöge's exact count: `Gm` at `Level.cyc ψ` in OpenAI's Frobenius count

`AlpoLevel.lean` carries Alpöge's `Level.cyc ψ` and its `Gm` (`Gz` plus `(3·ord + 1)⁻¹` times the real part of the `gChiL` of
the level's nontrivial primitive characters), as the record's text. `LevelJoin.lean` proves that OpenAI's split-class
Frobenius count at the level of `χ = ψ.χ` (`levelMass`, Riesz weight, primes `≤ y` prime to `N`) is
`(ord χ)⁻¹ Σ_{φ ∈ ⟨χ⟩} primeRiesz φ y`. Here the two are put into one equation (`gm_cyc_eq`):

`Gm y = Gz y + (3·ord + 1)⁻¹ · Re( ord · Count − primeRiesz 1 y + Σ_{χ' ∈ ⟨χ⟩, χ' ≠ 1} (powerPart χ' + boundary χ' + y·L′/L(1, χ'*)) )`

with `Count` OpenAI's count, `powerPart` the higher prime powers, `boundary` the terms at `n` not prime to `N` where the
primitive `χ'*` inducing `χ'` need not vanish, and `L′/L(1, χ'*)` the main term of `gChiL`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIERH.Join

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes RH.AlpoSkeleton

variable (N : ℕ) [NeZero N]

/-- The higher prime powers of the twisted Riesz sum: `Σ_{n≤y, n not prime} Λ(n) χ(n) (y/n − 1)⁺`. -/
def powerPart (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod N) * ((max (y / n - 1) 0 : ℝ) : ℂ)

/-- The terms at `n` not prime to `N` of the primitive character `χ'*` inducing `χ'`:
`Σ_{n≤y, (n,N) > 1} Λ(n) χ'*(n) (y/n − 1)⁺`. -/
def boundary (χ' : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ Nat.Coprime n N),
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (PChar.of χ').χ (n : ZMod (PChar.of χ').N) *
      ((max (y / n - 1) 0 : ℝ) : ℂ)

/-- OpenAI's split-class Frobenius count at the level of `χ`, with the Riesz weight, over the primes `p ≤ y` prime to
`N` (`levelRiesz_eq_zpowers`). -/
def levelCount (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  ∑ p ∈ rieszPrimes N y, ((levelMass N χ 1 p : ℝ) : ℂ) * rieszWeight y p

/-- At `n` prime to `N`, the primitive character inducing `χ'` takes the value `χ'(n)`. -/
theorem pchar_of_apply_coprime (χ' : DirichletCharacter ℂ N) (n : ℕ) (hn : Nat.Coprime n N) :
    (PChar.of χ').χ (n : ZMod (PChar.of χ').N) = χ' (n : ZMod N) := by
  have hc : IsCoprime (n : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.2 hn
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ'.primitiveCharacter χ'.conductor_dvd_level hc
  rw [χ'.changeLevel_primitiveCharacter, Int.cast_natCast, Int.cast_natCast] at h
  exact h.symm

/-- Passing to the inducing primitive character is injective on characters mod `N`. -/
theorem pchar_of_injective : Function.Injective (fun χ' : DirichletCharacter ℂ N => PChar.of χ') := by
  intro χ₁ χ₂ h
  have hval : ∀ n : ℕ, (PChar.of χ₁).val n = (PChar.of χ₂).val n := fun n =>
    congrArg (fun φ : PChar => φ.val n) h
  refine MulChar.ext fun a => ?_
  have hcop : Nat.Coprime (a : ZMod N).val N := ZMod.val_coe_unit_coprime a
  have ha : (((a : ZMod N).val : ℕ) : ZMod N) = (a : ZMod N) := ZMod.natCast_zmod_val _
  have h1 := pchar_of_apply_coprime N χ₁ _ hcop
  have h2 := pchar_of_apply_coprime N χ₂ _ hcop
  rw [ha] at h1 h2
  rw [← h1, ← h2]
  exact hval _

open scoped Classical in
/-- The nontrivial characters of Alpöge's cyclic level are the primitive characters inducing the nontrivial members of
`⟨ψ.χ⟩`, each once. -/
theorem sum_Nt_cyc (ψ : PChar) (f : PChar → ℂ) :
    ∑ φ ∈ (Level.cyc ψ).Nt, f φ =
      ∑ χ' ∈ Finset.univ.filter (fun χ' : DirichletCharacter ℂ ψ.N => χ' ∈ Subgroup.zpowers ψ.χ ∧ χ' ≠ 1),
        f (PChar.of χ') := by
  have hNt : (Level.cyc ψ).Nt =
      (Finset.univ.filter (fun χ' : DirichletCharacter ℂ ψ.N => χ' ∈ Subgroup.zpowers ψ.χ ∧ χ' ≠ 1)).image
        PChar.of := by
    ext φ
    simp only [Level.Nt, Level.cyc, Level.ofSub, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, χ', hχ', rfl⟩
      exact ⟨χ', ⟨hχ', fun h1 => hne (h1 ▸ PChar.of_one ψ.N)⟩, rfl⟩
    · rintro ⟨χ', ⟨hχ', h1⟩, rfl⟩
      exact ⟨fun h => h1 (pchar_of_injective ψ.N (h.trans (PChar.of_one ψ.N).symm)), χ', hχ', rfl⟩
  rw [hNt, Finset.sum_image]
  intro a _ b _ h
  exact pchar_of_injective ψ.N h

/-- The order of Alpöge's cyclic level is the order of `ψ.χ`. -/
theorem cyc_o (ψ : PChar) : (Level.cyc ψ).o = orderOf ψ.χ := by
  show Nat.card (Subgroup.zpowers ψ.χ) = orderOf ψ.χ
  exact Nat.card_zpowers ψ.χ

/-- Alpöge's twisted Riesz sum of the primitive character inducing `χ'` is the twisted Riesz sum of `χ'` mod `N` plus the
terms at `n` not prime to `N`. -/
theorem sumLamChi_of (χ' : DirichletCharacter ℂ N) (y : ℝ) :
    RH.AlpoSkeleton.sumLamChi (PChar.of χ').χ y = RH.OpenAIERH.Join.sumLamChi N χ' y + boundary N χ' y := by
  unfold RH.AlpoSkeleton.sumLamChi RH.OpenAIERH.Join.sumLamChi boundary
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊y⌋₊) (fun n => Nat.Coprime n N)]
  congr 1
  refine (Finset.sum_congr rfl fun n hn => ?_).trans (Finset.sum_filter_of_ne fun n _ hne => ?_)
  · rw [pchar_of_apply_coprime N χ' n (Finset.mem_filter.1 hn).2]
  · by_contra hc
    apply hne
    have hu : ¬ IsUnit (n : ZMod N) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit χ' hu, mul_zero, zero_mul]

open scoped Classical in
/-- **Alpöge's exact count in OpenAI's.** At the cyclic level of a primitive `ψ` of conductor `N`, with `o = ord ψ.χ`:
`Gm y = Gz y + (3o + 1)⁻¹ · Re(o · Count − primeRiesz 1 y + Σ_{χ' ∈ ⟨ψ.χ⟩, χ' ≠ 1} (powerPart χ' + boundary χ' +
y·L′/L(1, χ'*)))`, where `Count` is OpenAI's split-class Frobenius count at the level. On the proof path: Alpöge's window
bound on `Gm` and OpenAI's prime excess are inequalities on the same count, up to the named terms. -/
theorem gm_cyc_eq (ψ : PChar) (y : ℝ) :
    (Level.cyc ψ).Gm y =
      RH.GzDoor.Gz y + (3 * (orderOf ψ.χ : ℝ) + 1)⁻¹ *
        ((orderOf ψ.χ : ℂ) * levelCount ψ.N ψ.χ y - primeRiesz ψ.N 1 y +
          ∑ χ' ∈ Finset.univ.filter (fun χ' : DirichletCharacter ℂ ψ.N => χ' ∈ Subgroup.zpowers ψ.χ ∧ χ' ≠ 1),
            (powerPart ψ.N χ' y + boundary ψ.N χ' y + (y : ℂ) * logDerivativeAtOne (PChar.of χ').χ)).re := by
  have hGm : (Level.cyc ψ).Gm y = RH.GzDoor.Gz y +
      (3 * (orderOf ψ.χ : ℝ) + 1)⁻¹ * ∑ φ ∈ (Level.cyc ψ).Nt, (gChiL φ.χ y).re := by
    unfold Level.Gm
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Level.wt_cyc, cyc_o]
  rw [hGm, ← Complex.re_sum, sum_Nt_cyc ψ (fun φ => gChiL φ.χ y)]
  congr 3
  set F := Finset.univ.filter (fun χ' : DirichletCharacter ℂ ψ.N => χ' ∈ Subgroup.zpowers ψ.χ ∧ χ' ≠ 1) with hF
  have hterm : ∀ χ' ∈ F, gChiL (PChar.of χ').χ y = primeRiesz ψ.N χ' y +
      (powerPart ψ.N χ' y + boundary ψ.N χ' y + (y : ℂ) * logDerivativeAtOne (PChar.of χ').χ) := by
    intro χ' hχ'
    have h1 : χ' ≠ 1 := (Finset.mem_filter.1 hχ').2.2
    have h2 : PChar.of χ' ≠ PChar.one := fun h =>
      h1 (pchar_of_injective ψ.N (h.trans (PChar.of_one ψ.N).symm))
    unfold gChiL
    rw [if_neg (PChar.chi_ne_one h2), sumLamChi_of, sumLamChi_eq_prime_add, powerPart]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hcount : (orderOf ψ.χ : ℂ) * levelCount ψ.N ψ.χ y =
      primeRiesz ψ.N 1 y + ∑ χ' ∈ F, primeRiesz ψ.N χ' y := by
    have hpos : (orderOf ψ.χ : ℂ) ≠ 0 := by exact_mod_cast (orderOf_pos ψ.χ).ne'
    rw [levelCount, levelRiesz_eq_zpowers, mul_inv_cancel_left₀ hpos]
    have hE : F = (Finset.univ.filter (fun φ : DirichletCharacter ℂ ψ.N => φ ∈ Subgroup.zpowers ψ.χ)).erase 1 := by
      ext φ
      simp only [hF, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    rw [hE]
    exact (Finset.add_sum_erase _ (fun φ => primeRiesz ψ.N φ y)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Subgroup.one_mem _⟩)).symm
  rw [hcount]
  ring

end RH.OpenAIERH.Join
