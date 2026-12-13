import CountJoin
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIERH.Join

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable (N : ℕ) [NeZero N]


theorem bandWeight_eq_charSums (B : Band) (t : ℝ) (hcop : ∀ p ∈ B.primes t, Nat.Coprime p N) (a : (ZMod N)ˣ) :
    ((B.weight t (primeWeight (galPow N a)) : ℝ) : ℂ) =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
        χ (a : ZMod N)⁻¹ * ∑ p ∈ B.primes t, χ (p.val : ZMod N) * ((dLog p : ℝ) : ℂ) := by
  unfold Band.weight
  rw [Complex.ofReal_sum]
  exact primeWeight_eq_charSums N (B.primes t) hcop a

theorem excess_iff_charSums {q : ℕ} {P : ScaleParams} (s : Scale q P) (a : (ZMod N)ˣ)
    (hcop : ∀ t ∈ s.H.carrier, ∀ p ∈ s.core.primes (t / Xval s.b s.m), Nat.Coprime p N) :
    s.Excess (galPow N a)⁻¹ ↔ ∀ t ∈ s.H.carrier,
      Real.log q / N.totient + (s.b : ℝ) / s.m ≤
        ((N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
          χ (a : ZMod N)⁻¹ * ∑ p ∈ s.core.primes (t / Xval s.b s.m), χ (p.val : ZMod N) * ((dLog p : ℝ) : ℂ)).re := by
  have hd : Module.finrank ℚ (Kc N) = N.totient := IsCyclotomicExtension.Rat.finrank N (Kc N)
  unfold Scale.Excess BandExcess
  rw [inv_inv, hd]
  refine forall₂_congr fun t ht => ?_
  rw [← bandWeight_eq_charSums N s.core _ (hcop t ht) a, Complex.ofReal_re]

theorem bandPrimes_coprime_of_large {q : ℕ} {P : ScaleParams} (s : Scale q P)
    (hN : (N : ℝ) * (s.b : ℝ) ^ 2 < Xval s.b s.m) :
    ∀ t ∈ s.H.carrier, ∀ p ∈ s.core.primes (t / Xval s.b s.m), Nat.Coprime p N := by
  intro t ht p hp
  have hX : 0 < Xval s.b s.m := s.X_pos
  have hb : (0 : ℝ) < s.b := by exact_mod_cast s.b_pos
  have htb : t ≤ s.b := (s.regH.subset ht).2
  have hlow : 1 / (s.b : ℝ) ≤ t / Xval s.b s.m * p.val :=
    (s.regL.subset (s.regL.core_subset (s.core.mem_primes.1 hp))).1
  have hp0 : (0 : ℝ) ≤ p.val := Nat.cast_nonneg _
  have e : Xval s.b s.m ≤ t * p.val * s.b := by
    have h := mul_le_mul_of_nonneg_right hlow hb.le
    rw [one_div, inv_mul_cancel₀ hb.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div hX] at h
    exact h
  have e2 : t * p.val * s.b ≤ p.val * (s.b : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right htb (mul_nonneg hp0 hb.le)
    nlinarith
  have hlt : (N : ℝ) < p.val := by
    have : (N : ℝ) * (s.b : ℝ) ^ 2 < p.val * (s.b : ℝ) ^ 2 := hN.trans_le (e.trans e2)
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hltN : N < p.val := by exact_mod_cast hlt
  refine (Nat.Prime.coprime_iff_not_dvd p.prop).2 fun hdvd => ?_
  exact absurd (Nat.le_of_dvd (NeZero.pos N) hdvd) (not_le.2 hltN)

end RH.OpenAIERH.Join

#print axioms RH.OpenAIERH.Join.bandWeight_eq_charSums
#print axioms RH.OpenAIERH.Join.excess_iff_charSums
#print axioms RH.OpenAIERH.Join.bandPrimes_coprime_of_large
