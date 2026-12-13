import CountJoin
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess

/-!
# The door from OpenAI's prime excess to Dirichlet character sums

OpenAI's prime excess (`Primes/Excess.lean`, ported unchanged) at a regular scale `s` and Galois element `h` is
`BandExcess s.b s.m q s.H s.core d (primeWeight h⁻¹)`. For every dilation `t ∈ H`, the band weight
`Σ_{p ∈ core.primes (t / X)} primeWeight h⁻¹ p` is at least `log q / d + b / m`, with `d = [K : ℚ]`.

On `K = ℚ(ζ_N)` with `h⁻¹ = σ_a`, `CountJoin.primeWeight_eq_charSums` rewrites each band weight in Dirichlet characters
mod `N`, provided no prime dividing `N` lies in the band:

- `bandWeight_eq_charSums`: the band weight of `σ_a` is `φ(N)⁻¹ Σ_χ χ(a)⁻¹ Σ_{p in the band} χ(p) dLog p`.
- `excess_iff_charSums`: `s.Excess σ_a⁻¹` holds iff for every `t ∈ H` that character sum is at least `log q / φ(N) + b / m`.
- `bandPrimes_coprime_of_large`: once `N b² < X`, every prime in every band of the scale is prime to `N`.
- `excess_iff_charSums_of_large`: the iff with that hypothesis in place of the coprimality.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIERH.Join

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable (N : ℕ) [NeZero N]

/-- **The band weight in Dirichlet characters.** If every prime of the band `B` at scale `t` is prime to `N`, the band weight
of `σ_a` on `ℚ(ζ_N)` is `φ(N)⁻¹ Σ_χ χ(a)⁻¹ Σ_{p ∈ B.primes t} χ(p) dLog p`. -/
theorem bandWeight_eq_charSums (B : Band) (t : ℝ) (hcop : ∀ p ∈ B.primes t, Nat.Coprime p N) (a : (ZMod N)ˣ) :
    ((B.weight t (primeWeight (galPow N a)) : ℝ) : ℂ) =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
        χ (a : ZMod N)⁻¹ * ∑ p ∈ B.primes t, χ (p.val : ZMod N) * ((dLog p : ℝ) : ℂ) := by
  unfold Band.weight
  rw [Complex.ofReal_sum]
  exact primeWeight_eq_charSums N (B.primes t) hcop a

/-- **The prime excess in Dirichlet characters.** At a regular scale `s` whose bands contain only primes prime to `N`,
OpenAI's excess for `σ_a⁻¹` on `ℚ(ζ_N)` holds iff, for every `t ∈ H`, the real part of
`φ(N)⁻¹ Σ_χ χ(a)⁻¹ Σ_{p ∈ core.primes (t / X)} χ(p) dLog p` is at least `log q / φ(N) + b / m`. -/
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

/-- **At large scales the bands avoid the primes dividing `N`.** If `N b² < X`, every prime `p` with `(t / X) p` in the core,
for `t ∈ H`, is prime to `N`: the core and `H` lie in `[1/b, b]`, so `p ≥ X / b² > N`. -/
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

/-- **The door at large scales.** If `N b² < X`, OpenAI's excess for `σ_a⁻¹` on `ℚ(ζ_N)` is the character-sum inequality
of `excess_iff_charSums` at every `t ∈ H`. -/
theorem excess_iff_charSums_of_large {q : ℕ} {P : ScaleParams} (s : Scale q P) (a : (ZMod N)ˣ)
    (hN : (N : ℝ) * (s.b : ℝ) ^ 2 < Xval s.b s.m) :
    s.Excess (galPow N a)⁻¹ ↔ ∀ t ∈ s.H.carrier,
      Real.log q / N.totient + (s.b : ℝ) / s.m ≤
        ((N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
          χ (a : ZMod N)⁻¹ * ∑ p ∈ s.core.primes (t / Xval s.b s.m), χ (p.val : ZMod N) * ((dLog p : ℝ) : ℂ)).re :=
  excess_iff_charSums N s a (bandPrimes_coprime_of_large N s hN)

end RH.OpenAIERH.Join

#print axioms RH.OpenAIERH.Join.bandWeight_eq_charSums
#print axioms RH.OpenAIERH.Join.excess_iff_charSums
#print axioms RH.OpenAIERH.Join.bandPrimes_coprime_of_large
#print axioms RH.OpenAIERH.Join.excess_iff_charSums_of_large
