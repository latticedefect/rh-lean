import RHClose.BrandtMassLink

/-!
# BrandtSquarefreeWindow -- which teeth can interfere in the mass form

`BrandtMassLink.waveTraceProduct_eq_massInner_add_class` splits every Brandt trace
product into `(p−1)/12 · massInner m n` plus class-number terms bounded independently
of the level.  The mass part is the one that survives the level limit, so the
off-diagonal interference of a window is governed by `massInner m n` for `m ≠ n`.

This file pins that support exactly.  Every summand of

`massInner m n = ∑_{d ∣ gcd(m,n)} [m·n/d² square] · d`

carries `d ∣ m` and `d ∣ n`, hence `d² ∣ m·n`, so the indicator forces `m·n` itself to
be a square.  Therefore:

* `massInner m n = 0` whenever `m·n` is not a square;
* distinct primes are mass-orthogonal;
* distinct squarefree teeth are mass-orthogonal (a square product of squarefree numbers
  forces equality);
* on squarefree teeth `m ≠ n`, `tr(T_m T_n)` is purely the class-number sum, with no
  mass term at all.

Consequence for the lattice window: the mass cross excess registered in `PROOF-PATH`
(`X_f`, the positive interference of `T_{q^a}` with `T_{q^b}`, `a ≡ b mod 2`) lives
entirely on the non-squarefree teeth — the prime POWERS.  The ledger's structural fix
was the Plancherel basis `V_a = T_{q^a} − T_{q^{a−2}}`
(`BrandtMassInner.massInner_plancherel_orthogonal`); restricting the window's support to
squarefree teeth is the same orthogonality, read on the support instead of on the basis.

NOT proved here: that the class-number remainder vanishes in the level limit, which is
the horizon question, and nothing below touches it.
-/

namespace RHClose.BrandtSquarefreeWindow

open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.BrandtEichlerTrace
open RHClose.BrandtMassInner
open RHClose.BrandtMassLink

noncomputable section

/-- A divisor of both arguments squares into a divisor of the product. -/
theorem sq_dvd_mul_of_dvd_gcd {m n d : ℕ} (hd : d ∣ Nat.gcd m n) : d ^ 2 ∣ m * n := by
  have hdm : d ∣ m := hd.trans (Nat.gcd_dvd_left m n)
  have hdn : d ∣ n := hd.trans (Nat.gcd_dvd_right m n)
  rw [sq]
  exact Nat.mul_dvd_mul hdm hdn

/-- If the quotient by `d²` is a square, so is the product. -/
theorem isSquare_mul_of_isSquare_div {m n d : ℕ} (hd : d ∣ Nat.gcd m n)
    (h : IsSquare (m * n / d ^ 2)) : IsSquare (m * n) := by
  obtain ⟨k, hk⟩ := h
  have hdvd : d ^ 2 ∣ m * n := sq_dvd_mul_of_dvd_gcd hd
  refine ⟨d * k, ?_⟩
  have hmul : m * n = d ^ 2 * (m * n / d ^ 2) := (Nat.mul_div_cancel' hdvd).symm
  rw [hmul, hk]
  ring

/-- **The mass form is carried by square products.**  If `m · n` is not a perfect square
then no pair of teeth `m`, `n` interferes in the mass form. -/
theorem massInner_eq_zero_of_not_isSquare {m n : ℕ} (h : ¬ IsSquare (m * n)) :
    massInner m n = 0 := by
  unfold massInner
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdvd : d ∣ Nat.gcd m n := (Nat.mem_divisors.mp hd).1
  by_cases hsq : IsSquare (m * n / d ^ 2)
  · exact absurd (isSquare_mul_of_isSquare_div hdvd hsq) h
  · rw [if_neg hsq]

/-- **Distinct primes are mass-orthogonal.** -/
theorem massInner_eq_zero_of_primes {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    massInner q r = 0 := by
  refine massInner_eq_zero_of_not_isSquare ?_
  rintro ⟨k, hk⟩
  -- the `q`-adic valuation of `q * r` is `1`, which is odd, while a square has even valuation
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    rcases hk with h | h
    · exact hq.ne_zero h
    · exact hr.ne_zero h
  have hqr : ¬ q ∣ r := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)
  have hfac : (q * r).factorization q = 1 := by
    rw [Nat.factorization_mul hq.ne_zero hr.ne_zero, Finsupp.add_apply,
      hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqr]
  have heven : (q * r).factorization q = k.factorization q + k.factorization q := by
    rw [hk, Nat.factorization_mul hk0 hk0, Finsupp.add_apply]
  omega

/-- **Distinct squarefree teeth are mass-orthogonal.**  A square product of two squarefree
numbers forces them equal. -/
theorem massInner_eq_zero_of_squarefree {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n)
    (hne : m ≠ n) : massInner m n = 0 := by
  refine massInner_eq_zero_of_not_isSquare ?_
  rintro ⟨k, hk⟩
  apply hne
  have hm0 : m ≠ 0 := hm.ne_zero
  have hn0 : n ≠ 0 := hn.ne_zero
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    rcases hk with h | h
    · exact hm0 h
    · exact hn0 h
  -- every prime appears with exponent `≤ 1` in each factor, and the sum is even
  refine Nat.eq_of_factorization_eq hm0 hn0 fun P => ?_
  by_cases hP : P.Prime
  · have hsum : m.factorization P + n.factorization P =
        k.factorization P + k.factorization P := by
      have h1 : (m * n).factorization P = m.factorization P + n.factorization P := by
        rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply]
      have h2 : (m * n).factorization P = k.factorization P + k.factorization P := by
        rw [hk, Nat.factorization_mul hk0 hk0, Finsupp.add_apply]
      omega
    have hm1 : m.factorization P ≤ 1 := (Nat.squarefree_iff_factorization_le_one hm0).mp hm P
    have hn1 : n.factorization P ≤ 1 := (Nat.squarefree_iff_factorization_le_one hn0).mp hn P
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hP, Nat.factorization_eq_zero_of_not_prime _ hP]

/-- **On squarefree teeth the trace product is pure class number.**  For distinct squarefree
`m`, `n` coprime to the level, the whole mass term of `tr(T_m T_n)` vanishes and only the
level-independent class-number sum remains. -/
theorem waveTraceProduct_eq_class_of_squarefree {H p : ℕ} (S : InvolutedHeckeTower H p)
    (hE : EichlerTraceTower S) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmp : Nat.Coprime m p) (hnp : Nat.Coprime n p)
    (hmsq : Squarefree m) (hnsq : Squarefree n) (hne : m ≠ n) :
    waveTraceProduct S m n =
      ∑ d ∈ (Nat.gcd m n).divisors, (d : ℝ) * classTerm p (m * n / d ^ 2) := by
  rw [waveTraceProduct_eq_massInner_add_class S hE hm hn hmp hnp,
    massInner_eq_zero_of_squarefree hmsq hnsq hne]
  simp

#print axioms sq_dvd_mul_of_dvd_gcd
#print axioms isSquare_mul_of_isSquare_div
#print axioms massInner_eq_zero_of_not_isSquare
#print axioms massInner_eq_zero_of_primes
#print axioms massInner_eq_zero_of_squarefree
#print axioms waveTraceProduct_eq_class_of_squarefree

end

end RHClose.BrandtSquarefreeWindow
