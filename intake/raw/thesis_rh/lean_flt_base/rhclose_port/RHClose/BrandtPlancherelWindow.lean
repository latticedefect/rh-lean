import RHClose.BrandtSquarefreeWindow

/-!
# BrandtPlancherelWindow -- the Plancherel basis is mass-orthogonal everywhere

`BrandtSquarefreeWindow` locates the mass interference of the Brandt trace form: it sits on
pairs whose product is a square, so on squarefree teeth there is none, and the whole registered
cross excess `X_f` is a prime-power effect.  Dropping the prime powers is not a fix — they carry
their share of the Pólya prime energy.  The ledger's structural fix keeps them and changes the
basis:

`V_a = T_{q^a} − T_{q^{a−2}}`   (`BrandtMassInner.massInner_plancherel_orthogonal`).

This file proves that basis is orthogonal for the mass form ACROSS THE WHOLE INDEX SET, not only
within one prime:

* same prime, `a ≠ b`: for `|a − b| ≥ 2` by the proved Plancherel orthogonality, and for
  `|a − b| = 1` because the parity condition of `massInner_primePow` fails outright;
* different primes `q ≠ r`: `massInner (q^a) (r^b) = 1` when `a` and `b` are both even and `0`
  otherwise (the gcd is `1`, so the single summand is the square indicator), and the four-term
  `V`-combination `1 − 1 − 1 + 1` cancels;
* the diagonal is `⟨V_a, V_a⟩ = q^{a−1} + q^a` (`massInner_plancherel_norm`).

So a window written on the `V`-basis has a DIAGONAL mass Gram: no mass cross excess at any pair of
teeth, with every prime power still present.

NOT proved here: any statement about the class-number remainder, which is the horizon question, or
that a `V`-basis window reproduces the Pólya packing on its diagonal.
-/

namespace RHClose.BrandtPlancherelWindow

open scoped BigOperators
open RHClose.BrandtMassInner
open RHClose.BrandtSquarefreeWindow

noncomputable section

/-! ## Two prime powers at different primes -/

/-- At distinct primes the mass form is the square indicator: `gcd (q^a) (r^b) = 1`, so the only
summand is `d = 1`, present exactly when `q^a r^b` is a square, i.e. when both exponents are
even. -/
theorem massInner_primePow_distinct {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (a b : ℕ) :
    massInner (q ^ a) (r ^ b) = if a % 2 = 0 ∧ b % 2 = 0 then 1 else 0 := by
  have hcop : Nat.Coprime (q ^ a) (r ^ b) :=
    Nat.Coprime.pow a b ((Nat.coprime_primes hq hr).mpr hqr)
  have hgcd : Nat.gcd (q ^ a) (r ^ b) = 1 := hcop
  have hsquare : IsSquare (q ^ a * r ^ b) ↔ (a % 2 = 0 ∧ b % 2 = 0) := by
    constructor
    · rintro ⟨k, hk⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        have hz : q ^ a * r ^ b = 0 := by simpa using hk
        rcases mul_eq_zero.mp hz with h | h
        · exact pow_ne_zero a hq.ne_zero h
        · exact pow_ne_zero b hr.ne_zero h
      have hqa : (q ^ a * r ^ b).factorization q = a := by
        rw [Nat.factorization_mul (pow_ne_zero a hq.ne_zero) (pow_ne_zero b hr.ne_zero),
          Finsupp.add_apply, hq.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd
            (fun h => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h))), add_zero]
      have hrb : (q ^ a * r ^ b).factorization r = b := by
        rw [Nat.factorization_mul (pow_ne_zero a hq.ne_zero) (pow_ne_zero b hr.ne_zero),
          Finsupp.add_apply, hr.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd
            (fun h => hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)).symm),
          zero_add]
      have hdouble : ∀ P : ℕ, (q ^ a * r ^ b).factorization P =
          k.factorization P + k.factorization P := by
        intro P
        rw [hk, Nat.factorization_mul hk0 hk0, Finsupp.add_apply]
      constructor
      · have := hdouble q; omega
      · have := hdouble r; omega
    · rintro ⟨ha, hb⟩
      obtain ⟨s, rfl⟩ : ∃ s, a = 2 * s := ⟨a / 2, by omega⟩
      obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t := ⟨b / 2, by omega⟩
      refine ⟨q ^ s * r ^ t, ?_⟩
      rw [pow_mul, pow_mul]
      ring
  unfold massInner
  rw [hgcd, Nat.divisors_one, Finset.sum_singleton, one_pow, Nat.div_one]
  by_cases h : a % 2 = 0 ∧ b % 2 = 0
  · rw [if_pos (hsquare.mpr h), if_pos h]
  · rw [if_neg (fun hc => h (hsquare.mp hc)), if_neg h]

/-! ## The Plancherel combination -/

/-- The mass inner product of the Plancherel elements
`V_a = T_{q^a} − T_{q^{a−2}}` and `W_b = T_{s^b} − T_{s^{b−2}}`, written out. -/
def massInnerV (q s : ℕ) (a b : ℕ) : ℤ :=
  (massInner (q ^ a) (s ^ b) : ℤ) - massInner (q ^ a) (s ^ (b - 2)) -
    massInner (q ^ (a - 2)) (s ^ b) + massInner (q ^ (a - 2)) (s ^ (b - 2))

/-- `massInner` is symmetric: the gcd and the product it is built from are both symmetric. -/
private theorem massInner_comm (m n : ℕ) : massInner m n = massInner n m := by
  unfold massInner
  rw [Nat.gcd_comm, mul_comm]

/-- **Same prime, distinct exponents: orthogonal.**  For `|a − b| ≥ 2` the proved Plancherel
orthogonality cancels the columns pairwise; for `|a − b| = 1` every term vanishes on parity. -/
theorem massInnerV_eq_zero_of_ne {q : ℕ} (hq : q.Prime) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a ≠ b) : massInnerV q q a b = 0 := by
  unfold massInnerV
  rcases lt_or_gt_of_ne hab with h | h
  · -- `a < b`: the two `b`-columns agree on both rows once `b ≥ a + 2`, and on parity otherwise
    rcases Nat.lt_or_ge a (b - 1) with hgap | hnear
    · have h1 : massInner (q ^ b) (q ^ a) = massInner (q ^ (b - 2)) (q ^ a) :=
        massInner_plancherel_orthogonal hq (by omega)
      have h2 : massInner (q ^ b) (q ^ (a - 2)) = massInner (q ^ (b - 2)) (q ^ (a - 2)) :=
        massInner_plancherel_orthogonal hq (by omega)
      have e1 : massInner (q ^ a) (q ^ b) = massInner (q ^ a) (q ^ (b - 2)) := by
        rw [massInner_comm (q ^ a) (q ^ b), h1, massInner_comm (q ^ (b - 2)) (q ^ a)]
      have e2 : massInner (q ^ (a - 2)) (q ^ b) = massInner (q ^ (a - 2)) (q ^ (b - 2)) := by
        rw [massInner_comm (q ^ (a - 2)) (q ^ b), h2, massInner_comm (q ^ (b - 2)) (q ^ (a - 2))]
      rw [e1, e2]; ring
    · -- `b = a + 1`: opposite parities, so all four terms vanish
      have hb1 : b = a + 1 := by omega
      subst hb1
      rw [massInner_primePow hq, massInner_primePow hq, massInner_primePow hq,
        massInner_primePow hq]
      have h1 : ¬ (a % 2 = (a + 1) % 2) := by omega
      have h2 : ¬ (a % 2 = (a + 1 - 2) % 2) := by omega
      have h3 : ¬ ((a - 2) % 2 = (a + 1) % 2) := by omega
      have h4 : ¬ ((a - 2) % 2 = (a + 1 - 2) % 2) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      simp
  · -- `b < a`: symmetric
    rcases Nat.lt_or_ge b (a - 1) with hgap | hnear
    · have h1 : massInner (q ^ a) (q ^ b) = massInner (q ^ (a - 2)) (q ^ b) :=
        massInner_plancherel_orthogonal hq (by omega)
      have h2 : massInner (q ^ a) (q ^ (b - 2)) = massInner (q ^ (a - 2)) (q ^ (b - 2)) :=
        massInner_plancherel_orthogonal hq (by omega)
      rw [h1, h2]; ring
    · have ha1 : a = b + 1 := by omega
      subst ha1
      rw [massInner_primePow hq, massInner_primePow hq, massInner_primePow hq,
        massInner_primePow hq]
      have h1 : ¬ ((b + 1) % 2 = b % 2) := by omega
      have h2 : ¬ ((b + 1) % 2 = (b - 2) % 2) := by omega
      have h3 : ¬ ((b + 1 - 2) % 2 = b % 2) := by omega
      have h4 : ¬ ((b + 1 - 2) % 2 = (b - 2) % 2) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      simp

/-- **Different primes: orthogonal.**  Each of the four terms is the same square indicator, and
`1 − 1 − 1 + 1 = 0`; when an exponent is odd all four vanish. -/
theorem massInnerV_eq_zero_of_primes_ne {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : massInnerV q r a b = 0 := by
  unfold massInnerV
  rw [massInner_primePow_distinct hq hr hqr, massInner_primePow_distinct hq hr hqr,
    massInner_primePow_distinct hq hr hqr, massInner_primePow_distinct hq hr hqr]
  have hpa : (a - 2) % 2 = a % 2 := by omega
  have hpb : (b - 2) % 2 = b % 2 := by omega
  by_cases h1 : a % 2 = 0
  · by_cases h2 : b % 2 = 0
    · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, by omega⟩, if_pos ⟨by omega, h2⟩,
        if_pos ⟨by omega, by omega⟩]
      ring
    · rw [if_neg (fun hc => h2 hc.2), if_neg (fun hc => h2 (by omega)),
        if_neg (fun hc => h2 hc.2), if_neg (fun hc => h2 (by omega))]
      ring
  · rw [if_neg (fun hc => h1 hc.1), if_neg (fun hc => h1 hc.1),
      if_neg (fun hc => h1 (by omega)), if_neg (fun hc => h1 (by omega))]
    ring

/-- **The Plancherel diagonal**, restated on `massInnerV`: `⟨V_a, V_a⟩ = q^{a−1} + q^a`. -/
theorem massInnerV_self {q : ℕ} (hq : q.Prime) {a : ℕ} (ha : 2 ≤ a) :
    massInnerV q q a a = (q : ℤ) ^ (a - 1) + (q : ℤ) ^ a := by
  unfold massInnerV
  have hsymm : massInner (q ^ (a - 2)) (q ^ a) = massInner (q ^ a) (q ^ (a - 2)) := by
    rw [massInner_primePow hq, massInner_primePow hq]
    have hmin : min (a - 2) a = min a (a - 2) := by omega
    have hpar : ((a - 2) % 2 = a % 2) ↔ (a % 2 = (a - 2) % 2) := by omega
    by_cases h : a % 2 = (a - 2) % 2
    · rw [if_pos (by omega), if_pos h, hmin]
    · rw [if_neg (by omega), if_neg h]
  rw [hsymm]
  have hnorm := massInner_plancherel_norm hq ha
  push_cast at hnorm ⊢
  linarith [hnorm]

#print axioms massInner_primePow_distinct
#print axioms massInnerV_eq_zero_of_ne
#print axioms massInnerV_eq_zero_of_primes_ne
#print axioms massInnerV_self

end

end RHClose.BrandtPlancherelWindow
