import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import Vendor.Whole.Dec14.FreyStitch.LevelTwo
import OAI.NumberTheory.Beal.Main
import OAI.NumberTheory.Beal.FermatLastTheorem

/-!
# Beal's conjecture on the Frey chain and on the absolute shtuka

OpenAI's proof of Beal's conjecture (openai/math @d8a83e95, December 14, 2026, `OAI.NumberTheory.Beal.conjecture`,
ported under `Ports/OpenaiErh`) is used here in two places.

* **The Frey chain, with no hypothesis.** The tree's Frey route ends in
  `RH.FreyStitch.no_freyPackage_of_modularity`, which needs semistable modularity and Mazur–Ribet as hypotheses.
  Beal gives Fermat's Last Theorem over `ℕ` (`OAI.NumberTheory.Beal.fermatLastTheorem`), Mathlib's
  `fermatLastTheoremWith_nat_int_rat_tfae` carries it to `ℤ`, and a Frey package is a solution over `ℤ`
  (`no_freyPackage`, `isEmpty_freyPackage`). The modularity route stays in the tree as a second, conditional road
  to the same conclusion (`two_roads`).
* **The shtuka: Beal closes Szpiro's line.** For the Frey modification `Δℤ ⊆ ℤ` of `A + B = C`
  (`RH.AbsoluteShtuka.freyMod`), if `A`, `B`, `C` are perfect powers with exponents at least three, every leg `p`
  has `v_p(Δ) ≥ 6`, so its local degree is at least `6 log p` (`six_le_factorization_freyDisc`,
  `six_log_le_localDeg`) and the change of degree is at least `6 Σ_legs log p` (`freyMod_on_szpiro_line`): the
  modification sits on or above Szpiro's line, where `frey_szpiro_legs` (`≤ (6 + ε) Σ_legs log p + log K`, `K` not
  effective) cannot rule it out. Beal does: no coprime triple of such perfect powers exists (`beal_freyMod`).
  The capstone is `beal_on_shtuka`.
-/

set_option autoImplicit false

namespace RH.BealBridge

open RH.AbsoluteShtuka

/-! ## 1. The Frey chain -/

/-- **Fermat's Last Theorem**, from OpenAI's Beal. -/
theorem fermatLastTheorem : FermatLastTheorem :=
  OAI.NumberTheory.Beal.fermatLastTheorem

/-- Fermat's Last Theorem over `ℤ` at every exponent `n ≥ 3`. -/
theorem fermatLastTheoremWith_int {n : ℕ} (hn : 3 ≤ n) : FermatLastTheoremWith ℤ n :=
  ((fermatLastTheoremWith_nat_int_rat_tfae n).out 0 1).mp (fermatLastTheorem n hn)

/-- **There is no Frey package**, with no hypothesis: its equation `a ^ p + b ^ p = c ^ p` with `a, b, c ≠ 0` and
`p ≥ 5` is a counterexample to Fermat over `ℤ`. -/
theorem no_freyPackage (P : FreyPackage) : False :=
  fermatLastTheoremWith_int (n := P.p) (by have := P.hp5; omega) P.a P.b P.c P.ha0 P.hb0 P.hc0 P.hFLT

/-- The type of Frey packages is empty. -/
theorem isEmpty_freyPackage : IsEmpty FreyPackage :=
  ⟨no_freyPackage⟩

/-- **Two roads to the same end.** The tree's modularity road (semistable modularity and Mazur–Ribet as
hypotheses, `RH.FreyStitch.no_freyPackage_of_modularity`) and Beal's road (no hypothesis) both empty the type of
Frey packages. -/
theorem two_roads :
    (RH.FreyStitch.SemistableModularity → RH.FreyStitch.MazurRibet → IsEmpty FreyPackage) ∧
      IsEmpty FreyPackage :=
  ⟨fun hMod hRib => ⟨RH.FreyStitch.no_freyPackage_of_modularity hMod hRib⟩, isEmpty_freyPackage⟩

/-! ## 2. The shtuka: perfect powers sit on Szpiro's line -/

/-- A perfect power `x ^ i` with `3 ≤ i` has every prime divisor to order at least three. -/
theorem three_le_factorization_pow {x i p : ℕ} (hi : 3 ≤ i) (hx : x ≠ 0) (hp : p.Prime)
    (hpx : p ∣ x ^ i) : 3 ≤ (x ^ i).factorization p := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have h1 : 1 ≤ x.factorization p := (hp.dvd_iff_one_le_factorization hx).1 (hp.dvd_of_dvd_pow hpx)
  nlinarith

/-- A positive perfect power has a nonzero base. -/
theorem base_ne_zero {N x i : ℕ} (hi : 3 ≤ i) (hN : 0 < N) (hx : N = x ^ i) : x ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega)] at hx
  omega

section Legs

variable {A B C x y z i j k : ℕ} (hA : 0 < A) (hB : 0 < B) (h : A + B = C)
  (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k) (hxA : A = x ^ i) (hyB : B = y ^ j) (hzC : C = z ^ k)
include hA hB h hi hj hk hxA hyB hzC

/-- **Every leg of a perfect-power triple has `v_p(Δ) ≥ 6`**, `Δ = 16 (ABC)²`. -/
theorem six_le_factorization_freyDisc {p : ℕ} (hp : p ∈ (A * B * C).primeFactors) :
    6 ≤ (16 * (A * B * C) ^ 2).factorization p := by
  have hC : 0 < C := by omega
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ A * B * C := Nat.dvd_of_mem_primeFactors hp
  have hA0 : A ≠ 0 := hA.ne'
  have hB0 : B ≠ 0 := hB.ne'
  have hC0 : C ≠ 0 := hC.ne'
  have hfac : (A * B * C).factorization p = A.factorization p + B.factorization p + C.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero hA0 hB0) hC0, Nat.factorization_mul hA0 hB0]
    rfl
  have h3 : 3 ≤ (A * B * C).factorization p := by
    rw [hfac]
    rcases (Nat.Prime.dvd_mul hpp).1 hdvd with hAB | hCd
    · rcases (Nat.Prime.dvd_mul hpp).1 hAB with hAd | hBd
      · have := three_le_factorization_pow hi (base_ne_zero hi hA hxA) hpp (hxA ▸ hAd)
        rw [← hxA] at this
        omega
      · have := three_le_factorization_pow hj (base_ne_zero hj hB hyB) hpp (hyB ▸ hBd)
        rw [← hyB] at this
        omega
    · have := three_le_factorization_pow hk (base_ne_zero hk hC hzC) hpp (hzC ▸ hCd)
      rw [← hzC] at this
      omega
  have hABC0 : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA0 hB0) hC0
  rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hABC0), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  omega

/-- **Every leg has local degree at least `6 log p`.** -/
theorem six_log_le_localDeg {p : ℕ} (hp : p ∈ (A * B * C).primeFactors) :
    6 * Real.log p ≤ localDeg (16 * (A * B * C) ^ 2) p := by
  have h6 := six_le_factorization_freyDisc hA hB h hi hj hk hxA hyB hzC hp
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  unfold localDeg
  have : (6 : ℝ) ≤ ((16 * (A * B * C) ^ 2).factorization p : ℝ) := by exact_mod_cast h6
  nlinarith

/-- **The Frey modification of a perfect-power triple is on Szpiro's line**: its change of degree is at least
`6 Σ_legs log p`. -/
theorem freyMod_on_szpiro_line :
    6 * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p ≤ (freyMod A B C hA hB h).degChange := by
  rw [LegModification.degChange_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' : p ∈ (A * B * C).primeFactors := hp
  unfold LegModification.localChange
  rw [freyMod_up hA hB h, freyMod_down hA hB h]
  have h1 : localDeg 1 p = 0 := by simp [localDeg]
  rw [h1, sub_zero]
  exact six_log_le_localDeg hA hB h hi hj hk hxA hyB hzC hp'

/-- **Beal on the Frey modification**: no coprime `A + B = C` has `A`, `B`, `C` perfect powers with exponents at
least three. -/
theorem beal_freyMod (hAB : Nat.Coprime A B) : False := by
  have hC : 0 < C := by omega
  have hx := base_ne_zero hi hA hxA
  have hy := base_ne_zero hj hB hyB
  have hz := base_ne_zero hk hC hzC
  obtain ⟨p, hp, hpx, hpy, -⟩ := OAI.NumberTheory.Beal.conjecture x y z i j k (Nat.pos_of_ne_zero hx)
    (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hz) hi hj hk (by rw [← hxA, ← hyB, ← hzC]; exact h)
  have hpA : p ∣ A := hxA ▸ dvd_pow hpx (by omega)
  have hpB : p ∣ B := hyB ▸ dvd_pow hpy (by omega)
  exact hp.not_dvd_one (hAB ▸ Nat.dvd_gcd hpA hpB)

end Legs

/-- **Beal on the absolute shtuka.** For every coprime positive `A + B = C` whose terms are perfect powers with
exponents at least three, the Frey modification would sit on or above Szpiro's line (every leg at local degree at
least `6 log p`, change of degree at least `6 Σ_legs log p`), and by Beal no such triple exists. Separately, the
Frey chain closes with no hypothesis: there is no Frey package. -/
theorem beal_on_shtuka :
    (∀ {A B C x y z i j k : ℕ} (hA : 0 < A) (hB : 0 < B) (h : A + B = C), 3 ≤ i → 3 ≤ j → 3 ≤ k →
      A = x ^ i → B = y ^ j → C = z ^ k →
        6 * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p ≤ (freyMod A B C hA hB h).degChange) ∧
    (∀ {A B C x y z i j k : ℕ}, 0 < A → 0 < B → A + B = C → Nat.Coprime A B → 3 ≤ i → 3 ≤ j → 3 ≤ k →
      A = x ^ i → B = y ^ j → C = z ^ k → False) ∧
    IsEmpty FreyPackage :=
  ⟨fun hA hB h hi hj hk hxA hyB hzC => freyMod_on_szpiro_line hA hB h hi hj hk hxA hyB hzC,
    fun hA hB h hAB hi hj hk hxA hyB hzC => beal_freyMod hA hB h hi hj hk hxA hyB hzC hAB,
    isEmpty_freyPackage⟩

end RH.BealBridge
