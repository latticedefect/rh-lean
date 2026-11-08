import Mathlib

open Complex Finset

namespace Generations

/-!
# The root tower: 1 → ½ → ¼ → ⅛, each step many-to-one (2026-10-29 (52))

Owner: "1/4 and 1/8 need to be accounted for too (opposite of quaternions and octonions) … each having multiple
solutions which can all be true" and "the lattice 1d → 1/2d (many to 1), 1/2d → 1/4d (many to 1), 1/4d → 1/8d (many to 1)".

At level `1/n` each prime's clock has `n` roots, all true. A level-`n` solution assigns one root index `ε_p ∈ Fin n` to
every prime; on integers it is `λ_ε(m) = ∏_p ζ_n^{ε_p·v_p(m)}` (`lamN`), with `ζ_n = e^{2πi/n}` (`rootOf`).

* `root_filter`: `Σ_{j<n} ζ_n^{ja} = n` if `n ∣ a`, else `0`.
* `root_monomial_sum`, `lamN_avg`: averaging over all level-`n` solutions keeps exactly the exponent vectors divisible
  by `n`.
* `exists_pow_of_dvd_factorization`, `dvd_factorization_pow`: those are exactly the `n`-th powers.
* **`level_family_avg`**: over the primes `≤ N`, the average of any integer sum up to `N` over all level-`n` solutions
  keeps exactly the `n`-th powers `k^n ≤ N`. This is the many-to-one map "integers → `n`-th powers": a set of dimension
  `1/n` (`k ≤ N^{1/n}`). For `n = 2, 4, 8`: squares (½), fourth powers (¼), eighth powers (⅛).
* **`level_zeta_avg`** (with `natPow_cpow`): with weights `m^{−s/n}` the average is `Σ_{k^n ≤ N} k^{−s}`. At every
  level, all `n` solutions per prime together give back ζ at `s`, cut at `N^{1/n}`. On the critical line the level-`n`
  solutions live on `Re = 1/(2n)`: `¼` (`n = 2`), `⅛` (`n = 4`), `1/16` (`n = 8`).
* `colors_mul_whole`: the `n` "colours" `ζ_n^j x` of one solution multiply to the whole factor:
  `∏_{j<n}(1 − ζ_n^j x) = 1 − x^n` (`n = 3`: three colours, the triangle's `ω`).
* `mult_values_commute`: any multiplicative map out of `ℕ` takes pairwise commuting values. Quaternionic or octonionic
  solutions can enter a multiplicative family only one commutative (complex) slice at a time.
-/

/-- The primitive `n`-th root of unity `e^{2πi/n}`. -/
noncomputable def rootOf (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / n)

theorem root_filter {n : ℕ} (hn : 0 < n) (a : ℕ) :
    ∑ j ∈ range n, rootOf n ^ (j * a) = if n ∣ a then (n : ℂ) else 0 := by
  have hζ : IsPrimitiveRoot (rootOf n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have : ∀ j, rootOf n ^ (j * (n * c)) = 1 := fun j => by
      rw [show j * (n * c) = n * (j * c) by ring, pow_mul, hζ.pow_eq_one, one_pow]
    simp [this]
  · have hne : rootOf n ^ a ≠ 1 := fun h1 => h ((hζ.pow_eq_one_iff_dvd a).mp h1)
    have hg : ∑ j ∈ range n, (rootOf n ^ a) ^ j = 0 := by
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]
    rw [← hg]
    refine sum_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm]

theorem root_monomial_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 0 < n) (a : ι → ℕ) :
    ∑ ε : ι → Fin n, ∏ i, rootOf n ^ ((ε i : ℕ) * a i) =
      if (∀ i, n ∣ a i) then (n : ℂ) ^ Fintype.card ι else 0 := by
  rw [← Fintype.prod_sum (fun i (j : Fin n) => rootOf n ^ ((j : ℕ) * a i))]
  have h : ∀ i, ∑ j : Fin n, rootOf n ^ ((j : ℕ) * a i) = if n ∣ a i then (n : ℂ) else 0 := by
    intro i
    rw [Fin.sum_univ_eq_sum_range (fun j => rootOf n ^ (j * a i)) n]
    exact root_filter hn (a i)
  simp only [h]
  split_ifs with hall
  · rw [Finset.prod_congr rfl (fun i _ => if_pos (hall i))]
    simp
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The level-`n` solution on integers: `λ_ε(m) = ∏_{p∈S} ζ_n^{ε_p·v_p(m)}`. -/
noncomputable def lamN {S : Finset ℕ} (n : ℕ) (ε : S → Fin n) (m : ℕ) : ℂ :=
  ∏ p : S, rootOf n ^ ((ε p : ℕ) * m.factorization p)

theorem lamN_avg {S : Finset ℕ} {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∑ ε : S → Fin n, lamN n ε m =
      if (∀ p : S, n ∣ m.factorization p) then (n : ℂ) ^ S.card else 0 := by
  unfold lamN
  rw [root_monomial_sum hn, Fintype.card_coe]

theorem exists_pow_of_dvd_factorization {n m : ℕ} (hm : m ≠ 0) (h : ∀ p, n ∣ m.factorization p) :
    ∃ k, k ^ n = m := by
  refine ⟨m.factorization.prod (fun p a => p ^ (a / n)), ?_⟩
  rw [Finsupp.prod, ← Finset.prod_pow]
  conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hm]
  rw [Finsupp.prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul, Nat.div_mul_cancel (h p)]

theorem dvd_factorization_pow (k n p : ℕ) : n ∣ (k ^ n).factorization p := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right n _

/-- **The many-to-one map onto `n`-th powers.** Over the primes `≤ N`, the average over all level-`n` solutions of
any integer sum up to `N` keeps exactly the `n`-th powers. -/
theorem level_family_avg (N : ℕ) {n : ℕ} (hn : 0 < n) (b : ℕ → ℂ) :
    ∑ ε : (Nat.primesBelow (N + 1)) → Fin n, ∑ m ∈ Finset.Icc 1 N, lamN n ε m * b m =
      (n : ℂ) ^ (Nat.primesBelow (N + 1)).card *
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k ^ n ≤ N), b (k ^ n) := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, lamN_avg hn, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hset : (Finset.Icc 1 N).filter
      (fun m => ∀ p : (Nat.primesBelow (N + 1)), n ∣ m.factorization p) =
      ((Finset.Icc 1 N).filter (fun k => k ^ n ≤ N)).image (fun k => k ^ n) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, hN⟩, hdv⟩
      have hall : ∀ p, n ∣ m.factorization p := by
        intro p
        by_cases hp : p ∈ Nat.primesBelow (N + 1)
        · exact hdv ⟨p, hp⟩
        · have h0 : m.factorization p = 0 := by
            by_contra hne
            apply hp
            have hpd := Nat.dvd_of_factorization_pos hne
            have hmem : p ∈ m.primeFactors := by
              rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
            rw [Nat.mem_primesBelow]
            exact ⟨by have := Nat.le_of_dvd (by omega) hpd; omega, Nat.prime_of_mem_primeFactors hmem⟩
          rw [h0]; exact dvd_zero n
      obtain ⟨k, hk⟩ := exists_pow_of_dvd_factorization (by omega) hall
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; rw [zero_pow hn.ne'] at hk; omega
        · exact h0
      refine ⟨k, ⟨⟨hk1, ?_⟩, by rw [hk]; exact hN⟩, hk⟩
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ n := Nat.pow_le_pow_right hk1 hn
        _ = m := hk
        _ ≤ N := hN
    · rintro ⟨k, ⟨⟨hk1, _⟩, hkN⟩, rfl⟩
      exact ⟨⟨Nat.one_le_pow _ _ hk1, hkN⟩, fun p => dvd_factorization_pow k n p⟩
  rw [hset, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.pow_left_injective hn.ne' hxy

theorem natPow_cpow (k n : ℕ) (w : ℂ) : (((k ^ n : ℕ) : ℝ) : ℂ) ^ w = ((k : ℝ) : ℂ) ^ (n * w) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · by_cases hw : w = 0
      · simp [hw]
      · have hnw : (n : ℂ) * w ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') hw
        simp [zero_pow hn.ne', Complex.zero_cpow hw, Complex.zero_cpow hnw]
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : ((((k ^ n : ℕ) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hk n).ne'
    have h2 : (((k : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
      ← Complex.ofReal_log (x := ((k ^ n : ℕ) : ℝ)) (by positivity), ← Complex.ofReal_log hk'.le]
    congr 1
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring

/-- **At every level, all solutions together give back ζ.** With weights `m^{−s/n}`, the average over all level-`n`
solutions on the primes `≤ N` is `Σ_{k^n ≤ N} k^{−s}`. -/
theorem level_zeta_avg (N : ℕ) {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ∑ ε : (Nat.primesBelow (N + 1)) → Fin n,
        ∑ m ∈ Finset.Icc 1 N, lamN n ε m * ((m : ℝ) : ℂ) ^ (-(s / n)) =
      (n : ℂ) ^ (Nat.primesBelow (N + 1)).card *
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k ^ n ≤ N), ((k : ℝ) : ℂ) ^ (-s) := by
  rw [level_family_avg N hn (fun m => ((m : ℝ) : ℂ) ^ (-(s / n)))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [natPow_cpow]
  congr 1
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- **The `n` colours of one solution multiply to the whole factor.** -/
theorem colors_mul_whole {n : ℕ} (hn : 0 < n) (x : ℂ) :
    ∏ j ∈ range n, (1 - rootOf n ^ j * x) = 1 - x ^ n :=
  all_roots_anchor_prod hn rfl

/-- **ℕ carries only commuting solutions.** -/
theorem mult_values_commute {M : Type*} [Monoid M] (f : ℕ →* M) (m n : ℕ) : f m * f n = f n * f m := by
  rw [← map_mul, ← map_mul, mul_comm]

end Generations
