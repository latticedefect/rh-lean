import CutCoefficients

open Finset Complex
namespace DesertRoot

/-- In this exact cut interval only the central prime-power pair survives.
The statement concerns the actual V120 arithmetic pair set. -/
theorem upperPrimeBand_pairs {D : Finset ℕ} {m N p : ℕ}
    (hp : p.Prime) (hpD : p ∈ D)
    (hlo : p ^ m ≤ N) (hhi : N < p ^ (m + 1)) :
    rootCutPairs D (2 * m) N p = {(p ^ m, p ^ m)} := by
  classical
  ext ab
  constructor
  · intro hab
    rcases ab with ⟨a, b⟩
    have h := Finset.mem_filter.mp hab
    have hc := Finset.mem_product.mp h.1
    have haN := (Finset.mem_Icc.mp hc.1).2
    have hbN := (Finset.mem_Icc.mp hc.2).2
    have hadvd : a ∣ p ^ (2 * m) := ⟨b, h.2.1.symm⟩
    have hbdvd : b ∣ p ^ (2 * m) := ⟨a, by simpa only [mul_comm] using h.2.1.symm⟩
    obtain ⟨e, _, hae⟩ := (Nat.dvd_prime_pow hp).mp hadvd
    obtain ⟨f, _, hbf⟩ := (Nat.dvd_prime_pow hp).mp hbdvd
    have hem : e ≤ m := by
      by_contra hn
      have he : m + 1 ≤ e := by omega
      have hl := (Nat.pow_le_pow_iff_right hp.one_lt).mpr he
      rw [← hae] at hl
      omega
    have hfm : f ≤ m := by
      by_contra hn
      have hf : m + 1 ≤ f := by omega
      have hl := (Nat.pow_le_pow_iff_right hp.one_lt).mpr hf
      rw [← hbf] at hl
      omega
    have hef : e + f = 2 * m := by
      have heq : p ^ (e + f) = p ^ (2 * m) := by
        rw [pow_add, ← hae, ← hbf]
        exact h.2.1
      exact Nat.le_antisymm
        ((Nat.pow_le_pow_iff_right hp.one_lt).mp heq.le)
        ((Nat.pow_le_pow_iff_right hp.one_lt).mp heq.ge)
    have he : e = m := by omega
    have hf : f = m := by omega
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨hae.trans (congrArg (p ^ ·) he), hbf.trans (congrArg (p ^ ·) hf)⟩
  · intro hab
    have hab' := Finset.mem_singleton.mp hab
    subst ab
    apply Finset.mem_filter.mpr
    have hpos : 1 ≤ p ^ m := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hlo⟩,
      Finset.mem_Icc.mpr ⟨hpos, hlo⟩⟩, ?_, ?_, ?_⟩
    · rw [← pow_add]
      congr 1
      omega
    · intro q hq
      have hqp : p ≠ q := by intro he; exact hq (he ▸ hpD)
      simp [hp.factorization_pow, hqp]
    · intro q hq
      have hqp : p ≠ q := by intro he; exact hq (he ▸ hpD)
      simp [hp.factorization_pow, hqp]

theorem rootColor_prime_power {D : Finset ℕ} {p d m : ℕ}
    (hp : p.Prime) (hpD : p ∈ D) :
    rootColor D d (p ^ m) = Generations.rootOf d ^ m := by
  simp [rootColor, hp.factorization_pow, Finsupp.single_apply, hpD]

theorem rootOf_even_half {m : ℕ} (hm : 0 < m) :
    Generations.rootOf (2 * m) ^ m = -1 := by
  unfold Generations.rootOf
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 1
  congr 1
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

/-- Every even root level has coefficient -1 throughout this natural prime
cut band. This is not a sign statement about cos(t log p). -/
theorem upperPrimeBand_coefficient {D : Finset ℕ} {m N p : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hpD : p ∈ D)
    (hlo : p ^ m ≤ N) (hhi : N < p ^ (m + 1)) :
    rootCutCoefficient D (2 * m) N p = -1 := by
  unfold rootCutCoefficient
  rw [upperPrimeBand_pairs hp hpD hlo hhi]
  simp only [Finset.sum_singleton]
  exact (rootColor_prime_power hp hpD).trans (rootOf_even_half hm)

/-- Arbitrary normalized complex combinations cannot change this shared
prime coefficient, even when each level uses its own integer cutoff. -/
theorem upperPrimeBand_combination {ι : Type*} [Fintype ι]
    {D : Finset ℕ} {p : ℕ} (m N : ι → ℕ) (c : ι → ℂ)
    (hp : p.Prime) (hpD : p ∈ D) (hm : ∀ i, 0 < m i)
    (hlo : ∀ i, p ^ m i ≤ N i) (hhi : ∀ i, N i < p ^ (m i + 1))
    (hc : ∑ i, c i = 1) :
    ∑ i, c i * rootCutCoefficient D (2 * m i) (N i) p = -1 := by
  simp_rw [upperPrimeBand_coefficient (hm _) hp hpD (hlo _) (hhi _)]
  rw [← Finset.sum_mul, hc, one_mul]

/-- Changing the central prime coefficient requires admitting at least the
next off-central prime power. -/
theorem upperPrimeBand_escape {D : Finset ℕ} {m N p : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hpD : p ∈ D) (hlo : p ^ m ≤ N)
    (hc : rootCutCoefficient D (2 * m) N p ≠ -1) :
    p ^ (m + 1) ≤ N := by
  by_contra h
  exact hc (upperPrimeBand_coefficient hm hp hpD hlo (by omega))

/-- Above a fixed fraction c of the full frequency cutoff M², changing the
prime coefficient imposes this lower constraint on root depth. This does
not assert existence of primes at that fraction or a signed height bound. -/
theorem upperPrimeBand_depth_constraint {D : Finset ℕ} {m M p : ℕ} {c : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hp : p.Prime) (hpD : p ∈ D)
    (hc0 : 0 < c) (hpM : c * (M : ℝ) ^ 2 ≤ p)
    (hlo : p ^ m ≤ M ^ (2 * m))
    (hchange : rootCutCoefficient D (2 * m) (M ^ (2 * m)) p ≠ -1) :
    2 * Real.log M ≤ ((m : ℝ) + 1) * Real.log (1 / c) := by
  have hcut := upperPrimeBand_escape hm hp hpD hlo hchange
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hreal : (p : ℝ) ^ (m + 1) ≤ (M : ℝ) ^ (2 * m) := by exact_mod_cast hcut
  have hlog := Real.log_le_log (pow_pos hpr _) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlogp : Real.log c + 2 * Real.log M ≤ Real.log p := by
    have hl := Real.log_le_log (mul_pos hc0 (pow_pos hMr _)) hpM
    rw [Real.log_mul hc0.ne' (pow_ne_zero _ hMr.ne'), Real.log_pow] at hl
    norm_num at hl ⊢
    exact hl
  have hscaled := mul_le_mul_of_nonneg_left hlogp (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
  rw [Real.log_div one_ne_zero hc0.ne', Real.log_one, zero_sub]
  push_cast at hlog
  nlinarith

end DesertRoot
