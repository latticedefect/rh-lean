import Mathlib

/-! Unchanged declarations extracted from the validated legacy RootTower.lean.
See TARGET.md and the final manifest for source provenance. No new result. -/

open Complex Finset
namespace Generations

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

end Generations
