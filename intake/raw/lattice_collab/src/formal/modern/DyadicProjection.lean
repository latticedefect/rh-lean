import PrimeWindow

open Finset ArithmeticFunction
namespace DesertRoot

/-- The arithmetic delta at the integer two. Multiplication of arithmetic
functions below always means exact Dirichlet convolution. -/
noncomputable def twoPulse : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 2 then 1 else 0, by norm_num⟩

theorem twoPulse_mul_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    (twoPulse * f) n = if 2 ∣ n then f (n / 2) else 0 := by
  classical
  by_cases hn : n = 0
  · subst n
    simp
  rw [ArithmeticFunction.mul_apply]
  by_cases hdiv : 2 ∣ n
  · rw [if_pos hdiv]
    have hmem : (2, n / 2) ∈ n.divisorsAntidiagonal := by
      apply Nat.mem_divisorsAntidiagonal.mpr
      exact ⟨Nat.mul_div_cancel' hdiv, hn⟩
    rw [Finset.sum_eq_single_of_mem (2, n / 2) hmem]
    · simp [twoPulse]
    · intro ab hab hne
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have hfirst : ab.1 ≠ 2 := by
        intro he
        have hsecond : ab.2 = n / 2 := by
          rw [← hprod, he, Nat.mul_div_right _ (by norm_num : 0 < 2)]
        exact hne (Prod.ext he hsecond)
      simp [twoPulse, hfirst]
  · rw [if_neg hdiv]
    apply Finset.sum_eq_zero
    intro ab hab
    have hfirst : ab.1 ≠ 2 := by
      intro he
      exact hdiv ⟨ab.2, by simpa [he] using (Nat.mem_divisorsAntidiagonal.mp hab).1.symm⟩
    simp [twoPulse, hfirst]

/-- The exact dyadic correction, defined recursively on integers so its
convolution equation is meaningful before any analytic summation. -/
noncomputable def dyadicError (c : ℝ) (n : ℕ) : ℝ :=
  if n = 2 then c * Real.log 2
  else if _h : 2 < n ∧ 2 ∣ n then -c * dyadicError c (n / 2) else 0
termination_by n
decreasing_by omega

@[simp] theorem dyadicError_zero (c : ℝ) : dyadicError c 0 = 0 := by
  rw [dyadicError]
  norm_num

@[simp] theorem dyadicError_one (c : ℝ) : dyadicError c 1 = 0 := by
  rw [dyadicError]
  norm_num

noncomputable def dyadicErrorAF (c : ℝ) : ArithmeticFunction ℝ :=
  ⟨dyadicError c, dyadicError_zero c⟩

noncomputable def scaleAF (c : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => c * f n, by simp⟩

theorem scaleAF_mul (c : ℝ) (f g : ArithmeticFunction ℝ) :
    scaleAF c f * g = scaleAF c (f * g) := by
  ext n
  simp [ArithmeticFunction.mul_apply, scaleAF, Finset.mul_sum, mul_assoc]

noncomputable def dyadicFactor (c : ℝ) : ArithmeticFunction ℝ :=
  1 + scaleAF c twoPulse

/-- Logarithm weighting, the coefficient operation associated with the
negative s-derivative of a Dirichlet series. -/
noncomputable def logWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * Real.log n, by simp⟩

theorem dyadic_error_recurrence (c : ℝ) (n : ℕ) :
    dyadicError c n + c * (if 2 ∣ n then dyadicError c (n / 2) else 0) =
      if n = 2 then c * Real.log 2 else 0 := by
  by_cases hn : n = 2
  · subst n
    rw [dyadicError]
    norm_num
  by_cases hdiv : 2 ∣ n
  · by_cases hbig : 2 < n
    · rw [dyadicError, if_neg hn, dif_pos ⟨hbig, hdiv⟩, if_pos hdiv, if_neg hn]
      ring
    · have hn0 : n = 0 := by omega
      subst n
      simp
  · rw [dyadicError, if_neg hn, dif_neg (by simp [hdiv]), if_neg hdiv, if_neg hn]
    ring

theorem dyadicFactor_mul_error (c : ℝ) :
    dyadicFactor c * dyadicErrorAF c = logWeight (dyadicFactor c) := by
  ext n
  simp only [dyadicFactor, add_mul, one_mul, scaleAF_mul,
    ArithmeticFunction.add_apply]
  change dyadicError c n + c * (twoPulse * dyadicErrorAF c) n =
    ((1 : ArithmeticFunction ℝ) n + c * twoPulse n) * Real.log n
  rw [twoPulse_mul_apply]
  change dyadicError c n + c * (if 2 ∣ n then dyadicError c (n / 2) else 0) = _
  rw [dyadic_error_recurrence]
  by_cases hn2 : n = 2
  · subst n
    simp [twoPulse]
  · by_cases hn1 : n = 1
    · subst n
      simp [twoPulse]
    · simp [twoPulse, hn1, hn2]

/-- Explicit coefficients at every positive power of two. -/
theorem dyadicError_pow_succ (c : ℝ) (j : ℕ) :
    dyadicError c (2 ^ (j + 1)) = c * (-c) ^ j * Real.log 2 := by
  induction j with
  | zero => rw [dyadicError]; norm_num
  | succ j ih =>
    have hbig : 2 < 2 ^ (j + 1 + 1) := by
      simpa using (Nat.pow_lt_pow_right (by norm_num : 1 < 2)
        (show 1 < j + 1 + 1 by omega))
    have hdiv : 2 ∣ 2 ^ (j + 1 + 1) := by
      rw [pow_succ]
      exact dvd_mul_left 2 _
    have hquot : 2 ^ (j + 1 + 1) / 2 = 2 ^ (j + 1) := by
      rw [pow_succ, Nat.mul_div_left _ (by norm_num : 0 < 2)]
    rw [dyadicError, if_neg (by omega), dif_pos ⟨hbig, hdiv⟩, hquot, ih, pow_succ]
    ring

theorem dyadicError_pow (c : ℝ) {j : ℕ} (hj : 0 < j) :
    dyadicError c (2 ^ j) = (-1 : ℝ) ^ (j - 1) * c ^ j * Real.log 2 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [dyadicError_pow_succ]
  rw [show -c = (-1 : ℝ) * c by ring, mul_pow]
  simp only [Nat.succ_sub_one, pow_succ]
  ring

/-- No non-dyadic or composite-with-odd-factor correction is hidden. -/
theorem dyadicError_support (c : ℝ) (n : ℕ) (hn : dyadicError c n ≠ 0) :
    ∃ j : ℕ, 0 < j ∧ n = 2 ^ j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n = 2
    · exact ⟨1, by omega, by simpa using hn2⟩
    by_cases hb : 2 < n ∧ 2 ∣ n
    · have he : dyadicError c n = -c * dyadicError c (n / 2) := by
        rw [dyadicError, if_neg hn2, dif_pos hb]
      have hsmall : dyadicError c (n / 2) ≠ 0 := by
        intro hz
        apply hn
        rw [he, hz, mul_zero]
      obtain ⟨j, hj, heq⟩ := ih (n / 2) (by omega) hsmall
      refine ⟨j + 1, by omega, ?_⟩
      rw [pow_succ, ← heq, Nat.div_mul_cancel hb.2]
    · apply False.elim
      apply hn
      rw [dyadicError, if_neg hn2, dif_neg hb]

/-- Exact reindexing of the full integer correction, for arbitrary weights.
The right side contains every surviving dyadic frequency through K. -/
theorem dyadicError_sum (c : ℝ) (K : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 K, dyadicError c n * f n) =
      ∑ j ∈ Finset.Icc 1 (Nat.log 2 K),
        (-1 : ℝ) ^ (j - 1) * c ^ j * Real.log 2 * f (2 ^ j) := by
  classical
  by_cases hK : K = 0
  · subst K
    simp
  let S := (Finset.Icc 1 (Nat.log 2 K)).image (fun j => 2 ^ j)
  have hsub : S ⊆ Finset.Icc 1 K := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hji := Finset.mem_Icc.mp hj
    refine Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)), ?_⟩
    exact (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) hK).mp hji.2
  have hzero : ∀ n ∈ Finset.Icc 1 K, n ∉ S → dyadicError c n * f n = 0 := by
    intro n hn hnot
    have hz : dyadicError c n = 0 := by
      by_contra hne
      obtain ⟨j, hj, he⟩ := dyadicError_support c n hne
      apply hnot
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, he.symm⟩
      apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
      rw [← he]
      exact (Finset.mem_Icc.mp hn).2
    rw [hz, zero_mul]
  rw [← Finset.sum_subset hsub hzero]
  change (∑ n ∈ (Finset.Icc 1 (Nat.log 2 K)).image (fun j => 2 ^ j),
    dyadicError c n * f n) = _
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [dyadicError_pow c (by have := (Finset.mem_Icc.mp hj).1; omega)]
  · intro a _ b _ hab
    exact Nat.le_antisymm
      ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hab.le)
      ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hab.ge)

end DesertRoot
