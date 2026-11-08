import V304Definitions

/-!
V304 internal finite jump decomposition and complete smooth remainder.
The Lipschitz estimate is an explicit hypothesis to be discharged by Profile.
No endpoint isolation, profile positivity, representation-cost, or RH claim.
-/

noncomputable section
open Finset

namespace DesertTargetAudit.V304.Jump
open UnequalSplit

def lowerTerm (x d n : ℕ) : ℝ :=
  if d * n < x ∧ x ≤ d * (n + 1) then
    -ktildeZeroExt x 2 (d * (n + 1)) else 0

def upperTerm (x d n : ℕ) : ℝ :=
  if d * n < 2 * x ∧ 2 * x ≤ d * (n + 1) then
    ktildeZeroExt x 2 (d * n) else 0

def smoothTerm (x d n : ℕ) : ℝ :=
  if x ≤ d * n ∧ d * (n + 1) < 2 * x then
    ktildeZeroExt x 2 (d * n) - ktildeZeroExt x 2 (d * (n + 1)) else 0

def lowerSum (x n : ℕ) : ℝ :=
  ∑ d ∈ Ico 1 (2 * x), V295.muAF d * lowerTerm x d n

def upperSum (x n : ℕ) : ℝ :=
  ∑ d ∈ Ico 1 (2 * x), V295.muAF d * upperTerm x d n

def smoothSum (x n : ℕ) : ℝ :=
  ∑ d ∈ Ico 1 (2 * x), V295.muAF d * smoothTerm x d n

private theorem kernel_difference_aux (x u v : ℕ) (huv : u ≤ v) :
    ktildeZeroExt x 2 u - ktildeZeroExt x 2 v =
      (if u < x ∧ x ≤ v then -ktildeZeroExt x 2 v else 0) +
      (if u < 2 * x ∧ 2 * x ≤ v then ktildeZeroExt x 2 u else 0) +
      (if x ≤ u ∧ v < 2 * x then
        ktildeZeroExt x 2 u - ktildeZeroExt x 2 v else 0) := by
  by_cases hu : u < x
  · have hku : ktildeZeroExt x 2 u = 0 := ktildeZeroExt_eq_zero_of_lt hu
    have hu2 : u < 2 * x := by omega
    by_cases hv : v < x
    · have hkv : ktildeZeroExt x 2 v = 0 := ktildeZeroExt_eq_zero_of_lt hv
      have hv2 : v < 2 * x := by omega
      simp [hu, hu2, hv2, hku, hkv, Nat.not_le_of_gt hu,
        Nat.not_le_of_gt hv, Nat.not_le_of_gt hv2]
    · have hxv : x ≤ v := Nat.le_of_not_gt hv
      by_cases hv2 : v < 2 * x
      · simp [hu, hu2, hxv, hv2, hku, Nat.not_le_of_gt hu,
          Nat.not_le_of_gt hv2]
      · have hkv : ktildeZeroExt x 2 v = 0 :=
          ktildeZeroExt_eq_zero_of_ge (Nat.le_of_not_gt hv2)
        simp [hu, hu2, hxv, hv2, hku, hkv, Nat.not_le_of_gt hu]
  · have hxu : x ≤ u := Nat.le_of_not_gt hu
    by_cases hu2 : u < 2 * x
    · by_cases hv2 : v < 2 * x
      · simp [hu, hxu, hu2, hv2, Nat.not_le_of_gt hv2]
      · have hvge : 2 * x ≤ v := Nat.le_of_not_gt hv2
        have hkv : ktildeZeroExt x 2 v = 0 := ktildeZeroExt_eq_zero_of_ge hvge
        simp [hu, hxu, hu2, hv2, hvge, hkv]
    · have huge : 2 * x ≤ u := Nat.le_of_not_gt hu2
      have hvge : 2 * x ≤ v := huge.trans huv
      have hku : ktildeZeroExt x 2 u = 0 := ktildeZeroExt_eq_zero_of_ge huge
      have hkv : ktildeZeroExt x 2 v = 0 := ktildeZeroExt_eq_zero_of_ge hvge
      simp [hu, hxu, hu2, Nat.not_lt_of_ge hvge, hku, hkv]

/-- Includes zero parameters and a step crossing both endpoints. In the latter
case both endpoint values vanish; neither crossing is silently discarded. -/
theorem kernel_difference_eq (x d n : ℕ) :
    ktildeZeroExt x 2 (d * n) - ktildeZeroExt x 2 (d * (n + 1)) =
      lowerTerm x d n + upperTerm x d n + smoothTerm x d n := by
  exact kernel_difference_aux x (d * n) (d * (n + 1))
    (Nat.mul_le_mul_left d (Nat.le_succ n))

/-- The actual finite lift, with its original cutoff and both endpoint sums. -/
theorem mobiusLift_difference_eq (x n : ℕ) :
    mobiusLift (2 * x) (ktildeZeroExt x 2) n -
        mobiusLift (2 * x) (ktildeZeroExt x 2) (n + 1) =
      lowerSum x n + upperSum x n + smoothSum x n := by
  unfold mobiusLift lowerSum upperSum smoothSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← mul_sub, kernel_difference_eq]
  ring

/-- A contributing interior dilation is bounded using the real lower bound on
the argument. No natural-division rounding hypothesis is used. -/
theorem interior_dilate_le (x m n d : ℕ) (_hx : 0 < x) (hm : 1 ≤ m)
    (hn : (x : ℝ) / (4 * (m : ℝ)) ≤ (n : ℝ))
    (hd : d * n < 2 * x) : d ≤ 8 * m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : (0 : ℝ) < 4 * (m : ℝ) := by linarith
  have hxn : (x : ℝ) ≤ 4 * (m : ℝ) * (n : ℝ) := by
    have h := (div_le_iff₀ hden).mp hn
    nlinarith
  have hdn : (d : ℝ) * (n : ℝ) < 2 * (x : ℝ) := by exact_mod_cast hd
  have hlt : (d : ℝ) < 8 * (m : ℝ) := by
    by_contra h
    have hlarge : 8 * (m : ℝ) ≤ (d : ℝ) := le_of_not_gt h
    have hprod := mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith
  exact_mod_cast hlt.le

theorem smoothTerm_eq_zero_of_gt (x m n d : ℕ) (hx : 0 < x) (hm : 1 ≤ m)
    (hn : (x : ℝ) / (4 * (m : ℝ)) ≤ (n : ℝ)) (hd : 8 * m < d) :
    smoothTerm x d n = 0 := by
  unfold smoothTerm
  apply if_neg
  intro h
  have hdn : d * n < 2 * x :=
    lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.le_succ n)) h.2
  have := interior_dilate_le x m n d hx hm hn hdn
  omega

private theorem abs_mu_le_one (d : ℕ) : |V295.muAF d| ≤ 1 := by
  change |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

private theorem sum_cast_range (N : ℕ) :
    (∑ d ∈ range (N + 1), (d : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Internal analytic interface. `hLip` is required, and is not a theorem
asserted here. Both integer arguments must lie inside the actual support. -/
theorem smoothTerm_abs_le (x d n : ℕ)
    (hLip : ∀ u v : ℕ, x ≤ u → u < 2 * x → x ≤ v → v < 2 * x →
      |ktildeZeroExt x 2 u - ktildeZeroExt x 2 v| ≤
        V298.J0 * |(u : ℝ) - (v : ℝ)| / ((x : ℝ) * Real.sqrt x)) :
    |smoothTerm x d n| ≤
      (V298.J0 / ((x : ℝ) * Real.sqrt x)) * (d : ℝ) := by
  have hA : 0 ≤ V298.J0 / ((x : ℝ) * Real.sqrt x) :=
    div_nonneg V298.J0_nonneg (mul_nonneg (Nat.cast_nonneg x) (Real.sqrt_nonneg _))
  unfold smoothTerm
  split_ifs with h
  · have hmono := Nat.mul_le_mul_left d (Nat.le_succ n)
    have hbound := hLip (d * n) (d * (n + 1)) h.1
      (lt_of_le_of_lt hmono h.2) (h.1.trans hmono) h.2
    have hdiff : ((d * n : ℕ) : ℝ) - ((d * (n + 1) : ℕ) : ℝ) = -(d : ℝ) := by
      push_cast
      ring
    have hdabs : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
    rw [hdiff, abs_neg, hdabs] at hbound
    convert hbound using 1; ring
  · simpa using mul_nonneg hA (Nat.cast_nonneg d : (0 : ℝ) ≤ d)

/-- Every finite dilation is included. The constant is
`sum_{d=0}^{8m} d = 32*m^2+4*m ≤ 36*m^2`; no Möbius cancellation is used. -/
theorem smoothSum_abs_le (x m n : ℕ) (hx : 256 ≤ x) (hm : 1 ≤ m)
    (hn : (x : ℝ) / (4 * (m : ℝ)) ≤ (n : ℝ))
    (hLip : ∀ u v : ℕ, x ≤ u → u < 2 * x → x ≤ v → v < 2 * x →
      |ktildeZeroExt x 2 u - ktildeZeroExt x 2 v| ≤
        V298.J0 * |(u : ℝ) - (v : ℝ)| / ((x : ℝ) * Real.sqrt x)) :
    |smoothSum x n| ≤
      36 * V298.J0 * (m : ℝ) ^ 2 / ((x : ℝ) * Real.sqrt x) := by
  classical
  let A : ℝ := V298.J0 / ((x : ℝ) * Real.sqrt x)
  let S : Finset ℕ := (Ico 1 (2 * x)).filter (fun d => d ≤ 8 * m)
  have hxpos : 0 < x := by omega
  have hA : 0 ≤ A :=
    div_nonneg V298.J0_nonneg (mul_nonneg (Nat.cast_nonneg x) (Real.sqrt_nonneg _))
  have hbound (d : ℕ) : |V295.muAF d * smoothTerm x d n| ≤ A * (d : ℝ) := by
    rw [abs_mul]
    calc
      |V295.muAF d| * |smoothTerm x d n| ≤ 1 * |smoothTerm x d n| :=
        mul_le_mul_of_nonneg_right (abs_mu_le_one d) (abs_nonneg _)
      _ ≤ A * (d : ℝ) := by simpa [A] using smoothTerm_abs_le x d n hLip
  have heq : (∑ d ∈ Ico 1 (2 * x), |V295.muAF d * smoothTerm x d n|) =
      ∑ d ∈ S, |V295.muAF d * smoothTerm x d n| := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have hdlarge : 8 * m < d := by
      have : ¬ d ≤ 8 * m := by
        simpa only [S, mem_filter, hd, true_and] using hnot
      omega
    rw [smoothTerm_eq_zero_of_gt x m n d hxpos hm hn hdlarge]
    simp
  have hsub : S ⊆ range (8 * m + 1) := by
    intro d hd
    have hdm := (mem_filter.mp hd).2
    exact mem_range.mpr (by omega)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnum : ((8 * m : ℕ) : ℝ) * (((8 * m : ℕ) : ℝ) + 1) / 2 ≤
      36 * (m : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg ((m : ℝ) - 1)]
  calc
    |smoothSum x n| ≤ ∑ d ∈ Ico 1 (2 * x), |V295.muAF d * smoothTerm x d n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ S, |V295.muAF d * smoothTerm x d n| := heq
    _ ≤ ∑ d ∈ S, A * (d : ℝ) := Finset.sum_le_sum (fun d _ => hbound d)
    _ ≤ ∑ d ∈ range (8 * m + 1), A * (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun d _ _ => mul_nonneg hA (Nat.cast_nonneg d))
    _ = A * (((8 * m : ℕ) : ℝ) * (((8 * m : ℕ) : ℝ) + 1) / 2) := by
      rw [← Finset.mul_sum, sum_cast_range]
    _ ≤ A * (36 * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hnum hA
    _ = 36 * V298.J0 * (m : ℝ) ^ 2 / ((x : ℝ) * Real.sqrt x) := by
      dsimp [A]
      ring

end DesertTargetAudit.V304.Jump
