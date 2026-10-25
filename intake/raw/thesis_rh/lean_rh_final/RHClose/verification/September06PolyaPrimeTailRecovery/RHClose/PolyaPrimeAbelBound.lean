import RHClose.PolyaPrimeAbel
import RHClose.PolyaPrimeNumberTheorem

/-!
# A quantitative PNT bound for finite Abel discrepancies

This module converts the exact finite Abel identity into a uniform analytic
bound.  It concerns prime arithmetic only; no moving-weight substitution,
limit, or energy comparison is made here.
-/

namespace RHClose.PolyaPrimeAbelBound

open MeasureTheory Filter Set Asymptotics
open scoped ArithmeticFunction BigOperators Topology
open RHClose.PolyaPrimeAbel RHClose.PolyaPrimeNumberTheorem

/-- A pointwise `psi-t` estimate on `(a,b]` bounds the exact finite Abel
discrepancy by the corresponding weighted derivative integral. -/
theorem primeAbelDiscrepancy_le_of_psi_bound {C a b : ℝ} (hC : 0 ≤ C)
    (ha : 1 < a) (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfa : f a = 0) (hfb : f b = 0)
    (hpsi : ∀ t ∈ Set.Ioc a b,
      |Chebyshev.psi t - t| ≤ C * t / Real.log t ^ 2) :
    |primeAbelDiscrepancy f a b| ≤
      C / Real.log a ^ 2 * ∫ t in Set.Ioc a b, t * |deriv f t| := by
  have hloga : 0 < Real.log a := Real.log_pos ha
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha.le
  have hderivInt : IntegrableOn (deriv f) (Set.Icc a b) :=
    hf.continuous_deriv_one.integrableOn_Icc
  have hpsiInt : IntegrableOn
      (fun t : ℝ => deriv f t * Chebyshev.psi t) (Set.Icc a b) := by
    simpa only [Chebyshev.psi_eq_sum_Icc] using
      (integrableOn_mul_sum_Icc
        (c := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ))
        ha0 hderivInt)
  have htderivInt : IntegrableOn (fun t : ℝ => t * deriv f t) (Set.Icc a b) :=
    continuous_id.mul hf.continuous_deriv_one |>.integrableOn_Icc
  have herrInt : IntegrableOn
      (fun t : ℝ => deriv f t * (Chebyshev.psi t - t)) (Set.Ioc a b) := by
    have hsub := hpsiInt.sub htderivInt
    have := IntegrableOn.mono_set hsub Set.Ioc_subset_Icc_self
    convert this using 1
    funext t
    simp only [Pi.sub_apply]
    ring_nf
  have hmajorInt : IntegrableOn
      (fun t : ℝ => C / Real.log a ^ 2 * (t * |deriv f t|)) (Set.Ioc a b) := by
    have hbase : IntegrableOn (fun t : ℝ => t * |deriv f t|) (Set.Icc a b) :=
      (continuous_id.mul hf.continuous_deriv_one.abs).integrableOn_Icc
    exact (hbase.mono_set Set.Ioc_subset_Icc_self).const_mul _
  rw [primeAbelDiscrepancy_eq hf ha0 hab hfa hfb, abs_neg]
  calc
    |∫ t in Set.Ioc a b, deriv f t * (Chebyshev.psi t - t)|
        ≤ ∫ t in Set.Ioc a b, |deriv f t * (Chebyshev.psi t - t)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioc a b,
        C / Real.log a ^ 2 * (t * |deriv f t|) := by
      apply setIntegral_mono_on herrInt.norm hmajorInt measurableSet_Ioc
      intro t ht
      have hat : a < t := ht.1
      have ht1 : 1 < t := lt_trans ha hat
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      have hlogt : 0 < Real.log t := Real.log_pos ht1
      have hlogle : Real.log a ≤ Real.log t :=
        Real.strictMonoOn_log.monotoneOn
          (show a ∈ Set.Ioi 0 by exact lt_trans zero_lt_one ha)
          (show t ∈ Set.Ioi 0 by exact ht0) hat.le
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |deriv f t| * |Chebyshev.psi t - t|
            ≤ |deriv f t| * (C * t / Real.log t ^ 2) :=
          mul_le_mul_of_nonneg_left (hpsi t ht) (abs_nonneg _)
        _ ≤ C / Real.log a ^ 2 * (t * |deriv f t|) := by
          have hsqa : 0 < Real.log a ^ 2 := sq_pos_of_pos hloga
          have hsqt : 0 < Real.log t ^ 2 := sq_pos_of_pos hlogt
          have hsq : Real.log a ^ 2 ≤ Real.log t ^ 2 := by nlinarith
          have hinv : 1 / Real.log t ^ 2 ≤ 1 / Real.log a ^ 2 :=
            one_div_le_one_div_of_le hsqa hsq
          calc
            |deriv f t| * (C * t / Real.log t ^ 2)
                = (C * t * |deriv f t|) * (1 / Real.log t ^ 2) := by ring
            _ ≤ (C * t * |deriv f t|) * (1 / Real.log a ^ 2) := by
              exact mul_le_mul_of_nonneg_left hinv
                (mul_nonneg (mul_nonneg hC ht0.le) (abs_nonneg _))
            _ = C / Real.log a ^ 2 * (t * |deriv f t|) := by ring
    _ = C / Real.log a ^ 2 * ∫ t in Set.Ioc a b, t * |deriv f t| := by
      rw [integral_const_mul]

/-- The audited quantitative PNT supplies constants uniform in the interval
and the test function. -/
theorem exists_uniform_primeAbelDiscrepancy_bound :
    ∃ C > 0, ∃ A > 1, ∀ a ≥ A, ∀ b ≥ a, ∀ f : ℝ → ℝ,
      ContDiff ℝ 1 f → f a = 0 → f b = 0 →
      |primeAbelDiscrepancy f a b| ≤
        C / Real.log a ^ 2 * ∫ t in Set.Ioc a b, t * |deriv f t| := by
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.1 psi_sub_id_isBigO
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1 hbound
  let A : ℝ := max (A₀ + 1) 2
  have hA : 1 < A := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C, hC, A, hA, ?_⟩
  intro a haA b hba f hf hfa hfb
  apply primeAbelDiscrepancy_le_of_psi_bound hC.le (hA.trans_le haA) hba hf hfa hfb
  intro t ht
  have htA₀ : A₀ ≤ t := le_trans (le_trans (le_add_of_nonneg_right zero_le_one)
    (le_max_left _ _)) (le_trans haA ht.1.le)
  have hb := hA₀ t htA₀
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs] at hb
  have ht1 : 1 < t := lt_trans (hA.trans_le haA) ht.1
  rw [abs_of_pos (div_pos (lt_trans zero_lt_one ht1) (sq_pos_of_pos (Real.log_pos ht1)))] at hb
  convert hb using 1
  ring

#print axioms primeAbelDiscrepancy_le_of_psi_bound
#print axioms exists_uniform_primeAbelDiscrepancy_bound

end RHClose.PolyaPrimeAbelBound
