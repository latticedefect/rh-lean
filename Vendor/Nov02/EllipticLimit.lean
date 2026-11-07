-- VENDORED from intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean@301053b6 (whole file; commit 301053b6, the order-n elliptic term of a triangle group: ellipticKernel_limit (Parts A-C, canonical), its Fourier pair and image-sum forms (Parts D-E)): the module laid out at Gate A as Plans.Nov02.EllipticLimit, minus the
-- declarations frozen in ['Def_RH_Triangle_EllipticLimit'], namespaces {'RH.Plans.RHCurves': 'RH.RHCurves', 'RH.Plans.Horn': 'RH.Horn', 'RH.Plans.HornWick': 'RH.HornWick', 'RH.Plans.SheetSwap': 'RH.SheetSwap', 'RH.Plans.StepanovChase': 'RH.StepanovChase', 'RH.Plans.Screw': 'RH.Screw', 'RH.Plans.Companion': 'RH.Companion', 'RH.Plans.TriangleFamily': 'RH.TriangleFamily', 'RH.Plans.TriangleGeometric': 'RH.TriangleGeometric'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit41. Do not edit; regenerate.
import Mathlib
import Vendor.P2M.Theorems.Thm_Zeta23_DigammaSeries_hasSum_digamma_series
import Definitions.Def_RH_Triangle_EllipticLimit

open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- Riemann sums of a function continuous on `[0,1]` converge to its integral. -/
lemma riemann_sum_tendsto_vendored {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, φ (((k : ℝ) + 1) / n)) atTop
      (𝓝 (∫ x in (0:ℝ)..1, φ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by
    have : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have : (N:ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  have hnδ : 1 / (n : ℝ) < δ := by
    have : (N:ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have hmem : ∀ x ∈ Icc (0:ℝ) 1, True := fun _ _ => trivial
  -- split the integral
  have hcont : ∀ k < n, IntervalIntegrable φ volume ((k:ℝ) / n) (((k+1:ℕ):ℝ) / n) := by
    intro k hk'
    apply ContinuousOn.intervalIntegrable
    apply hφ.mono
    rw [uIcc_of_le (by gcongr; linarith)]
    intro x hx
    refine ⟨le_trans (by positivity) hx.1, le_trans hx.2 ?_⟩
    rw [div_le_one hn0]
    exact_mod_cast hk'
  have hsplit : ∫ x in (0:ℝ)..1, φ x
      = ∑ k ∈ Finset.range n, ∫ x in ((k:ℝ) / n)..(((k+1:ℕ):ℝ) / n), φ x := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := φ) (μ := volume)
      (a := fun k : ℕ => (k:ℝ) / n) (n := n) hcont
    simp only [Nat.cast_zero, zero_div] at this
    rw [this, div_self hn0.ne']
  have hconst : ∀ k ∈ Finset.range n, ∫ _ in ((k:ℝ) / n)..(((k+1:ℕ):ℝ) / n), φ (((k:ℝ) + 1) / n)
      = (1 / (n:ℝ)) * φ (((k:ℝ) + 1) / n) := by
    intro k _
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    push_cast
    field_simp
    ring
  have hdiff : ∀ k ∈ Finset.range n,
      |(∫ x in ((k:ℝ) / n)..(((k+1:ℕ):ℝ) / n), φ x) - (1 / (n:ℝ)) * φ (((k:ℝ) + 1) / n)|
        ≤ (ε / 2) * (1 / n) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    rw [← hconst k hk, ← intervalIntegral.integral_sub (hcont k hk') intervalIntegrable_const]
    have hle : (k:ℝ) / n ≤ (((k+1:ℕ):ℝ) / n) := by gcongr; push_cast; linarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k:ℝ) / n)
      (b := (((k+1:ℕ):ℝ) / n)) (C := ε / 2) (f := fun x => φ x - φ (((k:ℝ) + 1) / n)) ?_
    · rw [Real.norm_eq_abs] at this
      refine this.trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith : 0 ≤ (((k+1:ℕ):ℝ) / n) - (k:ℝ) / n)]
      push_cast
      field_simp
      ring
    · intro x hx
      rw [uIoc_of_le hle] at hx
      have hx1 : x ∈ Icc (0:ℝ) 1 := by
        refine ⟨le_trans (by positivity) hx.1.le, le_trans hx.2 ?_⟩
        rw [div_le_one hn0]
        push_cast
        exact_mod_cast hk'
      have hy1 : ((k:ℝ) + 1) / n ∈ Icc (0:ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hn0]
        exact_mod_cast hk'
      have := hu x hx1 (((k:ℝ) + 1) / n) hy1 (by
        rw [Real.dist_eq, abs_lt]
        have h1 : x ≤ ((k:ℝ) + 1) / n := by have := hx.2; push_cast at this; exact this
        have h2 : ((k:ℝ) + 1) / n - 1 / n = (k:ℝ) / n := by field_simp; ring
        have h3 : (k:ℝ) / n < x := hx.1
        constructor <;> linarith)
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact this.le
  rw [Real.dist_eq, hsplit, Finset.mul_sum, abs_sub_comm]
  rw [← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  refine lt_of_le_of_lt (Finset.sum_le_sum hdiff) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (n:ℝ) * (ε / 2 * (1 / n)) = ε / 2 := by field_simp
  rw [this]; linarith

/-! ### Part A : the `r = 0` constant -/




lemma cot_sub_inv_bound_vendored {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |cos x / sin x - 1 / x| ≤ 2 * x / 3 := by
  have hs1 := Real.sin_le hx0.le
  have hs2 := Real.sin_gt_sub_cube hx0
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have hc2 := Real.cos_le_one x
  have hspos : 0 < sin x := by nlinarith [sq_nonneg x]
  have : cos x / sin x - 1 / x = (x * cos x - sin x) / (x * sin x) := by field_simp
  rw [this, abs_div, abs_of_pos (by positivity : 0 < x * sin x), div_le_iff₀ (by positivity)]
  have hn : |x * cos x - sin x| ≤ x^3 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, pow_pos hx0 3]
  have hd : (3/4) * x^2 ≤ x * sin x := by nlinarith [sq_nonneg x]
  calc |x * cos x - sin x| ≤ x^3/2 := hn
    _ ≤ 2 * x / 3 * ((3/4) * x^2) := by nlinarith [pow_pos hx0 3]
    _ ≤ 2 * x / 3 * (x * sin x) := by gcongr

lemma phiA_continuousOn_vendored : ContinuousOn phiA (Icc 0 1) := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with h0 | hpos
  · subst h0
    have h0 : phiA 0 = 0 := by simp [phiA]
    rw [ContinuousWithinAt, h0]
    apply squeeze_zero_norm' (a := fun u => π * u / 3)
    · filter_upwards [inter_mem_nhdsWithin (Icc 0 1) (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with v hv
      rcases eq_or_lt_of_le hv.1.1 with hv0 | hvpos
      · subst hv0; simp [phiA]
      · have := cot_sub_inv_bound_vendored (x := π * v / 2) (by positivity) (by
          have h4 := Real.pi_lt_four; have h5 : v < 1/2 := hv.2; nlinarith)
        have e : phiA v = cos (π*v/2) / sin (π*v/2) - 1 / (π*v/2) := by
          simp [phiA, hvpos.ne']
        rw [e, Real.norm_eq_abs]; refine this.trans (le_of_eq ?_); ring
    · have : Tendsto (fun u : ℝ => π * u / 3) (𝓝[Icc 0 1] 0) (𝓝 (π * 0 / 3)) :=
        ((continuous_const.mul continuous_id).div_const 3).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using this
  · have hne : u ≠ 0 := hpos.ne'
    have hsin : sin (π*u/2) ≠ 0 := by
      apply ne_of_gt; apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have := hu.2; nlinarith [Real.pi_pos]
    have : ContinuousAt phiA u := by
      have h1 : ContinuousAt (fun u : ℝ => cos (π*u/2) / sin (π*u/2) - 2/(π*u)) u := by
        apply ContinuousAt.sub
        · exact ContinuousAt.div (by fun_prop) (by fun_prop) hsin
        · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
      apply h1.congr
      filter_upwards [isOpen_ne.mem_nhds hne] with v hv
      simp [phiA, hv]
    exact this.continuousWithinAt

lemma integral_phiA_vendored : ∫ u in (0:ℝ)..1, phiA u = (2/π) * log (2/π) := by
  have hcont : ContinuousOn (fun u : ℝ => (2/π) * log (sinc (π*u/2))) (Icc 0 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log
    · exact (Real.continuous_sinc.comp (by fun_prop)).continuousOn
    · intro u hu
      rcases eq_or_lt_of_le hu.1 with h0 | hpos
      · subst h0; simp [Real.sinc_zero]
      · rw [Real.sinc_of_ne_zero (by positivity)]
        apply ne_of_gt; apply div_pos
        · apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
          have := hu.2; nlinarith [Real.pi_pos]
        · positivity
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun u : ℝ => (2/π) * log (sinc (π*u/2)))
    (f' := phiA) zero_le_one hcont ?_ (phiA_continuousOn_vendored.intervalIntegrable_of_Icc zero_le_one)
  · rw [this]
    simp only [mul_zero, zero_div, Real.sinc_zero, Real.log_one]
    rw [Real.sinc_of_ne_zero (by positivity)]
    have : sin (π * 1 / 2) / (π * 1 / 2) = 2 / π := by
      rw [mul_one, Real.sin_pi_div_two]; field_simp
    rw [this]; ring
  · intro u hu
    have hpos : 0 < u := hu.1
    have hsin : 0 < sin (π*u/2) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have := hu.2; nlinarith [Real.pi_pos]
    have e : (fun u : ℝ => (2/π) * log (sinc (π*u/2))) =ᶠ[𝓝 u]
        (fun u : ℝ => (2/π) * (log (sin (π*u/2)) - log (π*u/2))) := by
      filter_upwards [Ioo_mem_nhds hpos (by linarith [hu.2] : u < 2)] with v hv
      have : 0 < sin (π*v/2) := by
        apply Real.sin_pos_of_pos_of_lt_pi (by have := hv.1; positivity)
        have := hv.2; nlinarith [Real.pi_pos]
      have hv0 : 0 < v := hv.1
      rw [Real.sinc_of_ne_zero (by positivity), Real.log_div this.ne' (by positivity)]
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    have h1 : HasDerivAt (fun u : ℝ => sin (π*u/2)) (cos (π*u/2) * (π/2)) u := by
      have := ((hasDerivAt_id u).const_mul (π/2)).sin
      convert this using 2 <;> simp [mul_comm, mul_div_assoc]
    have h2 : HasDerivAt (fun u : ℝ => π*u/2) (π/2) u := by
      have := ((hasDerivAt_id u).const_mul π).div_const 2
      simpa using this
    have h3 := (h1.log hsin.ne').sub (h2.log (by positivity))
    have h4 := h3.const_mul (2/π)
    refine (h4 : HasDerivAt (fun u : ℝ => (2/π) * (log (sin (π*u/2)) - log (π*u/2))) _ u).congr_deriv ?_
    simp only [phiA, if_neg hpos.ne']
    field_simp

lemma cot_sum_zero_vendored (n : ℕ) : ∑ k ∈ Finset.Ioo 0 n, cos (π*k/n) / sin (π*k/n) = 0 := by
  have h : ∑ k ∈ Finset.Ioo 0 n, cos (π*k/n) / sin (π*k/n)
      = ∑ k ∈ Finset.Ioo 0 n, cos (π*((n-k : ℕ):ℝ)/n) / sin (π*((n-k : ℕ):ℝ)/n) := by
    apply Finset.sum_nbij' (fun k => n - k) (fun k => n - k)
    · intro k hk; simp only [Finset.mem_Ioo] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Ioo] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Ioo] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Ioo] at hk ⊢; omega
    · intro k hk
      simp only [Finset.mem_Ioo] at hk
      have : n - (n - k) = k := by omega
      rw [this]
  have h2 : ∀ k ∈ Finset.Ioo 0 n, cos (π*((n-k : ℕ):ℝ)/n) / sin (π*((n-k : ℕ):ℝ)/n)
      = -(cos (π*k/n) / sin (π*k/n)) := by
    intro k hk
    simp only [Finset.mem_Ioo] at hk
    have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (π*((n-k : ℕ):ℝ)/n) = π - π*k/n := by
      rw [Nat.cast_sub hk.2.le]; field_simp
    rw [this, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]
  rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib] at h
  linarith

lemma csc_sum_eq_vendored (n : ℕ) : ∑ k ∈ Finset.Ioo 0 n, 1 / sin (π*k/n)
    = ∑ k ∈ Finset.Ioo 0 n, cos (π*k/(2*n)) / sin (π*k/(2*n)) := by
  have : ∀ k ∈ Finset.Ioo 0 n, 1 / sin (π*k/n)
      = cos (π*k/(2*n)) / sin (π*k/(2*n)) - cos (π*k/n) / sin (π*k/n) := by
    intro k hk
    simp only [Finset.mem_Ioo] at hk
    have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk.1
    have hkn : (k:ℝ) < n := by exact_mod_cast hk.2
    have hx : π*k/n = 2 * (π*k/(2*n)) := by field_simp
    have hs1 : 0 < sin (π*k/(2*n)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hc1 : 0 < cos (π*k/(2*n)) := by
      apply Real.cos_pos_of_mem_Ioo; constructor
      · have : 0 < π*k/(2*n) := by positivity
        linarith [Real.pi_pos]
      · rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    rw [hx, Real.sin_two_mul, Real.cos_two_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, cot_sum_zero_vendored, sub_zero]

lemma sum_Ioo_eq_range_vendored {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (_hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ioo 0 n, f k = ∑ i ∈ Finset.range (n-1), f (i+1) := by
  have : Finset.Ioo 0 n = Finset.Ico 1 n := by ext k; simp; omega
  rw [this, Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr (by simp) (fun i _ => by rw [add_comm])

lemma csc_sum_split_vendored (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ioo 0 n, 1 / sin (π*k/n)
      = (2 * n / π) * ((harmonic n : ℝ) - 1 / n) + n * ((1 / (n:ℝ)) * ∑ k ∈ Finset.range n, phiA (((k : ℝ) + 1) / n)) + 2 / π := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [csc_sum_eq_vendored]
  have h1 : ∀ k ∈ Finset.Ioo 0 n, cos (π*k/(2*n)) / sin (π*k/(2*n))
      = phiA ((k:ℝ)/n) + (2 * n / π) * (1 / (k:ℝ)) := by
    intro k hk
    simp only [Finset.mem_Ioo] at hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk.1
    have : (k:ℝ)/n ≠ 0 := by positivity
    simp only [phiA, if_neg this]
    have e1 : π * ((k:ℝ)/n) / 2 = π*k/(2*n) := by field_simp
    rw [e1]
    field_simp
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ k ∈ Finset.Ioo 0 n, phiA ((k:ℝ)/n) = n * ((1 / (n:ℝ)) * ∑ k ∈ Finset.range n, phiA (((k : ℝ) + 1) / n)) + 2 / π := by
    rw [sum_Ioo_eq_range_vendored (fun k => phiA ((k:ℝ)/n)) n hn]
    have : ∑ k ∈ Finset.range n, phiA (((k : ℝ) + 1) / n)
        = ∑ i ∈ Finset.range (n-1), phiA (((i+1 : ℕ):ℝ)/n) + phiA 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [div_self (by positivity)]
    rw [this]
    have h1' : phiA 1 = -(2/π) := by
      simp [phiA, Real.pi_pos.ne']
    rw [h1']
    generalize ∑ i ∈ Finset.range (n-1), phiA (((i+1 : ℕ):ℝ)/n) = S
    field_simp
    ring
  have h3 : ∑ k ∈ Finset.Ioo 0 n, (1 / (k:ℝ)) = (harmonic n : ℝ) - 1 / n := by
    rw [sum_Ioo_eq_range_vendored (fun k => 1 / (k:ℝ)) n hn]
    have : (harmonic n : ℝ) = ∑ i ∈ Finset.range n, 1 / ((i:ℝ) + 1) := by
      simp [harmonic]
    rw [this]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    rw [Finset.sum_range_succ]
    simp
  rw [h3]
  linarith [h2]

/-- Part A: the `r = 0` limit, `(1/2n) ∑ 1/sin(πk/n) - log n / π → (γ + log 2 - log π)/π`. -/
lemma csc_mean_limit_vendored :
    Tendsto (fun n : ℕ => (1 / (2 * (n:ℝ))) * ∑ k ∈ Finset.Ioo 0 n, 1 / sin (π*k/n) - log n / π) atTop
      (𝓝 ((Real.eulerMascheroniConstant + log 2 - log π) / π)) := by
  have hR := riemann_sum_tendsto_vendored phiA_continuousOn_vendored
  rw [integral_phiA_vendored] at hR
  have h1 : Tendsto (fun n : ℕ => ((harmonic n : ℝ) - log n) / π
      + (1 / (n:ℝ)) * (∑ k ∈ Finset.range n, phiA (((k : ℝ) + 1) / n)) / 2) atTop
      (𝓝 (Real.eulerMascheroniConstant / π + (2 / π * log (2 / π)) / 2)) := by
    apply Tendsto.add
    · exact Real.tendsto_harmonic_sub_log.div_const π
    · exact hR.div_const 2
  have e : Real.eulerMascheroniConstant / π + (2 / π * log (2 / π)) / 2
      = (Real.eulerMascheroniConstant + log 2 - log π) / π := by
    rw [Real.log_div (by norm_num) Real.pi_pos.ne']
    field_simp
    ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [csc_sum_split_vendored n hn]
  field_simp
  ring

/-! ### Part B : the `r`-dependent part -/

lemma continuous_dslope_sinh_vendored : Continuous (dslope Real.sinh 0) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    exact continuousAt_dslope_same.2 Real.differentiableAt_sinh
  · exact (continuousAt_dslope_of_ne hx).2 Real.continuous_sinh.continuousAt

lemma dslope_sinh_mul_vendored (x : ℝ) : dslope Real.sinh 0 x * x = Real.sinh x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [dslope_of_ne _ hx, slope_def_field]; simp; field_simp







lemma sinc_pos_of_mem_vendored {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ π/2) : 0 < Real.sinc q := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp [Real.sinc_zero]
  · rw [Real.sinc_of_ne_zero h.ne']
    apply div_pos _ h
    apply Real.sin_pos_of_pos_of_lt_pi h
    linarith [Real.pi_pos]

lemma Hq_mul_sin_vendored (r : ℝ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ π/2) :
    Hq r q * sin q = Real.sinh (r*q) * Real.sinh (r*(π-q)) := by
  have hs := sinc_pos_of_mem_vendored h0 h1
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp
  · have hsin : sin q = Real.sinc q * q := by rw [Real.sinc_of_ne_zero h.ne']; field_simp
    rw [Hq, hsin]
    have := dslope_sinh_mul_vendored (r*q)
    field_simp
    rw [← this]; ring

lemma hh_mul_sin_vendored (r : ℝ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ π) :
    hh r p * sin p = Real.sinh (r*p) * Real.sinh (r*(π-p)) := by
  unfold hh
  rcases le_total p (π - p) with h | h
  · rw [min_eq_left h]; exact Hq_mul_sin_vendored r h0 (by linarith)
  · rw [min_eq_right h]
    have := Hq_mul_sin_vendored r (q := π - p) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at this
    rw [this]; simp; ring

lemma hh_continuousOn_vendored (r : ℝ) : ContinuousOn (hh r) (Icc 0 π) := by
  unfold hh
  have hmin : ContinuousOn (fun p : ℝ => min p (π - p)) (Icc 0 π) := by fun_prop
  refine ContinuousOn.comp (g := Hq r) (t := Icc 0 (π/2)) ?_ hmin ?_
  · unfold Hq
    apply ContinuousOn.div
    · exact ((continuous_const.mul (continuous_dslope_sinh_vendored.comp (by fun_prop))).mul
        (Real.continuous_sinh.comp (by fun_prop))).continuousOn
    · exact Real.continuous_sinc.continuousOn
    · intro q hq; exact (sinc_pos_of_mem_vendored hq.1 hq.2).ne'
  · intro p hp
    refine ⟨le_min hp.1 (by linarith [hp.2]), ?_⟩
    have := min_le_left p (π - p); have := min_le_right p (π - p)
    linarith

lemma bn_eq_vendored (r : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n,
        Real.sinh (r*(π*k/n)) * Real.sinh (r*(π - π*k/n)) / sin (π*k/n)
      = (1 / (n:ℝ)) * ∑ k ∈ Finset.range n, hh r (π * (((k:ℝ) + 1) / n)) - (1 / (n:ℝ)) * hh r π := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ k ∈ Finset.Ioo 0 n, Real.sinh (r*(π*k/n)) * Real.sinh (r*(π - π*k/n)) / sin (π*k/n)
      = hh r (π * (((k:ℝ)) / n)) := by
    intro k hk
    simp only [Finset.mem_Ioo] at hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk.1
    have hkn : (k:ℝ) < n := by exact_mod_cast hk.2
    have hp : 0 < π*k/n := by positivity
    have hp2 : π*k/n < π := by
      rw [div_lt_iff₀ hn0]; nlinarith [Real.pi_pos]
    have hsin : 0 < sin (π*k/n) := Real.sin_pos_of_pos_of_lt_pi hp hp2
    have := hh_mul_sin_vendored r hp.le hp2.le
    rw [mul_div_assoc'] at *
    rw [div_eq_iff hsin.ne', ← this]
    rw [mul_div_assoc]
  rw [Finset.sum_congr rfl h1]
  rw [sum_Ioo_eq_range_vendored (fun k => hh r (π * (((k:ℝ)) / n))) n hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [div_self (by positivity), mul_one]
  ring

lemma bn_limit_vendored (r : ℝ) :
    Tendsto (fun n : ℕ => (1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n,
        Real.sinh (r*(π*k/n)) * Real.sinh (r*(π - π*k/n)) / sin (π*k/n)) atTop
      (𝓝 ((1/π) * ∫ p in (0:ℝ)..π, hh r p)) := by
  have hψ : ContinuousOn (fun u : ℝ => hh r (π * u)) (Icc 0 1) := by
    apply (hh_continuousOn_vendored r).comp (by fun_prop)
    intro u hu
    exact ⟨by have := hu.1; positivity, by have := hu.2; nlinarith [Real.pi_pos]⟩
  have hR := riemann_sum_tendsto_vendored hψ
  have hint : ∫ u in (0:ℝ)..1, hh r (π * u) = (1/π) * ∫ p in (0:ℝ)..π, hh r p := by
    rw [intervalIntegral.integral_comp_mul_left (fun p => hh r p) Real.pi_pos.ne']
    simp
  rw [hint] at hR
  have h0 : Tendsto (fun n : ℕ => (1 / (n:ℝ)) * hh r π) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).mul_const (hh r π)
    simpa using this
  have := hR.sub h0
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [bn_eq_vendored r n hn]

lemma E_eq_vendored (r p : ℝ) : Real.sinh (r*p) * Real.sinh (r*(π-p)) = (Real.cosh (π*r) - Real.cosh (r*(π-2*p)))/2 := by
  have h1 := Real.cosh_add (r*p) (r*(π-p))
  have h2 := Real.cosh_sub (r*p) (r*(π-p))
  have e1 : r*p + r*(π-p) = π*r := by ring
  have e2 : r*p - r*(π-p) = -(r*(π-2*p)) := by ring
  rw [e1] at h1
  rw [e2, Real.cosh_neg] at h2
  linarith

lemma integral_E_sin_odd_vendored (r : ℝ) (n : ℕ) (hn : Odd n) :
    ∫ p in (0:ℝ)..π, Real.sinh (r*p) * Real.sinh (r*(π-p)) * sin ((n:ℝ) * p)
      = 4 * r^2 * Real.cosh (π*r) / ((n:ℝ) * ((n:ℝ)^2 + 4*r^2)) := by
  have hk0 : 0 < (n:ℝ) := by
    have : 0 < n := hn.pos
    exact_mod_cast this
  generalize hk : (n:ℝ) = k at hk0
  have hs : sin (k*π) = 0 := by rw [← hk]; exact Real.sin_nat_mul_pi _
  have hc : cos (k*π) = -1 := by
    rw [← hk, Real.cos_nat_mul_pi]
    exact hn.neg_one_pow
  have hden : 0 < 4*r^2 + k^2 := by positivity
  let F : ℝ → ℝ := fun p => (1/2) * (-(Real.cosh (π*r)) * cos (k*p) / k
      - (-2*r * Real.sinh (r*(π-2*p)) * sin (k*p) - k * Real.cosh (r*(π-2*p)) * cos (k*p)) / (4*r^2 + k^2))
  have hderiv : ∀ p ∈ uIcc (0:ℝ) π, HasDerivAt F
      (Real.sinh (r*p) * Real.sinh (r*(π-p)) * sin (k * p)) p := by
    intro p _
    have hin : HasDerivAt (fun p : ℝ => r*(π-2*p)) (-2*r) p := by
      have h : HasDerivAt (fun p : ℝ => 2*p) 2 p := by simpa using (hasDerivAt_id p).const_mul 2
      exact ((h.const_sub π).const_mul r).congr_deriv (by ring)
    have hk1 : HasDerivAt (fun p : ℝ => k*p) k p := by
      simpa using (hasDerivAt_id p).const_mul k
    have hs := hin.sinh
    have hc := hin.cosh
    have hsin := hk1.sin
    have hcos := hk1.cos
    have := (((hcos.const_mul (-(Real.cosh (π*r)))).div_const k).sub
      ((((hs.const_mul (-2*r)).mul hsin).sub ((hc.const_mul k).mul hcos)).div_const (4*r^2+k^2))).const_mul (1/2)
    refine this.congr_deriv ?_
    rw [E_eq_vendored]
    field_simp
    ring
  have hint : IntervalIntegrable (fun p : ℝ => Real.sinh (r*p) * Real.sinh (r*(π-p)) * sin (k * p)) volume 0 π := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have e1 : r*(π - 2*π) = -(π*r) := by ring
  simp only [F, hs, hc, mul_zero, sub_zero, Real.cos_zero, Real.sin_zero, e1, Real.cosh_neg, Real.sinh_neg]
  field_simp
  ring

lemma sin_sq_sub_sin_sq'_vendored (A B : ℝ) : sin A ^ 2 - sin B ^ 2 = sin (A + B) * sin (A - B) := by
  rw [Real.sin_add, Real.sin_sub]
  have h1 := Real.sin_sq_add_cos_sq A
  have h2 := Real.sin_sq_add_cos_sq B
  have : cos A ^ 2 = 1 - sin A ^ 2 := by linarith
  have h3 : cos B ^ 2 = 1 - sin B ^ 2 := by linarith
  calc sin A ^ 2 - sin B ^ 2 = sin A ^ 2 * (cos B ^ 2 + sin B ^ 2) - sin B ^ 2 * (cos A ^ 2 + sin A ^ 2) := by
        rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq]; ring
    _ = _ := by ring

lemma dirichlet_sin_vendored (p : ℝ) (M : ℕ) :
    sin p * ∑ j ∈ Finset.range M, sin (((2*j+1:ℕ):ℝ) * p) = sin ((M:ℝ) * p) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h := sin_sq_sub_sin_sq'_vendored (((M+1:ℕ):ℝ) * p) ((M:ℝ) * p)
    have e1 : ((M+1:ℕ):ℝ) * p + (M:ℝ) * p = ((2*M+1:ℕ):ℝ) * p := by push_cast; ring
    have e2 : ((M+1:ℕ):ℝ) * p - (M:ℝ) * p = p := by push_cast; ring
    rw [e1, e2] at h
    linarith [mul_comm (sin p) (sin (((2*M+1:ℕ):ℝ) * p))]

lemma integral_hh_sin_sq_vendored (r : ℝ) (M : ℕ) :
    ∫ p in (0:ℝ)..π, hh r p * sin ((M:ℝ) * p) ^ 2
      = ∑ j ∈ Finset.range M, 4 * r^2 * Real.cosh (π*r) /
          (((2*j+1:ℕ):ℝ) * (((2*j+1:ℕ):ℝ)^2 + 4*r^2)) := by
  have h1 : ∫ p in (0:ℝ)..π, hh r p * sin ((M:ℝ) * p) ^ 2
      = ∫ p in (0:ℝ)..π, ∑ j ∈ Finset.range M,
          Real.sinh (r*p) * Real.sinh (r*(π-p)) * sin (((2*j+1:ℕ):ℝ) * p) := by
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le Real.pi_pos.le] at hp
    simp only
    have h := hh_mul_sin_vendored r hp.1 hp.2
    calc hh r p * sin ((M:ℝ) * p) ^ 2
        = (hh r p * sin p) * ∑ j ∈ Finset.range M, sin (((2*j+1:ℕ):ℝ) * p) := by
          rw [← dirichlet_sin_vendored]; ring
      _ = _ := by rw [h, Finset.mul_sum]
  rw [h1, intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    exact integral_E_sin_odd_vendored r (2*j+1) ⟨j, rfl⟩
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop

lemma riemann_lebesgue_cos_vendored {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 π)) :
    Tendsto (fun M : ℕ => ∫ p in (0:ℝ)..π, h p * cos (2 * (M:ℝ) * p)) atTop (𝓝 0) := by
  let f : ℝ → ℂ := (Ioc 0 π).indicator (fun v => (h v : ℂ))
  have hRL := Real.tendsto_integral_exp_smul_cocompact f
  have hg : Tendsto (fun M : ℕ => (M:ℝ) / π) atTop (cocompact ℝ) := by
    have : Tendsto (fun M : ℕ => (M:ℝ) / π) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const Real.pi_pos
    exact this.mono_right atTop_le_cocompact
  have h2 := (Complex.continuous_re.tendsto 0).comp (hRL.comp hg)
  simp only [Complex.zero_re] at h2
  refine h2.congr (fun M => ?_)
  simp only [Function.comp]
  have hc1 : ContinuousOn (fun p => h p * cos (2 * (M:ℝ) * p)) (Icc 0 π) :=
    hh.mul (by fun_prop : Continuous (fun p : ℝ => cos (2 * (M:ℝ) * p))).continuousOn
  have hc2 : ContinuousOn (fun p => -(h p * sin (2 * (M:ℝ) * p))) (Icc 0 π) :=
    (hh.mul (by fun_prop : Continuous (fun p : ℝ => sin (2 * (M:ℝ) * p))).continuousOn).neg
  have i1 : IntervalIntegrable (fun v : ℝ => (((h v * cos (2 * (M:ℝ) * v) : ℝ) : ℂ))) volume 0 π :=
    (Complex.continuous_ofReal.comp_continuousOn hc1).intervalIntegrable_of_Icc Real.pi_pos.le
  have i2 : IntervalIntegrable (fun v : ℝ => (((-(h v * sin (2 * (M:ℝ) * v)) : ℝ) : ℂ)) * Complex.I) volume 0 π :=
    ((Complex.continuous_ofReal.comp_continuousOn hc2).mul continuousOn_const).intervalIntegrable_of_Icc Real.pi_pos.le
  have e : (fun v : ℝ => (𝐞 (-(v * ((M:ℝ)/π))) : Circle) • f v)
      = (Ioc 0 π).indicator (fun v : ℝ => ((h v * cos (2 * (M:ℝ) * v) : ℝ) : ℂ) + ((-(h v * sin (2 * (M:ℝ) * v)) : ℝ) : ℂ) * Complex.I) := by
    funext v
    by_cases hv : v ∈ Ioc 0 π
    · simp only [f, Set.indicator_of_mem hv]
      rw [Circle.smul_def, Real.fourierChar_apply]
      have e : (2 * π * (-(v * ((M:ℝ)/π))) : ℝ) = -(2 * (M:ℝ) * v) := by field_simp
      rw [e, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, smul_eq_mul]
      push_cast
      ring
    · simp [f, Set.indicator_of_notMem hv]
  rw [e, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  simp

/-- The sine-series evaluation: `∫_0^π hh = cosh(πr) · ∑_j r²/((j+½)((j+½)²+r²))`. -/
lemma integral_hh_vendored (r S : ℝ)
    (hS : HasSum (fun j : ℕ => r^2 / (((j:ℝ) + 1/2) * (((j:ℝ) + 1/2)^2 + r^2))) S) :
    ∫ p in (0:ℝ)..π, hh r p = Real.cosh (π*r) * S := by
  set I := ∫ p in (0:ℝ)..π, hh r p with hI
  have hcont := hh_continuousOn_vendored r
  have hRL := riemann_lebesgue_cos_vendored hcont
  -- left side: ∫ hh sin² = I/2 - (1/2) ∫ hh cos(2Mp)
  have hL : ∀ M : ℕ, ∫ p in (0:ℝ)..π, hh r p * sin ((M:ℝ) * p) ^ 2
      = I / 2 - (1/2) * ∫ p in (0:ℝ)..π, hh r p * cos (2 * (M:ℝ) * p) := by
    intro M
    have hc1 : IntervalIntegrable (hh r) volume 0 π := hcont.intervalIntegrable_of_Icc Real.pi_pos.le
    have hc2 : IntervalIntegrable (fun p => hh r p * cos (2 * (M:ℝ) * p)) volume 0 π :=
      (hcont.mul (by fun_prop : Continuous (fun p : ℝ => cos (2 * (M:ℝ) * p))).continuousOn).intervalIntegrable_of_Icc Real.pi_pos.le
    have : ∀ p : ℝ, hh r p * sin ((M:ℝ) * p) ^ 2 = hh r p / 2 - (1/2) * (hh r p * cos (2 * (M:ℝ) * p)) := by
      intro p
      rw [Real.sin_sq_eq_half_sub, show 2 * ((M:ℝ) * p) = 2 * (M:ℝ) * p by ring]
      ring
    simp_rw [this]
    rw [intervalIntegral.integral_sub (hc1.div_const 2) (hc2.const_mul _),
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  have hlim1 : Tendsto (fun M : ℕ => I / 2 - (1/2) * ∫ p in (0:ℝ)..π, hh r p * cos (2 * (M:ℝ) * p)) atTop
      (𝓝 (I / 2 - (1/2) * 0)) := tendsto_const_nhds.sub (hRL.const_mul _)
  have hlim2 : Tendsto (fun M : ℕ => ∫ p in (0:ℝ)..π, hh r p * sin ((M:ℝ) * p) ^ 2) atTop
      (𝓝 (Real.cosh (π*r) / 2 * S)) := by
    simp_rw [integral_hh_sin_sq_vendored]
    have := (hS.tendsto_sum_nat).const_mul (Real.cosh (π*r) / 2)
    refine this.congr (fun M => ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj : (0:ℝ) < (j:ℝ) + 1/2 := by positivity
    push_cast
    field_simp
    ring
  have := tendsto_nhds_unique hlim2 (by simpa [hL] using hlim1)
  linarith

/-! ### Part C : the digamma series -/

lemma re_inv_ofReal_add_vendored (a r : ℝ) : (1 / ((a:ℂ) + r * Complex.I)).re = a / (a^2 + r^2) := by
  rw [one_div, Complex.inv_re]
  simp [Complex.normSq_apply]
  ring_nf

lemma digamma_re_series_vendored (r : ℝ) :
    HasSum (fun j : ℕ => r^2 / (((j:ℝ) + 1/2) * (((j:ℝ) + 1/2)^2 + r^2)))
      ((Complex.digamma ((1/2 : ℂ) + r * Complex.I)).re + 2 * Real.log 2 + Real.eulerMascheroniConstant) := by
  set z : ℂ := (1/2 : ℂ) + r * Complex.I with hz
  have hmem : ∀ w : ℂ, w.re = 1/2 → w ∈ Complex.integerComplement := by
    intro w hw ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp [hw] at this
    have h2 : (2 * n : ℝ) = 1 := by linarith
    have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega
  have hz1 : z ∈ Complex.integerComplement := hmem z (by simp [hz])
  have hz0 : (1/2 : ℂ) ∈ Complex.integerComplement := hmem _ (by simp)
  have hA := Zeta23.DigammaSeries.hasSum_digamma_series hz1
  have hB := Zeta23.DigammaSeries.hasSum_digamma_series hz0
  have hD := (hA.sub hB).mapL Complex.reCLM
  have hterm : ∀ n : ℕ, Complex.reCLM ((1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) - (1 / ((n : ℂ) + 1) - 1 / ((1/2:ℂ) + n + 1)))
      = r^2 / ((((n+1:ℕ):ℝ) + 1/2) * ((((n+1:ℕ):ℝ) + 1/2)^2 + r^2)) := by
    intro n
    have e1 : z + n + 1 = (((n:ℝ) + 3/2 : ℝ) : ℂ) + r * Complex.I := by
      rw [hz]; push_cast; ring
    have e2 : (1/2:ℂ) + n + 1 = (((n:ℝ) + 3/2 : ℝ) : ℂ) + (0:ℝ) * Complex.I := by
      push_cast; ring
    have h1 := re_inv_ofReal_add_vendored ((n:ℝ) + 3/2) r
    have h2 := re_inv_ofReal_add_vendored ((n:ℝ) + 3/2) 0
    rw [Complex.reCLM_apply, Complex.sub_re, Complex.sub_re, Complex.sub_re, e1, e2, h1, h2]
    simp only [Nat.cast_add, Nat.cast_one]
    have hpos : (0:ℝ) < (n:ℝ) + 3/2 := by positivity
    field_simp
    ring
  simp_rw [hterm] at hD
  have hv : Complex.reCLM (z.digamma + ↑Real.eulerMascheroniConstant + 1 / z - ((1 / 2 : ℂ).digamma + ↑Real.eulerMascheroniConstant + 1 / (1 / 2 : ℂ)))
      = ((Complex.digamma z).re - (Complex.digamma (1/2)).re) - r ^ 2 / ((((0:ℕ):ℝ) + 1/2) * ((((0:ℕ):ℝ) + 1/2)^2 + r^2)) := by
    have e1 : z = ((1/2:ℝ):ℂ) + r * Complex.I := by rw [hz]; push_cast; ring
    have h1 := re_inv_ofReal_add_vendored (1/2) r
    rw [← e1] at h1
    have h3 : (1 / (1/2 : ℂ)).re = 2 := by norm_num
    simp only [Complex.reCLM_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re, h1, h3]
    simp only [Nat.cast_zero, zero_add]
    have : (0:ℝ) < r^2 + 1/4 := by positivity
    field_simp
    ring
  rw [hv] at hD
  have hD' := (hasSum_nat_add_iff' 1 (f := fun j : ℕ => r^2 / (((j:ℝ) + 1/2) * (((j:ℝ) + 1/2)^2 + r^2)))
    (g := (Complex.digamma z).re - (Complex.digamma (1/2)).re)).mp (by simpa using hD)
  rw [Complex.digamma_one_half] at hD'
  have hl : (Complex.log 2).re = Real.log 2 := by rw [Complex.log_re]; simp
  have e : (Complex.digamma z).re + 2 * Real.log 2 + Real.eulerMascheroniConstant
      = (Complex.digamma z).re - (-2 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ)).re := by
    simp [hl]
    ring
  rw [e]
  exact hD'

/-! ### Assembly -/




lemma ellipticKernel_eq_vendored (n : ℕ) (r : ℝ) (hn : 1 ≤ n) :
    ellipticKernel n r
      = (1 / (2 * (n:ℝ))) * ∑ k ∈ Finset.Ioo 0 n, 1 / sin (π*k/n)
        - ((1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n,
            Real.sinh (r*(π*k/n)) * Real.sinh (r*(π - π*k/n)) / sin (π*k/n)) / Real.cosh (π*r) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < Real.cosh (π*r) := Real.cosh_pos _
  unfold ellipticKernel
  have h1 : ∀ k ∈ Finset.Ioo 0 n,
      Real.cosh ((π - 2 * π * k / n) * r) / (2 * n * Real.sin (π * k / n))
      = Real.cosh (π*r) * (1 / (2 * (n:ℝ)) * (1 / sin (π*k/n)))
        - (1 / (n:ℝ)) * (Real.sinh (r*(π*k/n)) * Real.sinh (r*(π - π*k/n)) / sin (π*k/n)) := by
    intro k hk
    simp only [Finset.mem_Ioo] at hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk.1
    have hkn : (k:ℝ) < n := by exact_mod_cast hk.2
    have hp : 0 < π*k/n := by positivity
    have hp2 : π*k/n < π := by rw [div_lt_iff₀ hn0]; nlinarith [Real.pi_pos]
    have hsin : 0 < sin (π*k/n) := Real.sin_pos_of_pos_of_lt_pi hp hp2
    have hE := E_eq_vendored r (π*k/n)
    have e : (π - 2 * π * k / n) * r = r * (π - 2 * (π*k/n)) := by ring
    have hcosh : Real.cosh ((π - 2 * π * k / n) * r)
        = Real.cosh (π*r) - 2 * (Real.sinh (r*(π*k/n)) * Real.sinh (r*(π - π*k/n))) := by
      rw [e, hE]; ring
    rw [hcosh]
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp

theorem ellipticKernel_limit_vendored (r : ℝ) :
    Tendsto (fun n : ℕ => ellipticKernel n r - Real.log n / π) atTop
      (𝓝 (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / π)) := by
  have hS := digamma_re_series_vendored r
  set S := (Complex.digamma ((1/2 : ℂ) + r * Complex.I)).re + 2 * Real.log 2 + Real.eulerMascheroniConstant
    with hSdef
  have hI := integral_hh_vendored r S hS
  have hb := bn_limit_vendored r
  rw [hI] at hb
  have hc : 0 < Real.cosh (π*r) := Real.cosh_pos _
  have hb' := hb.div_const (Real.cosh (π*r))
  have ha := csc_mean_limit_vendored
  have := ha.sub hb'
  have e : (Real.eulerMascheroniConstant + Real.log 2 - Real.log π) / π
        - 1 / π * (Real.cosh (π*r) * S) / Real.cosh (π*r)
      = -((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / π := by
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne', hSdef]
    field_simp
    ring
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ellipticKernel_eq_vendored n r hn]
  ring

/-! ### Part D : the Fourier pair of `cosh(ar)/cosh(πr)` -/




lemma logis_pos_vendored (r : ℝ) : 0 < logis r := by unfold logis; positivity
lemma logis_lt_one_vendored (r : ℝ) : logis r < 1 := by
  unfold logis
  rw [inv_lt_one₀ (by positivity)]
  have := Real.exp_pos (-(2*π*r)); linarith
lemma one_sub_logis_vendored (r : ℝ) : 1 - logis r = Real.exp (-(2*π*r)) * logis r := by
  unfold logis
  have : (0:ℝ) < 1 + Real.exp (-(2*π*r)) := by positivity
  field_simp; ring

lemma hasDerivAt_logis_vendored (r : ℝ) : HasDerivAt logis (2*π*(logis r * (1 - logis r))) r := by
  have h1 : HasDerivAt (fun r : ℝ => -(2*π*r)) (-(2*π)) r := by
    have : (fun r : ℝ => -(2*π*r)) = fun r : ℝ => (-(2*π)) * r := by ext; ring
    rw [this]
    simpa using (hasDerivAt_id r).const_mul (-(2*π))
  have h2 := (h1.exp).const_add 1
  have h3 := h2.inv (by positivity)
  refine h3.congr_deriv ?_
  rw [one_sub_logis_vendored]
  unfold logis
  have : (0:ℝ) < 1 + Real.exp (-(2*π*r)) := by positivity
  field_simp

lemma logis_strictMono_vendored : StrictMono logis := by
  intro a b hab
  unfold logis
  apply inv_strictAnti₀ (by positivity)
  have : Real.exp (-(2*π*b)) < Real.exp (-(2*π*a)) := by
    apply Real.exp_lt_exp.mpr; nlinarith [Real.pi_pos]
  linarith

lemma logis_image_vendored : logis '' univ = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨r, -, rfl⟩; exact ⟨logis_pos_vendored r, logis_lt_one_vendored r⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Real.log (x / (1 - x)) / (2*π), trivial, ?_⟩
    unfold logis
    have hx : 0 < x / (1 - x) := div_pos h0 (by linarith)
    have : -(2*π*(Real.log (x / (1 - x)) / (2*π))) = Real.log ((1-x)/x) := by
      rw [show (1-x)/x = (x/(1-x))⁻¹ by rw [inv_div], Real.log_inv]
      field_simp
    rw [this, Real.exp_log (div_pos (by linarith) h0)]
    field_simp
    ring

lemma cpow_logis_vendored (s : ℂ) (r : ℝ) :
    (((logis r:ℝ):ℂ)^(s-1) * (1 - ((logis r:ℝ):ℂ))^(-s)) * (((logis r * (1 - logis r)):ℝ):ℂ)
      = Complex.exp ((2*s-1)*π*r) / (2 * ((Real.cosh (π*r):ℝ):ℂ)) := by
  have h1' := one_sub_logis_vendored r
  set f := logis r with hf
  set u := Real.exp (-(2*π*r)) with hu
  have hf0 : 0 < f := logis_pos_vendored r
  have hu0 : 0 < u := Real.exp_pos _
  have h1 : (1 - (f:ℂ)) = ((u * f : ℝ):ℂ) := by
    push_cast [← h1']; ring
  have hfu : (1 + u) * f = 1 := by
    rw [hf, hu]; unfold logis; field_simp
  rw [h1', h1, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu0.le hf0.le]
  have h2 : (f:ℂ)^(s-1) * (f:ℂ)^(-s) = (f:ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast hf0.ne')]
    rw [show s - 1 + -s = -1 by ring, Complex.cpow_neg_one]
  have h3 : ((u:ℝ):ℂ)^(-s) = Complex.exp (s * (2*π*r)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu0.ne'), ← Complex.ofReal_log hu0.le, hu, Real.log_exp]
    congr 1; push_cast; ring
  have hu' : (u:ℂ) = Complex.exp (-(2*π*r)) := by rw [hu]; push_cast; rfl
  have hc : ((Real.cosh (π*r):ℝ):ℂ) = (Complex.exp (π*r) + Complex.exp (-(π*r)))/2 := by
    rw [Complex.ofReal_cosh]; rw [Complex.cosh]; push_cast; ring_nf
  calc ((f:ℂ)^(s-1) * (((u:ℝ):ℂ)^(-s) * (f:ℂ)^(-s))) * ((f * (u * f) : ℝ):ℂ)
      = ((f:ℂ)^(s-1) * (f:ℂ)^(-s)) * ((u:ℝ):ℂ)^(-s) * ((f * (u * f) : ℝ):ℂ) := by ring
    _ = (f:ℂ)⁻¹ * Complex.exp (s * (2*π*r)) * ((f * (u * f) : ℝ):ℂ) := by rw [h2, h3]
    _ = Complex.exp (s * (2*π*r)) * (u:ℂ) * f := by
        have : (f:ℂ) ≠ 0 := by exact_mod_cast hf0.ne'
        push_cast; field_simp
    _ = _ := by
        have hfu' : ((1:ℂ) + u) * f = 1 := by exact_mod_cast hfu
        have e : Complex.exp (π*r) * (1 + (u:ℂ)) = 2 * ((Real.cosh (π*r):ℝ):ℂ) := by
          rw [hc, hu', mul_add, mul_one, ← Complex.exp_add]; ring_nf
        have e1 : Complex.exp ((2*s-1)*π*r) = Complex.exp (s*(2*π*r)) * Complex.exp (-(π*r)) := by
          rw [← Complex.exp_add]; ring_nf
        have e2 : (u:ℂ) = Complex.exp (-(π*r)) * Complex.exp (-(π*r)) := by
          rw [hu', ← Complex.exp_add]; ring_nf
        rw [← e, e1]
        have h1u : (1 + (u:ℂ)) ≠ 0 := by
          intro h; rw [h] at hfu'; simp at hfu'
        have hf1 : (f:ℂ) = ((1:ℂ) + (u:ℂ))⁻¹ := eq_inv_of_mul_eq_one_right hfu'
        have hexp : Complex.exp (π*r) ≠ 0 := Complex.exp_ne_zero _
        rw [hf1]
        rw [Complex.exp_neg] at e2 ⊢
        rw [e2] at h1u ⊢
        field_simp

lemma sech_fourier_vendored (ω : ℂ) (hω : |ω.re| < π) :
    Integrable (fun r : ℝ => Complex.exp (ω * r) / ((Real.cosh (π*r) : ℝ) : ℂ)) ∧
    ∫ r : ℝ, Complex.exp (ω * r) / ((Real.cosh (π*r) : ℝ) : ℂ) = 1 / Complex.cos (ω / 2) := by
  set s : ℂ := 1/2 + ω / (2*π) with hs
  have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hsre : s.re = (π + ω.re) / (2*π) := by
    have : (ω / (2*π : ℂ)).re = ω.re/(2*π) := by
      rw [show (2*π:ℂ) = ((2*π:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_re]
    rw [hs, Complex.add_re, this]
    have := Real.pi_pos
    simp; field_simp
  have hre1 : 0 < s.re := by
    rw [hsre]; apply div_pos _ (by positivity)
    have := (abs_lt.mp hω).1; linarith
  have hre2 : 0 < (1 - s).re := by
    rw [Complex.sub_re, hsre, Complex.one_re]
    have := Real.pi_pos
    have h2 : 1 - (π + ω.re) / (2*π) = (π - ω.re) / (2*π) := by field_simp; ring
    rw [h2]; apply div_pos _ (by positivity)
    have := (abs_lt.mp hω).2; linarith
  have hconv := Complex.betaIntegral_convergent hre1 hre2
  have hconv' : IntegrableOn (fun x : ℝ => (x:ℂ)^(s-1) * (1 - (x:ℂ))^(1 - s - 1)) (Ioo 0 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hconv
    exact hconv
  set g : ℝ → ℂ := fun x => (x:ℂ)^(s-1) * (1 - (x:ℂ))^(1 - s - 1) with hg
  have hderiv : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt logis (2*π*(logis x * (1 - logis x))) univ x :=
    fun x _ => (hasDerivAt_logis_vendored x).hasDerivWithinAt
  have hinj : InjOn logis univ := logis_strictMono_vendored.injective.injOn
  have key : ∀ r : ℝ, |2*π*(logis r * (1 - logis r))| • g (logis r)
      = (π:ℂ) * (Complex.exp (ω * r) / ((Real.cosh (π*r) : ℝ) : ℂ)) := by
    intro r
    have hpos : 0 < 2*π*(logis r * (1 - logis r)) := by
      have := logis_pos_vendored r; have := logis_lt_one_vendored r
      have : 0 < 1 - logis r := by linarith
      positivity
    rw [abs_of_pos hpos, Complex.real_smul]
    have hc := cpow_logis_vendored s r
    have e : (2*s-1)*π*r = ω * r := by
      rw [hs]; field_simp; ring
    rw [e] at hc
    have hg' : g (logis r) = (((logis r:ℝ):ℂ)^(s-1) * (1 - ((logis r:ℝ):ℂ))^(-s)) := by
      simp only [hg]; congr 2; ring
    rw [hg']
    have hcosh : ((Real.cosh (π*r) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
    push_cast at hc ⊢
    calc (2 * (π:ℂ) * (↑(logis r) * (1 - ↑(logis r)))) * (↑(logis r) ^ (s - 1) * (1 - ↑(logis r)) ^ (-s))
        = 2 * π * ((↑(logis r) ^ (s - 1) * (1 - ↑(logis r)) ^ (-s)) * (↑(logis r) * (1 - ↑(logis r)))) := by ring
      _ = _ := by rw [hc]; field_simp
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv hinj g).mp
    (by rw [logis_image_vendored]; exact hconv')
  have hI := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj g
  simp_rw [key] at hint hI
  rw [integrableOn_univ] at hint
  have hJ : Integrable (fun r : ℝ => Complex.exp (ω * r) / ((Real.cosh (π*r) : ℝ) : ℂ)) := by
    have := hint.const_mul ((π:ℂ)⁻¹)
    simpa [← mul_assoc, inv_mul_cancel₀ hpi] using this
  refine ⟨hJ, ?_⟩
  rw [logis_image_vendored, Measure.restrict_univ, integral_const_mul] at hI
  have hB : Complex.betaIntegral s (1 - s) = ∫ x in Ioo (0:ℝ) 1, g x := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hre1 hre2
  rw [add_sub_cancel, Complex.Gamma_one, one_mul, Complex.Gamma_mul_Gamma_one_sub] at hG
  have hsin : Complex.sin (π * s) = Complex.cos (ω/2) := by
    have : (π:ℂ) * s = ω/2 + π/2 := by rw [hs]; field_simp; ring
    rw [this, Complex.sin_add_pi_div_two]
  rw [hsin, hB, hI] at hG
  calc ∫ r : ℝ, Complex.exp (ω * r) / ((Real.cosh (π*r) : ℝ) : ℂ)
      = (π:ℂ)⁻¹ * ((π:ℂ) * ∫ r : ℝ, Complex.exp (ω * r) / ((Real.cosh (π*r) : ℝ) : ℂ)) := by
        rw [inv_mul_cancel_left₀ hpi]
    _ = (π:ℂ)⁻¹ * ((π:ℂ) / Complex.cos (ω/2)) := by rw [hG]
    _ = 1 / Complex.cos (ω / 2) := by rw [div_eq_mul_inv, inv_mul_cancel_left₀ hpi, one_div]

lemma cos_half_plus_vendored (a x : ℝ) :
    Complex.cos (((a:ℂ) + x * Complex.I)/2)
      = ((Real.cos (a/2) * Real.cosh (x/2) : ℝ):ℂ) - ((Real.sin (a/2) * Real.sinh (x/2) : ℝ):ℂ) * Complex.I := by
  have h1 : ((a:ℂ) + x * Complex.I)/2 = ((a/2:ℝ):ℂ) + ((x/2 : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast; ring

lemma cos_half_minus_vendored (a x : ℝ) :
    Complex.cos (((a:ℂ) - x * Complex.I)/2)
      = ((Real.cos (a/2) * Real.cosh (x/2) : ℝ):ℂ) + ((Real.sin (a/2) * Real.sinh (x/2) : ℝ):ℂ) * Complex.I := by
  have h1 : ((a:ℂ) - x * Complex.I)/2 = ((a/2:ℝ):ℂ) + ((-(x/2) : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Real.cosh_neg, Real.sinh_neg]
  push_cast; ring

lemma cos_half_prod_vendored (a x : ℝ) :
    Complex.cos (((a:ℂ) + x * Complex.I)/2) * Complex.cos (((a:ℂ) - x * Complex.I)/2)
      = (((Real.cosh x + Real.cos a)/2 : ℝ) : ℂ) := by
  rw [cos_half_plus_vendored, cos_half_minus_vendored]
  have ha : Real.cos a = 2 * Real.cos (a/2)^2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have hsx := Real.cosh_sq (x/2)
  have hx : Real.cosh x = 2 * Real.cosh (x/2)^2 - 1 := by
    have h := Real.cosh_two_mul (x/2)
    rw [show 2*(x/2) = x by ring] at h
    nlinarith
  have hsa := Real.sin_sq_add_cos_sq (a/2)
  have : (((Real.cosh x + Real.cos a)/2 : ℝ) : ℂ) = ((Real.cos (a/2) * Real.cosh (x/2) : ℝ):ℂ)^2 + ((Real.sin (a/2) * Real.sinh (x/2) : ℝ):ℂ)^2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    congr 1
    rw [ha, hx]
    have : Real.cosh (x/2)^2 = Real.sinh (x/2)^2 + 1 := hsx
    have : Real.sin (a/2)^2 = 1 - Real.cos (a/2)^2 := by linarith
    nlinarith
  rw [this]
  ring_nf
  rw [Complex.I_sq]; ring

lemma cos_half_sum_vendored (a x : ℝ) :
    Complex.cos (((a:ℂ) + x * Complex.I)/2) + Complex.cos (((a:ℂ) - x * Complex.I)/2)
      = ((2 * Real.cos (a/2) * Real.cosh (x/2) : ℝ) : ℂ) := by
  rw [cos_half_plus_vendored, cos_half_minus_vendored]; push_cast; ring

lemma integrable_of_ofReal_vendored (h : ℝ → ℝ) (hc : Integrable (fun r : ℝ => ((h r : ℝ) : ℂ))) : Integrable h := by
  have := Complex.reCLM.integrable_comp hc
  simpa using this

/-- **The Fourier pair.**  For `|a| < π`, `∫ cosh(ar)/cosh(πr) · cos(xr) dr = 2 cos(a/2) cosh(x/2) / (cosh x + cos a)`.
Proved from `sech_fourier` (`∫ e^{ωr}/cosh(πr) dr = 1/cos(ω/2)`, via the logistic substitution and Euler's Beta integral). -/
theorem ellipticKernel_fourier_vendored (a x : ℝ) (ha : |a| < π) :
    Integrable (fun r : ℝ => Real.cosh (a*r) / Real.cosh (π*r) * Real.cos (x*r)) ∧
    ∫ r : ℝ, Real.cosh (a*r) / Real.cosh (π*r) * Real.cos (x*r)
      = 2 * Real.cos (a/2) * Real.cosh (x/2) / (Real.cosh x + Real.cos a) := by
  set ω1 : ℂ := (a:ℂ) + x * Complex.I with hω1
  set ω2 : ℂ := (a:ℂ) - x * Complex.I with hω2
  have r1 : |ω1.re| < π := by simpa [hω1] using ha
  have r2 : |ω2.re| < π := by simpa [hω2] using ha
  have r3 : |(-ω1).re| < π := by simpa [hω1] using ha
  have r4 : |(-ω2).re| < π := by simpa [hω2] using ha
  obtain ⟨i1, v1⟩ := sech_fourier_vendored ω1 r1
  obtain ⟨i2, v2⟩ := sech_fourier_vendored (-ω1) r3
  obtain ⟨i3, v3⟩ := sech_fourier_vendored ω2 r2
  obtain ⟨i4, v4⟩ := sech_fourier_vendored (-ω2) r4
  have hpt : ∀ r : ℝ, (((Real.cosh (a*r) / Real.cosh (π*r) * Real.cos (x*r) : ℝ)) : ℂ)
      = (1/4 : ℂ) * (Complex.exp (ω1 * r) / ((Real.cosh (π*r) : ℝ) : ℂ)
          + Complex.exp (-ω1 * r) / ((Real.cosh (π*r) : ℝ) : ℂ)
          + Complex.exp (ω2 * r) / ((Real.cosh (π*r) : ℝ) : ℂ)
          + Complex.exp (-ω2 * r) / ((Real.cosh (π*r) : ℝ) : ℂ)) := by
    intro r
    have hcosh : ((Real.cosh (π*r) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cosh (a*r), Complex.ofReal_cos, Complex.cosh, Complex.cos]
    simp only [Complex.ofReal_mul]
    have e1 : Complex.exp (ω1 * r) = Complex.exp (a*r) * Complex.exp (x*r*Complex.I) := by
      rw [hω1, ← Complex.exp_add]; ring_nf
    have e2 : Complex.exp (-ω1 * r) = (Complex.exp (a*r))⁻¹ * (Complex.exp (x*r*Complex.I))⁻¹ := by
      rw [hω1, ← mul_inv, ← Complex.exp_add, ← Complex.exp_neg]; ring_nf
    have e3 : Complex.exp (ω2 * r) = Complex.exp (a*r) * (Complex.exp (x*r*Complex.I))⁻¹ := by
      rw [hω2, ← Complex.exp_neg, ← Complex.exp_add]; ring_nf
    have e4 : Complex.exp (-ω2 * r) = (Complex.exp (a*r))⁻¹ * Complex.exp (x*r*Complex.I) := by
      rw [hω2, ← Complex.exp_neg, ← Complex.exp_add]; ring_nf
    have e5 : Complex.exp (-(↑x * ↑r) * Complex.I) = (Complex.exp (x*r*Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    rw [e1, e2, e3, e4, Complex.exp_neg (a*r), e5]
    have h1 := Complex.exp_ne_zero ((a:ℂ)*r)
    have h2 := Complex.exp_ne_zero ((x:ℂ)*r*Complex.I)
    field_simp
    ring
  have i123 : Integrable (fun r : ℝ => Complex.exp (ω1 * r) / ((Real.cosh (π*r) : ℝ) : ℂ)
          + Complex.exp (-ω1 * r) / ((Real.cosh (π*r) : ℝ) : ℂ)
          + Complex.exp (ω2 * r) / ((Real.cosh (π*r) : ℝ) : ℂ)) := (i1.add i2).add i3
  have i12 : Integrable (fun r : ℝ => Complex.exp (ω1 * r) / ((Real.cosh (π*r) : ℝ) : ℂ)
          + Complex.exp (-ω1 * r) / ((Real.cosh (π*r) : ℝ) : ℂ)) := i1.add i2
  have hc : Integrable (fun r : ℝ => (((Real.cosh (a*r) / Real.cosh (π*r) * Real.cos (x*r) : ℝ)) : ℂ)) := by
    simp_rw [hpt]
    exact (i123.add i4).const_mul _
  refine ⟨?_, ?_⟩
  · exact integrable_of_ofReal_vendored _ hc
  · have hI : ∫ r : ℝ, (((Real.cosh (a*r) / Real.cosh (π*r) * Real.cos (x*r) : ℝ)) : ℂ)
        = ((∫ r : ℝ, Real.cosh (a*r) / Real.cosh (π*r) * Real.cos (x*r) : ℝ) : ℂ) := integral_ofReal
    simp_rw [hpt] at hI
    rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3,
      integral_add i1 i2, v1, v2, v3, v4] at hI
    have hP : 0 < (Real.cosh x + Real.cos a)/2 := by
      have hc2 : 0 < Real.cos (a/2) := by
        apply Real.cos_pos_of_mem_Ioo
        have := abs_lt.mp ha
        constructor <;> linarith
      have : Real.cos a = 2 * Real.cos (a/2)^2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
      have := Real.one_le_cosh x
      nlinarith [sq_pos_of_pos hc2]
    have hprod : Complex.cos (ω1/2) * Complex.cos (ω2/2) = (((Real.cosh x + Real.cos a)/2 : ℝ) : ℂ) :=
      cos_half_prod_vendored a x
    have hsum : Complex.cos (ω1/2) + Complex.cos (ω2/2) = ((2 * Real.cos (a/2) * Real.cosh (x/2) : ℝ) : ℂ) :=
      cos_half_sum_vendored a x
    have hneg1 : Complex.cos (-ω1 / 2) = Complex.cos (ω1 / 2) := by rw [neg_div, Complex.cos_neg]
    have hneg2 : Complex.cos (-ω2 / 2) = Complex.cos (ω2 / 2) := by rw [neg_div, Complex.cos_neg]
    rw [hneg1, hneg2] at hI
    have hPc : (((Real.cosh x + Real.cos a)/2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    have hc1 : Complex.cos (ω1/2) ≠ 0 := by
      intro h; rw [h, zero_mul] at hprod; exact hPc hprod.symm
    have hc2 : Complex.cos (ω2/2) ≠ 0 := by
      intro h; rw [h, mul_zero] at hprod; exact hPc hprod.symm
    apply Complex.ofReal_injective
    rw [← hI]
    have hcc : ((Real.cosh x + Real.cos a : ℝ) : ℂ) ≠ 0 := by
      have : (Real.cosh x + Real.cos a) ≠ 0 := by linarith
      exact_mod_cast this
    have e : (1/4 : ℂ) * (1 / Complex.cos (ω1/2) + 1 / Complex.cos (ω1/2) + 1 / Complex.cos (ω2/2) + 1 / Complex.cos (ω2/2))
        = (1/2) * ((Complex.cos (ω1/2) + Complex.cos (ω2/2)) / (Complex.cos (ω1/2) * Complex.cos (ω2/2))) := by
      field_simp; ring
    rw [e, hsum, hprod]
    push_cast
    field_simp

/-! ### Part E : the finite-`n` image-sum (KMS) form -/

/-- **The finite-`n` image sum.**  `∫ ellipticKernel n r · cos(xr) dr = (1/n) ∑_{k=1}^{n-1} cosh(x/2) / (cosh x - cos(2πk/n))`. -/
theorem ellipticKernel_imageSum_vendored (n : ℕ) (x : ℝ) :
    Integrable (fun r : ℝ => ellipticKernel n r * Real.cos (x*r)) ∧
    ∫ r : ℝ, ellipticKernel n r * Real.cos (x*r)
      = (1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n, Real.cosh (x/2) / (Real.cosh x - Real.cos (2*π*k/n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ellipticKernel]
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hcoef : ∀ k ∈ Finset.Ioo 0 n, 0 < Real.sin (π * k / n) ∧ |π - 2*π*k/n| < π := by
    intro k hk
    simp only [Finset.mem_Ioo] at hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk.1
    have hkn : (k:ℝ) < n := by exact_mod_cast hk.2
    have hp : 0 < π*k/n := by positivity
    have hp2 : π*k/n < π := by rw [div_lt_iff₀ hn0]; nlinarith [Real.pi_pos]
    refine ⟨Real.sin_pos_of_pos_of_lt_pi hp hp2, ?_⟩
    rw [abs_lt]
    have : 2*π*k/n = 2*(π*k/n) := by ring
    constructor <;> linarith
  have hexp : ∀ r : ℝ, ellipticKernel n r * Real.cos (x*r)
      = ∑ k ∈ Finset.Ioo 0 n, (1 / (2 * n * Real.sin (π * k / n))) *
          (Real.cosh ((π - 2*π*k/n)*r) / Real.cosh (π*r) * Real.cos (x*r)) := by
    intro r
    unfold ellipticKernel
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have := (hcoef k hk).1
    field_simp
  simp_rw [hexp]
  have hF := fun k (hk : k ∈ Finset.Ioo 0 n) => ellipticKernel_fourier_vendored (π - 2*π*k/n) x (hcoef k hk).2
  refine ⟨?_, ?_⟩
  · exact integrable_finsetSum _ (fun k hk => (hF k hk).1.const_mul _)
  · rw [integral_finsetSum _ (fun k hk => (hF k hk).1.const_mul _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_const_mul, (hF k hk).2]
    obtain ⟨hs, _⟩ := hcoef k hk
    have h1 : Real.cos ((π - 2*π*k/n)/2) = Real.sin (π*k/n) := by
      rw [show (π - 2*π*k/n)/2 = π/2 - π*k/n by ring, Real.cos_pi_div_two_sub]
    have h2 : Real.cos (π - 2*π*k/n) = -Real.cos (2*π*k/n) := by rw [Real.cos_pi_sub]
    have h3 : Real.cos (2*π*k/n) = 1 - 2 * Real.sin (π*k/n)^2 := by
      rw [show 2*π*k/n = 2*(π*k/n) by ring, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (π*k/n)]
    have hd : Real.cosh x - Real.cos (2*π*k/n) ≠ 0 := by
      have := Real.one_le_cosh x
      have : 0 < Real.sin (π*k/n)^2 := by positivity
      rw [h3]; linarith
    rw [h1, h2, ← sub_eq_add_neg]
    field_simp

/-- `cosh x - cos φ = 2 |sinh((x + iφ)/2)|²`. -/
lemma cosh_sub_cos_eq_vendored (x φ : ℝ) :
    Real.cosh x - Real.cos φ = 2 * ‖Complex.sinh (((x:ℂ) + (φ:ℂ) * Complex.I) / 2)‖ ^ 2 := by
  have h1 : ((x:ℂ) + (φ:ℂ) * Complex.I) / 2 = ((x/2 : ℝ):ℂ) + ((φ/2 : ℝ):ℂ) * Complex.I := by
    push_cast; ring
  have e : Complex.sinh (((x:ℂ) + (φ:ℂ) * Complex.I) / 2)
      = ((Real.sinh (x/2) * Real.cos (φ/2) : ℝ) : ℂ) + ((Real.cosh (x/2) * Real.sin (φ/2) : ℝ) : ℂ) * Complex.I := by
    rw [h1, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hx : Real.cosh x = 1 + 2 * Real.sinh (x/2)^2 := by
    have h := Real.cosh_two_mul (x/2)
    rw [show 2*(x/2) = x by ring] at h
    nlinarith [Real.cosh_sq (x/2)]
  have hφ : Real.cos φ = 1 - 2 * Real.sin (φ/2)^2 := by
    have h := Real.cos_two_mul (φ/2)
    rw [show 2*(φ/2) = φ by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (φ/2)]
  have c1 := Real.sin_sq_add_cos_sq (φ/2)
  have c2 := Real.cosh_sq (x/2)
  rw [hx, hφ]
  nlinarith

/-- **Thermal-correlator form.**  The `cos(x·)`-transform of the order-`n` elliptic kernel is the average over the
`n-1` complex times `x + 2πik/n` (on the `β = 2π` thermal circle) of `cosh(x/2) / (2 |sinh((x + 2πik/n)/2)|²)`. -/
theorem ellipticKernel_imageSum_sinh_vendored (n : ℕ) (x : ℝ) :
    ∫ r : ℝ, ellipticKernel n r * Real.cos (x*r)
      = (1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n,
          Real.cosh (x/2) / (2 * ‖Complex.sinh (((x:ℂ) + ((2*π*k/n : ℝ):ℂ) * Complex.I) / 2)‖ ^ 2) := by
  rw [(ellipticKernel_imageSum_vendored n x).2]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [cosh_sub_cos_eq_vendored x (2*π*k/n)]
