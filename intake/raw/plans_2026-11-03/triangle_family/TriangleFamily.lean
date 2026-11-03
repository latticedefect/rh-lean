import Mathlib
import Vendor.P2M.Theorems.Thm_Zeta23_DigammaSeries_hasSum_digamma_series
import Vendor.P2M.Theorems.Thm_Zeta23_Stirling_differentiableAt_digamma

/-!
# The non-hyperbolic geometric kernel of every triangle group (p,q,r), 1/p+1/q+1/r < 1 (2026-11-03)
Tom: "Bring's curve should be for the hyperbolic difference depending on the D and the E8 spectrum and group depending
on the D".  Extends `intake/raw/plans_2026-11-03/triangle_geometric/` (`TriangleGeometric.lean`, `Scattering.lean`) from the
(2,3,n) ladder to every hyperbolic triangle group, including Bring (2,4,5), Klein (2,3,7), Bolza (2,3,8).  Conventions,
sources, open questions: `NOTES.md` in this folder.

Parts 0-5 are a verbatim copy of `triangle_geometric/TriangleGeometric.lean` (intake files are not modules): the
`ellipticKernel` limit, `ellipticTerm m = ellipticKernel m / 2`, `triKernel`, `pslKernel`, `triangle_geometric_limit`,
`remainder_vs_cusp_unconditional`.  Part S is a verbatim copy of `triangle_geometric/Scattering.lean` (`cont_density_split`).
New:
* Part 6 : `nhKernel p q s` (p q s : ℕ∞, ⊤ = cusp); the corners p, q cancel exactly in `(p,q,n) - (p,q,∞)`
  (`nhKernel_sub_cusp`), so the whole `(2,3,n)` limit theory holds for every `(p,q)`
  (`nh_geometric_limit`, `nh_remainder_vs_cusp`); the exact difference of two families (`nhKernel_corner_diff`,
  `nhKernel_two_four_sub_two_three`); the cusp kernels differ exactly as the rungs do (`nhKernel_cusp_diff_eq_rung_diff`).
* Part 7 : closed forms of `ellipticTerm m` for m = 2,3,4,5,7,8; the kernels of Bring, Klein, Bolza; areas and
  Riemann-Hurwitz (Bring: area π/10, degree 120, genus 4); the spherical (2,3,5).
* Part 8 : `HyperbolicData`, `SpectralData`, `TraceFormula` (named structures / Props, no proof of the trace formula),
  the conditional ladder identity and the exact statement of what the hyperbolic difference would have to carry for
  `ζ'/ζ(1+2ir)` (the ζ-part of `cont_density_split`) to appear.  Nothing in Part 8 claims the Props hold.
Pure Mathlib + the vendored digamma series; intake (not built).
-/

open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

namespace RH.Plans.TriangleFamily

/-! ## Part 0 : verbatim copy of `triangle_trace/EllipticLimit.lean`, lines 8-715
(Parts A-C and the assembly, up to and including `ellipticKernel_limit`; Parts D, E, the Fourier / image-sum forms,
are not needed here and are omitted).  Intake files are not modules of the workspace, so the sealed-quality lemmas
are repeated, unchanged, to build on them. -/

lemma riemann_sum_tendsto {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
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

noncomputable def phiA (u : ℝ) : ℝ := if u = 0 then 0 else cos (π*u/2) / sin (π*u/2) - 2/(π*u)

lemma cot_sub_inv_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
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

lemma phiA_continuousOn : ContinuousOn phiA (Icc 0 1) := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with h0 | hpos
  · subst h0
    have h0 : phiA 0 = 0 := by simp [phiA]
    rw [ContinuousWithinAt, h0]
    apply squeeze_zero_norm' (a := fun u => π * u / 3)
    · filter_upwards [inter_mem_nhdsWithin (Icc 0 1) (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with v hv
      rcases eq_or_lt_of_le hv.1.1 with hv0 | hvpos
      · subst hv0; simp [phiA]
      · have := cot_sub_inv_bound (x := π * v / 2) (by positivity) (by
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

lemma integral_phiA : ∫ u in (0:ℝ)..1, phiA u = (2/π) * log (2/π) := by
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
    (f' := phiA) zero_le_one hcont ?_ (phiA_continuousOn.intervalIntegrable_of_Icc zero_le_one)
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

lemma cot_sum_zero (n : ℕ) : ∑ k ∈ Finset.Ioo 0 n, cos (π*k/n) / sin (π*k/n) = 0 := by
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

lemma csc_sum_eq (n : ℕ) : ∑ k ∈ Finset.Ioo 0 n, 1 / sin (π*k/n)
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
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, cot_sum_zero, sub_zero]

lemma sum_Ioo_eq_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (_hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ioo 0 n, f k = ∑ i ∈ Finset.range (n-1), f (i+1) := by
  have : Finset.Ioo 0 n = Finset.Ico 1 n := by ext k; simp; omega
  rw [this, Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr (by simp) (fun i _ => by rw [add_comm])

lemma csc_sum_split (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ioo 0 n, 1 / sin (π*k/n)
      = (2 * n / π) * ((harmonic n : ℝ) - 1 / n) + n * ((1 / (n:ℝ)) * ∑ k ∈ Finset.range n, phiA (((k : ℝ) + 1) / n)) + 2 / π := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [csc_sum_eq]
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
    rw [sum_Ioo_eq_range (fun k => phiA ((k:ℝ)/n)) n hn]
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
    rw [sum_Ioo_eq_range (fun k => 1 / (k:ℝ)) n hn]
    have : (harmonic n : ℝ) = ∑ i ∈ Finset.range n, 1 / ((i:ℝ) + 1) := by
      simp [harmonic]
    rw [this]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    rw [Finset.sum_range_succ]
    simp
  rw [h3]
  linarith [h2]

/-- Part A: the `r = 0` limit, `(1/2n) ∑ 1/sin(πk/n) - log n / π → (γ + log 2 - log π)/π`. -/
lemma csc_mean_limit :
    Tendsto (fun n : ℕ => (1 / (2 * (n:ℝ))) * ∑ k ∈ Finset.Ioo 0 n, 1 / sin (π*k/n) - log n / π) atTop
      (𝓝 ((Real.eulerMascheroniConstant + log 2 - log π) / π)) := by
  have hR := riemann_sum_tendsto phiA_continuousOn
  rw [integral_phiA] at hR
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
  rw [csc_sum_split n hn]
  field_simp
  ring

/-! ### Part B : the `r`-dependent part -/

lemma continuous_dslope_sinh : Continuous (dslope Real.sinh 0) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    exact continuousAt_dslope_same.2 Real.differentiableAt_sinh
  · exact (continuousAt_dslope_of_ne hx).2 Real.continuous_sinh.continuousAt

lemma dslope_sinh_mul (x : ℝ) : dslope Real.sinh 0 x * x = Real.sinh x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [dslope_of_ne _ hx, slope_def_field]; simp; field_simp

noncomputable def Hq (r q : ℝ) : ℝ := r * dslope Real.sinh 0 (r*q) * Real.sinh (r*(π-q)) / Real.sinc q

/-- `hh r p = sinh(rp) sinh(r(π-p)) / sin p`, continuously extended to `[0,π]`. -/
noncomputable def hh (r p : ℝ) : ℝ := Hq r (min p (π - p))

lemma sinc_pos_of_mem {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ π/2) : 0 < Real.sinc q := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp [Real.sinc_zero]
  · rw [Real.sinc_of_ne_zero h.ne']
    apply div_pos _ h
    apply Real.sin_pos_of_pos_of_lt_pi h
    linarith [Real.pi_pos]

lemma Hq_mul_sin (r : ℝ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ π/2) :
    Hq r q * sin q = Real.sinh (r*q) * Real.sinh (r*(π-q)) := by
  have hs := sinc_pos_of_mem h0 h1
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp
  · have hsin : sin q = Real.sinc q * q := by rw [Real.sinc_of_ne_zero h.ne']; field_simp
    rw [Hq, hsin]
    have := dslope_sinh_mul (r*q)
    field_simp
    rw [← this]; ring

lemma hh_mul_sin (r : ℝ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ π) :
    hh r p * sin p = Real.sinh (r*p) * Real.sinh (r*(π-p)) := by
  unfold hh
  rcases le_total p (π - p) with h | h
  · rw [min_eq_left h]; exact Hq_mul_sin r h0 (by linarith)
  · rw [min_eq_right h]
    have := Hq_mul_sin r (q := π - p) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at this
    rw [this]; simp; ring

lemma hh_continuousOn (r : ℝ) : ContinuousOn (hh r) (Icc 0 π) := by
  unfold hh
  have hmin : ContinuousOn (fun p : ℝ => min p (π - p)) (Icc 0 π) := by fun_prop
  refine ContinuousOn.comp (g := Hq r) (t := Icc 0 (π/2)) ?_ hmin ?_
  · unfold Hq
    apply ContinuousOn.div
    · exact ((continuous_const.mul (continuous_dslope_sinh.comp (by fun_prop))).mul
        (Real.continuous_sinh.comp (by fun_prop))).continuousOn
    · exact Real.continuous_sinc.continuousOn
    · intro q hq; exact (sinc_pos_of_mem hq.1 hq.2).ne'
  · intro p hp
    refine ⟨le_min hp.1 (by linarith [hp.2]), ?_⟩
    have := min_le_left p (π - p); have := min_le_right p (π - p)
    linarith

lemma bn_eq (r : ℝ) (n : ℕ) (hn : 1 ≤ n) :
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
    have := hh_mul_sin r hp.le hp2.le
    rw [mul_div_assoc'] at *
    rw [div_eq_iff hsin.ne', ← this]
    rw [mul_div_assoc]
  rw [Finset.sum_congr rfl h1]
  rw [sum_Ioo_eq_range (fun k => hh r (π * (((k:ℝ)) / n))) n hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [div_self (by positivity), mul_one]
  ring

lemma bn_limit (r : ℝ) :
    Tendsto (fun n : ℕ => (1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n,
        Real.sinh (r*(π*k/n)) * Real.sinh (r*(π - π*k/n)) / sin (π*k/n)) atTop
      (𝓝 ((1/π) * ∫ p in (0:ℝ)..π, hh r p)) := by
  have hψ : ContinuousOn (fun u : ℝ => hh r (π * u)) (Icc 0 1) := by
    apply (hh_continuousOn r).comp (by fun_prop)
    intro u hu
    exact ⟨by have := hu.1; positivity, by have := hu.2; nlinarith [Real.pi_pos]⟩
  have hR := riemann_sum_tendsto hψ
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
  rw [bn_eq r n hn]

lemma E_eq (r p : ℝ) : Real.sinh (r*p) * Real.sinh (r*(π-p)) = (Real.cosh (π*r) - Real.cosh (r*(π-2*p)))/2 := by
  have h1 := Real.cosh_add (r*p) (r*(π-p))
  have h2 := Real.cosh_sub (r*p) (r*(π-p))
  have e1 : r*p + r*(π-p) = π*r := by ring
  have e2 : r*p - r*(π-p) = -(r*(π-2*p)) := by ring
  rw [e1] at h1
  rw [e2, Real.cosh_neg] at h2
  linarith

lemma integral_E_sin_odd (r : ℝ) (n : ℕ) (hn : Odd n) :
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
    rw [E_eq]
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

lemma sin_sq_sub_sin_sq' (A B : ℝ) : sin A ^ 2 - sin B ^ 2 = sin (A + B) * sin (A - B) := by
  rw [Real.sin_add, Real.sin_sub]
  have h1 := Real.sin_sq_add_cos_sq A
  have h2 := Real.sin_sq_add_cos_sq B
  have : cos A ^ 2 = 1 - sin A ^ 2 := by linarith
  have h3 : cos B ^ 2 = 1 - sin B ^ 2 := by linarith
  calc sin A ^ 2 - sin B ^ 2 = sin A ^ 2 * (cos B ^ 2 + sin B ^ 2) - sin B ^ 2 * (cos A ^ 2 + sin A ^ 2) := by
        rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq]; ring
    _ = _ := by ring

lemma dirichlet_sin (p : ℝ) (M : ℕ) :
    sin p * ∑ j ∈ Finset.range M, sin (((2*j+1:ℕ):ℝ) * p) = sin ((M:ℝ) * p) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h := sin_sq_sub_sin_sq' (((M+1:ℕ):ℝ) * p) ((M:ℝ) * p)
    have e1 : ((M+1:ℕ):ℝ) * p + (M:ℝ) * p = ((2*M+1:ℕ):ℝ) * p := by push_cast; ring
    have e2 : ((M+1:ℕ):ℝ) * p - (M:ℝ) * p = p := by push_cast; ring
    rw [e1, e2] at h
    linarith [mul_comm (sin p) (sin (((2*M+1:ℕ):ℝ) * p))]

lemma integral_hh_sin_sq (r : ℝ) (M : ℕ) :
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
    have h := hh_mul_sin r hp.1 hp.2
    calc hh r p * sin ((M:ℝ) * p) ^ 2
        = (hh r p * sin p) * ∑ j ∈ Finset.range M, sin (((2*j+1:ℕ):ℝ) * p) := by
          rw [← dirichlet_sin]; ring
      _ = _ := by rw [h, Finset.mul_sum]
  rw [h1, intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    exact integral_E_sin_odd r (2*j+1) ⟨j, rfl⟩
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop

lemma riemann_lebesgue_cos {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 π)) :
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
lemma integral_hh (r S : ℝ)
    (hS : HasSum (fun j : ℕ => r^2 / (((j:ℝ) + 1/2) * (((j:ℝ) + 1/2)^2 + r^2))) S) :
    ∫ p in (0:ℝ)..π, hh r p = Real.cosh (π*r) * S := by
  set I := ∫ p in (0:ℝ)..π, hh r p with hI
  have hcont := hh_continuousOn r
  have hRL := riemann_lebesgue_cos hcont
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
    simp_rw [integral_hh_sin_sq]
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

lemma re_inv_ofReal_add (a r : ℝ) : (1 / ((a:ℂ) + r * Complex.I)).re = a / (a^2 + r^2) := by
  rw [one_div, Complex.inv_re]
  simp [Complex.normSq_apply]
  ring_nf

lemma digamma_re_series (r : ℝ) :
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
    have h1 := re_inv_ofReal_add ((n:ℝ) + 3/2) r
    have h2 := re_inv_ofReal_add ((n:ℝ) + 3/2) 0
    rw [Complex.reCLM_apply, Complex.sub_re, Complex.sub_re, Complex.sub_re, e1, e2, h1, h2]
    simp only [Nat.cast_add, Nat.cast_one]
    have hpos : (0:ℝ) < (n:ℝ) + 3/2 := by positivity
    field_simp
    ring
  simp_rw [hterm] at hD
  have hv : Complex.reCLM (z.digamma + ↑Real.eulerMascheroniConstant + 1 / z - ((1 / 2 : ℂ).digamma + ↑Real.eulerMascheroniConstant + 1 / (1 / 2 : ℂ)))
      = ((Complex.digamma z).re - (Complex.digamma (1/2)).re) - r ^ 2 / ((((0:ℕ):ℝ) + 1/2) * ((((0:ℕ):ℝ) + 1/2)^2 + r^2)) := by
    have e1 : z = ((1/2:ℝ):ℂ) + r * Complex.I := by rw [hz]; push_cast; ring
    have h1 := re_inv_ofReal_add (1/2) r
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

noncomputable def ellipticKernel (n : ℕ) (r : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ioo 0 n, Real.cosh ((π - 2 * π * k / n) * r) / (2 * n * Real.sin (π * k / n))) / Real.cosh (π * r)

lemma ellipticKernel_eq (n : ℕ) (r : ℝ) (hn : 1 ≤ n) :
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
    have hE := E_eq r (π*k/n)
    have e : (π - 2 * π * k / n) * r = r * (π - 2 * (π*k/n)) := by ring
    have hcosh : Real.cosh ((π - 2 * π * k / n) * r)
        = Real.cosh (π*r) - 2 * (Real.sinh (r*(π*k/n)) * Real.sinh (r*(π - π*k/n))) := by
      rw [e, hE]; ring
    rw [hcosh]
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp

theorem ellipticKernel_limit (r : ℝ) :
    Tendsto (fun n : ℕ => ellipticKernel n r - Real.log n / π) atTop
      (𝓝 (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / π)) := by
  have hS := digamma_re_series r
  set S := (Complex.digamma ((1/2 : ℂ) + r * Complex.I)).re + 2 * Real.log 2 + Real.eulerMascheroniConstant
    with hSdef
  have hI := integral_hh r S hS
  have hb := bn_limit r
  rw [hI] at hb
  have hc : 0 < Real.cosh (π*r) := Real.cosh_pos _
  have hb' := hb.div_const (Real.cosh (π*r))
  have ha := csc_mean_limit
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
  rw [ellipticKernel_eq n r hn]
  ring

/-! ## Part 1 : the kernels of the geometric side (non-hyperbolic, non-parabolic part)

**Normalisation.**  `ellipticKernel m` (Part 0, as in `EllipticLimit.lean`) integrates to `(m^2-1)/(6m)`
against `h = 1`, i.e. it is **twice** the Selberg elliptic term of one elliptic point of order `m`
(Hejhal / Iwaniec Thm 10.2: `Σ_k 1/(2m sin(πk/m)) ∫ h(r) e^{-2πkr/m}/(1+e^{-2πr}) dr`, and
`e^{-2πkr/m}/(1+e^{-2πr})` has even part `cosh((π-2πk/m)r) / (2 cosh πr)`).  The standard term is therefore
`ellipticTerm m = ellipticKernel m / 2`; with it the small-`t` heat constant of one cone point of order `m` is
`(m - 1/m)/12` (checked in NOTES.md).  -/

/-- The Selberg elliptic term of one elliptic point of order `m`, as a kernel against `h(r)`:
`Σ_{k=1}^{m-1} cosh((π - 2πk/m) r) / (4 m sin(πk/m) cosh πr)`. -/
noncomputable def ellipticTerm (m : ℕ) (r : ℝ) : ℝ := ellipticKernel m r / 2

lemma ellipticTerm_eq (m : ℕ) (r : ℝ) :
    ellipticTerm m r
      = (∑ k ∈ Finset.Ioo 0 m, Real.cosh ((π - 2 * π * k / m) * r) / (4 * m * Real.sin (π * k / m)))
          / Real.cosh (π * r) := by
  unfold ellipticTerm ellipticKernel
  rw [div_div, mul_comm (Real.cosh (π * r)) 2, ← div_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [div_div]; ring_nf

/-- Identity-term density `(Area / 4π) · r tanh(π r)`. -/
noncomputable def identityKernel (A r : ℝ) : ℝ := A / (4 * π) * (r * Real.tanh (π * r))

/-- Area of the `(2,3,n)` triangle orbifold: `2π (1 - 1/2 - 1/3 - 1/n) = 2π (1/6 - 1/n)`. -/
noncomputable def triangleArea (n : ℕ) : ℝ := 2 * π * (1 / 6 - 1 / (n : ℝ))

/-- Area of `PSL₂(ℤ) \ ℍ` (the `(2,3,∞)` orbifold). -/
noncomputable def psl2Area : ℝ := π / 3

/-- Non-hyperbolic, non-parabolic geometric density of `(2,3,n)`: identity + elliptic orders 2, 3, n. -/
noncomputable def triKernel (n : ℕ) (r : ℝ) : ℝ :=
  identityKernel (triangleArea n) r + ellipticTerm 2 r + ellipticTerm 3 r + ellipticTerm n r

/-- Non-hyperbolic, non-parabolic geometric density of `PSL₂(ℤ)`: identity + elliptic orders 2, 3. -/
noncomputable def pslKernel (r : ℝ) : ℝ :=
  identityKernel psl2Area r + ellipticTerm 2 r + ellipticTerm 3 r

/-- Exact difference of the two densities: the order-2 and order-3 corners cancel, the area differs by `-2π/n`
(identity density `-(1/2n) r tanh πr`), and the order-`n` elliptic term remains. -/
lemma triKernel_sub_pslKernel (n : ℕ) (r : ℝ) :
    triKernel n r - pslKernel r = -(r * Real.tanh (π * r)) / (2 * n) + ellipticTerm n r := by
  unfold triKernel pslKernel identityKernel triangleArea psl2Area
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- Area bookkeeping: `Area(2,3,n) - Area(PSL₂ℤ) = -2π/n`. -/
lemma triangleArea_sub (n : ℕ) : triangleArea n - psl2Area = -(2 * π) / n := by
  unfold triangleArea psl2Area
  ring

/-- **Pointwise limit** (the non-hyperbolic part of the `(2,3,n)` geometric side minus that of `PSL₂(ℤ)`):
`triKernel n r - pslKernel r - log n/(2π) → -(1/2π)[Re ψ(½ + ir) + log 2π]`. -/
theorem triKernel_sub_limit (r : ℝ) :
    Tendsto (fun n : ℕ => triKernel n r - pslKernel r - Real.log n / (2 * π)) atTop
      (𝓝 (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π))) := by
  have h1 := (ellipticKernel_limit r).div_const 2
  have h2 : Tendsto (fun n : ℕ => -(r * Real.tanh (π * r)) / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (-(r * Real.tanh (π * r)) / 2))
    simpa only [div_div] using this
  have h3 := h2.add h1
  rw [zero_add] at h3
  have e : -((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / π / 2
      = -((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π) := by
    field_simp
  rw [e] at h3
  refine h3.congr' (Eventually.of_forall fun n => ?_)
  simp only [triKernel_sub_pslKernel, ellipticTerm]
  ring

/-! ## Part 2 : a uniform linear bound `|K_n(r) - log n/π| ≤ C + π|r|/2`

`K_n(r) = K_n(0) - defect n r` with `0 ≤ defect n r ≤ π|r|/2`; `K_n(0) - log n/π` is a convergent sequence
(`csc_mean_limit`), hence bounded.  This is what lets us integrate the pointwise limit against `h`
with `∫ |h| (1 + |r|) < ∞` by dominated convergence. -/

lemma sinh_le_mul_cosh' {a : ℝ} (ha : 0 ≤ a) : Real.sinh a ≤ a * Real.cosh a := by
  let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hderiv (x : ℝ) : HasDerivAt f (x * Real.sinh x) x := by
    have := ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    exact this.congr_deriv (by ring)
  have hdiff : Differentiable ℝ f := fun x => (hderiv x).differentiableAt
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hdiff.continuous.continuousOn hdiff.differentiableOn
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    exact mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr hx.le)
  have h : (0:ℝ) * Real.cosh 0 - Real.sinh 0 ≤ a * Real.cosh a - Real.sinh a :=
    hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show a ∈ Set.Ici 0 from ha) ha
  norm_num at h
  linarith

lemma sinh_mul_sinh_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sinh a * Real.sinh b ≤ a * Real.cosh (a + b) := by
  have h1 : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.mpr ha
  have h2 : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb
  have hc : Real.cosh a * Real.cosh b ≤ Real.cosh (a + b) := by
    rw [Real.cosh_add]; nlinarith [mul_nonneg h1 h2]
  have hsa := sinh_le_mul_cosh' ha
  have hsb := (Real.sinh_lt_cosh b).le
  have hca := Real.cosh_pos a
  have hcb := Real.cosh_pos b
  calc Real.sinh a * Real.sinh b ≤ (a * Real.cosh a) * Real.sinh b := mul_le_mul_of_nonneg_right hsa h2
    _ ≤ (a * Real.cosh a) * Real.cosh b := mul_le_mul_of_nonneg_left hsb (by positivity)
    _ = a * (Real.cosh a * Real.cosh b) := by ring
    _ ≤ a * Real.cosh (a + b) := mul_le_mul_of_nonneg_left hc ha

lemma min_le_half_pi_sin {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ π) : min q (π - q) ≤ π / 2 * Real.sin q := by
  have hπ := Real.pi_pos
  rcases le_total q (π / 2) with h | h
  · have := Real.mul_le_sin h0 h
    have e : q = π / 2 * (2 / π * q) := by field_simp
    calc min q (π - q) ≤ q := min_le_left _ _
      _ = π / 2 * (2 / π * q) := e
      _ ≤ π / 2 * Real.sin q := mul_le_mul_of_nonneg_left this (by positivity)
  · have := Real.mul_le_sin (x := π - q) (by linarith) (by linarith)
    have e : π - q = π / 2 * (2 / π * (π - q)) := by field_simp
    have hs : Real.sin (π - q) = Real.sin q := Real.sin_pi_sub q
    rw [hs] at this
    calc min q (π - q) ≤ π - q := min_le_right _ _
      _ = π / 2 * (2 / π * (π - q)) := e
      _ ≤ π / 2 * Real.sin q := mul_le_mul_of_nonneg_left this (by positivity)

/-- One summand of the defect, `x ≥ 0`. -/
lemma defect_term_le {x q : ℝ} (hx : 0 ≤ x) (h0 : 0 < q) (h1 : q < π) :
    Real.sinh (x * q) * Real.sinh (x * (π - q)) / (Real.sin q * Real.cosh (π * x)) ≤ π * x / 2 := by
  have hs : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hc : 0 < Real.cosh (π * x) := Real.cosh_pos _
  have ha : 0 ≤ x * q := by positivity
  have hb : 0 ≤ x * (π - q) := mul_nonneg hx (by linarith)
  have hab : x * q + x * (π - q) = π * x := by ring
  have e1 := sinh_mul_sinh_le ha hb
  have e2 := sinh_mul_sinh_le hb ha
  rw [hab] at e1
  rw [add_comm, hab, mul_comm (Real.sinh _)] at e2
  have hm := min_le_half_pi_sin h0.le h1.le
  rw [div_le_iff₀ (by positivity)]
  rcases le_total q (π - q) with h | h
  · rw [min_eq_left h] at hm
    calc Real.sinh (x * q) * Real.sinh (x * (π - q)) ≤ x * q * Real.cosh (π * x) := e1
      _ ≤ x * (π / 2 * Real.sin q) * Real.cosh (π * x) := by gcongr
      _ = π * x / 2 * (Real.sin q * Real.cosh (π * x)) := by ring
  · rw [min_eq_right h] at hm
    calc Real.sinh (x * q) * Real.sinh (x * (π - q)) ≤ x * (π - q) * Real.cosh (π * x) := e2
      _ ≤ x * (π / 2 * Real.sin q) * Real.cosh (π * x) := by gcongr
      _ = π * x / 2 * (Real.sin q * Real.cosh (π * x)) := by ring

lemma defect_term_nonneg {x q : ℝ} (hx : 0 ≤ x) (h0 : 0 < q) (h1 : q < π) :
    0 ≤ Real.sinh (x * q) * Real.sinh (x * (π - q)) / (Real.sin q * Real.cosh (π * x)) := by
  have hs : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hc : 0 < Real.cosh (π * x) := Real.cosh_pos _
  have ha : 0 ≤ Real.sinh (x * q) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hb : 0 ≤ Real.sinh (x * (π - q)) := Real.sinh_nonneg_iff.mpr (mul_nonneg hx (by linarith))
  positivity

/-- The defect `K_n(0) - K_n(r)`. -/
noncomputable def defect (n : ℕ) (r : ℝ) : ℝ :=
  ((1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n,
      Real.sinh (r*(π*k/n)) * Real.sinh (r*(π - π*k/n)) / Real.sin (π*k/n)) / Real.cosh (π*r)

lemma defect_summand (r q : ℝ) (h0 : 0 < q) (h1 : q < π) :
    0 ≤ Real.sinh (r * q) * Real.sinh (r * (π - q)) / Real.sin q / Real.cosh (π * r) ∧
    Real.sinh (r * q) * Real.sinh (r * (π - q)) / Real.sin q / Real.cosh (π * r) ≤ π * |r| / 2 := by
  rw [div_div]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    exact ⟨defect_term_nonneg hr h0 h1, defect_term_le hr h0 h1⟩
  · have hx : 0 ≤ -r := by linarith
    have e : Real.sinh (r * q) * Real.sinh (r * (π - q)) = Real.sinh ((-r) * q) * Real.sinh ((-r) * (π - q)) := by
      rw [neg_mul, neg_mul, Real.sinh_neg, Real.sinh_neg]; ring
    have e2 : Real.cosh (π * r) = Real.cosh (π * (-r)) := by rw [mul_neg, Real.cosh_neg]
    rw [abs_of_nonpos hr, e, e2]
    exact ⟨defect_term_nonneg hx h0 h1, defect_term_le hx h0 h1⟩

lemma defect_bounds (n : ℕ) (hn : 1 ≤ n) (r : ℝ) : 0 ≤ defect n r ∧ defect n r ≤ π * |r| / 2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ k ∈ Finset.Ioo 0 n, 0 < π * k / n ∧ π * k / n < π := by
    intro k hk
    simp only [Finset.mem_Ioo] at hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk.1
    have hkn : (k:ℝ) < n := by exact_mod_cast hk.2
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ hn0]; nlinarith [Real.pi_pos]
  have hsum : defect n r = (1 / (n:ℝ)) * ∑ k ∈ Finset.Ioo 0 n,
      Real.sinh (r * (π*k/n)) * Real.sinh (r * (π - π*k/n)) / Real.sin (π*k/n) / Real.cosh (π*r) := by
    unfold defect
    rw [mul_div_assoc, Finset.sum_div]
  rw [hsum]
  constructor
  · apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun k hk => (defect_summand r _ (hmem k hk).1 (hmem k hk).2).1
  · have hle : ∑ k ∈ Finset.Ioo 0 n,
        Real.sinh (r * (π*k/n)) * Real.sinh (r * (π - π*k/n)) / Real.sin (π*k/n) / Real.cosh (π*r)
        ≤ ∑ k ∈ Finset.Ioo 0 n, π * |r| / 2 :=
      Finset.sum_le_sum fun k hk => (defect_summand r _ (hmem k hk).1 (hmem k hk).2).2
    rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul] at hle
    have hB : 0 ≤ π * |r| / 2 := by positivity
    have hcard : ((n - 0 - 1 : ℕ) : ℝ) ≤ n := by
      have : n - 0 - 1 ≤ n := by omega
      exact_mod_cast this
    calc (1 / (n:ℝ)) * _ ≤ (1 / (n:ℝ)) * (((n - 0 - 1 : ℕ) : ℝ) * (π * |r| / 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (1 / (n:ℝ)) * ((n:ℝ) * (π * |r| / 2)) := by gcongr
      _ = π * |r| / 2 := by field_simp

lemma ellipticKernel_eq_defect (n : ℕ) (hn : 1 ≤ n) (r : ℝ) :
    ellipticKernel n r = (1 / (2 * (n:ℝ))) * ∑ k ∈ Finset.Ioo 0 n, 1 / Real.sin (π*k/n) - defect n r := by
  rw [ellipticKernel_eq n r hn]; rfl

/-- **Uniform bound.**  `|K_n(r) - log n/π| ≤ C + π|r|/2` for all `n`, `r`. -/
lemma ellipticKernel_dev_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (r : ℝ), |ellipticKernel n r - Real.log n / π| ≤ C + π * |r| / 2 := by
  obtain ⟨M, hM⟩ := (csc_mean_limit.norm).bddAbove_range
  have hM' : ∀ n : ℕ, ‖(1 / (2 * (n:ℝ))) * ∑ k ∈ Finset.Ioo 0 n, 1 / Real.sin (π*k/n) - Real.log n / π‖ ≤ M :=
    fun n => hM ⟨n, rfl⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM' 0)
  refine ⟨M, hM0, fun n r => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ellipticKernel]
    positivity
  · have hd := defect_bounds n hn r
    have := hM' n
    rw [ellipticKernel_eq_defect n hn r, Real.norm_eq_abs] at *
    rw [abs_le] at *
    constructor <;> nlinarith [this.1, this.2, hd.1, hd.2]

/-! ## Part 3 : the integrated limit (dominated convergence)

Hypotheses on the test function `h`: `h` and `r ↦ r h(r)` integrable (true for Schwartz `h` and for compactly
supported bounded measurable `h`).  No evenness is needed for the identity (the kernels are even in `r`). -/

lemma ellipticKernel_continuous (n : ℕ) : Continuous (ellipticKernel n) := by
  unfold ellipticKernel
  refine Continuous.div ?_ (by fun_prop) (fun r => (Real.cosh_pos _).ne')
  exact continuous_finsetSum _ (fun k _ => by fun_prop)

lemma ellipticTerm_continuous (n : ℕ) : Continuous (ellipticTerm n) := by
  unfold ellipticTerm
  exact (ellipticKernel_continuous n).div_const 2

lemma triKernel_sub_continuous (n : ℕ) :
    Continuous (fun r => triKernel n r - pslKernel r - Real.log n / (2 * π)) := by
  have : (fun r => triKernel n r - pslKernel r - Real.log n / (2 * π))
      = fun r => -(r * Real.tanh (π * r)) / (2 * n) + ellipticTerm n r - Real.log n / (2 * π) := by
    funext r; rw [triKernel_sub_pslKernel]
  rw [this]
  have ht : Continuous (fun r : ℝ => Real.tanh (π * r)) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun r => (Real.cosh_pos _).ne')
  have := ((continuous_id.mul ht).neg.div_const (2 * (n:ℝ))).add (ellipticTerm_continuous n)
  exact this.sub continuous_const

lemma triKernel_sub_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (r : ℝ),
      |triKernel n r - pslKernel r - Real.log n / (2 * π)| ≤ C + 2 * |r| := by
  obtain ⟨C, hC0, hC⟩ := ellipticKernel_dev_bound
  refine ⟨C, hC0, fun n r => ?_⟩
  have e : triKernel n r - pslKernel r - Real.log n / (2 * π)
      = -(r * Real.tanh (π * r)) / (2 * n) + (ellipticKernel n r - Real.log n / π) / 2 := by
    rw [triKernel_sub_pslKernel]; unfold ellipticTerm; ring
  rw [e]
  have h1 : |-(r * Real.tanh (π * r)) / (2 * (n:ℝ))| ≤ |r| / 2 := by
    rw [abs_div, abs_neg, abs_mul]
    have ht : |Real.tanh (π * r)| ≤ 1 := (Real.abs_tanh_lt_one _).le
    have h2 : |r| * |Real.tanh (π * r)| ≤ |r| := by
      calc |r| * |Real.tanh (π * r)| ≤ |r| * 1 := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
        _ = |r| := mul_one _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, mul_zero, div_zero, abs_zero]; positivity
    · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [abs_of_pos (by positivity : (0:ℝ) < 2 * n)]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg r]
  have h2 : |(ellipticKernel n r - Real.log n / π) / 2| ≤ (C + π * |r| / 2) / 2 := by
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right (hC n r) (by norm_num)
  have hπ := Real.pi_lt_four
  have hr := abs_nonneg r
  calc _ ≤ |-(r * Real.tanh (π * r)) / (2 * (n:ℝ))| + |(ellipticKernel n r - Real.log n / π) / 2| := abs_add_le _ _
    _ ≤ |r| / 2 + (C + π * |r| / 2) / 2 := add_le_add h1 h2
    _ ≤ C + 2 * |r| := by nlinarith

/-- **The integrated limit.**  For `h` with `h` and `r h(r)` integrable,
`∫ h (triKernel n − pslKernel) − (log n/2π) ∫ h  →  −(1/2π) ∫ h(r) [Re ψ(½ + ir) + log 2π] dr`.
(`(1/2π) ∫ h = g(0)`, so the divergent part is `g(0) log n`.) -/
theorem triangle_geometric_limit (h : ℝ → ℝ) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) :
    Tendsto (fun n : ℕ => (∫ r, h r * (triKernel n r - pslKernel r)) - (Real.log n / (2 * π)) * ∫ r, h r)
      atTop
      (𝓝 (∫ r, h r * (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π)))) := by
  obtain ⟨C, hC0, hC⟩ := triKernel_sub_bound
  set F : ℕ → ℝ → ℝ := fun n r => h r * (triKernel n r - pslKernel r - Real.log n / (2 * π)) with hF
  have hB : Integrable (fun r => C * ‖h r‖ + 2 * ‖r * h r‖) :=
    (hi.norm.const_mul C).add (hi1.norm.const_mul 2)
  have hbound : ∀ n : ℕ, ∀ r, ‖F n r‖ ≤ C * ‖h r‖ + 2 * ‖r * h r‖ := by
    intro n r
    simp only [hF, Real.norm_eq_abs, abs_mul]
    calc |h r| * |triKernel n r - pslKernel r - Real.log n / (2 * π)| ≤ |h r| * (C + 2 * |r|) :=
          mul_le_mul_of_nonneg_left (hC n r) (abs_nonneg _)
      _ = C * |h r| + 2 * (|r| * |h r|) := by ring
  have hmeas : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    hi.aestronglyMeasurable.mul (triKernel_sub_continuous n).aestronglyMeasurable
  have hFi : ∀ n, Integrable (F n) := fun n => Integrable.mono' hB (hmeas n) (Eventually.of_forall (hbound n))
  have hdom := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := F) (f := fun r => h r * (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π)))
    _ hmeas hB (fun n => Eventually.of_forall (hbound n))
    (Eventually.of_forall fun r => (triKernel_sub_limit r).const_mul (h r))
  refine hdom.congr (fun n => ?_)
  have e : (fun r => h r * (triKernel n r - pslKernel r)) = fun r => F n r + (Real.log n / (2 * π)) * h r := by
    funext r; simp only [hF]; ring
  have hint : Integrable (fun r => h r * (triKernel n r - pslKernel r)) := by
    rw [e]; exact (hFi n).add (hi.const_mul _)
  rw [e, integral_add (hFi n) (hi.const_mul _), integral_const_mul]
  ring

/-! ## Part 4 : comparison with the cusp's local term

The `ψ`-part of the parabolic term of `PSL₂(ℤ)` (Iwaniec Thm 10.2 with one cusp, `g(0) = (1/2π) ∫ h`):
`cuspPsiTerm h = -g(0) log 2 - (1/2π) ∫ h(r) Re ψ(1 + ir) dr`.  (The constant `h(0)/4 · tr(I - Φ(½))` and the
scattering term `-(1/4π) ∫ h φ'/φ(½ + ir)` are *not* part of it; see NOTES.md.)
The limit of the `(2,3,n)` side is `-(1/2π) ∫ h [Re ψ(½ + ir) + log 2π]`.  The exact difference is
`(1/2π) ∫ h(r) · cuspDiff(r) dr` with `cuspDiff r = Re ψ(1 + ir) - Re ψ(½ + ir) - log π`. -/

/-- `Re ψ(½ + ir)`. -/
noncomputable def reDigammaHalf (r : ℝ) : ℝ := (Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re

/-- `Re ψ(1 + ir)`. -/
noncomputable def reDigammaOne (r : ℝ) : ℝ := (Complex.digamma ((1 : ℂ) + r * Complex.I)).re

/-- The pointwise difference of the cusp's archimedean density `-(1/2π) Re ψ(1 + ir) - (1/2π) log 2`
and the `(2,3,n)` limit density `-(1/2π)(Re ψ(½ + ir) + log 2π)`, up to the factor `1/2π`. -/
noncomputable def cuspDiff (r : ℝ) : ℝ := reDigammaOne r - reDigammaHalf r - Real.log π

/-- `ψ`-part of the parabolic term of `PSL₂(ℤ)`: `-g(0) log 2 - (1/2π) ∫ h Re ψ(1 + ir)`. -/
noncomputable def cuspPsiTerm (h : ℝ → ℝ) : ℝ :=
  -((1 / (2 * π)) * ∫ r, h r) * Real.log 2 - (1 / (2 * π)) * ∫ r, h r * reDigammaOne r

/-- At `r = 0`: `cuspDiff 0 = 2 log 2 - log π = log (4/π)`. -/
lemma cuspDiff_zero : cuspDiff 0 = 2 * Real.log 2 - Real.log π := by
  unfold cuspDiff reDigammaOne reDigammaHalf
  have h1 : ((1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  have h2 : ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = 1 / 2 := by simp
  have hl : (Complex.log 2).re = Real.log 2 := by rw [Complex.log_re]; simp
  rw [h1, h2, Complex.digamma_one, Complex.digamma_one_half]
  simp [hl]
  ring

/-- Integrability of the `(2,3,n)` limit density against `h` comes for free from the uniform bound. -/
lemma integrable_h_reDigammaHalf (h : ℝ → ℝ) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) :
    Integrable (fun r => h r * reDigammaHalf r) := by
  obtain ⟨C, hC0, hC⟩ := triKernel_sub_bound
  set f : ℝ → ℝ := fun r => -(reDigammaHalf r + Real.log (2 * π)) / (2 * π) with hf
  have hlim : ∀ r, Tendsto (fun n : ℕ => triKernel n r - pslKernel r - Real.log n / (2 * π)) atTop (𝓝 (f r)) :=
    fun r => triKernel_sub_limit r
  have hfb : ∀ r, |f r| ≤ C + 2 * |r| := fun r =>
    le_of_tendsto' (hlim r).abs (fun n => hC n r)
  have hfm : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (triKernel_sub_continuous n).aestronglyMeasurable)
      (Eventually.of_forall hlim)
  have hB : Integrable (fun r => C * ‖h r‖ + 2 * ‖r * h r‖) :=
    (hi.norm.const_mul C).add (hi1.norm.const_mul 2)
  have hhf : Integrable (fun r => h r * f r) := by
    refine Integrable.mono' hB (hi.aestronglyMeasurable.mul hfm) (Eventually.of_forall fun r => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    calc |h r| * |f r| ≤ |h r| * (C + 2 * |r|) := mul_le_mul_of_nonneg_left (hfb r) (abs_nonneg _)
      _ = C * |h r| + 2 * (|r| * |h r|) := by ring
  have e : (fun r => h r * reDigammaHalf r)
      = fun r => (-(2 * π)) * (h r * f r) - Real.log (2 * π) * h r := by
    funext r
    simp only [hf]
    have : (2 * π) ≠ 0 := by positivity
    field_simp
    ring
  rw [e]
  exact (hhf.const_mul _).sub (hi.const_mul _)

/-- **Exact remainder against the cusp.**  If moreover `h Re ψ(1 + ir)` is integrable, then
`[∫ h (triKernel n − pslKernel) − g(0) log n] − cuspPsiTerm h  →  (1/2π) ∫ h(r) (Re ψ(1+ir) − Re ψ(½+ir) − log π) dr`. -/
theorem remainder_vs_cusp (h : ℝ → ℝ) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r))
    (hψ1 : Integrable (fun r => h r * reDigammaOne r)) :
    Tendsto (fun n : ℕ =>
        ((∫ r, h r * (triKernel n r - pslKernel r)) - Real.log n * ((1 / (2 * π)) * ∫ r, h r))
          - cuspPsiTerm h) atTop
      (𝓝 ((1 / (2 * π)) * ∫ r, h r * cuspDiff r)) := by
  have hψ2 := integrable_h_reDigammaHalf h hi hi1
  have hmain := (triangle_geometric_limit h hi hi1).sub_const (cuspPsiTerm h)
  have e1 : ∀ n : ℕ, (∫ r, h r * (triKernel n r - pslKernel r)) - (Real.log n / (2 * π)) * ∫ r, h r
      = (∫ r, h r * (triKernel n r - pslKernel r)) - Real.log n * ((1 / (2 * π)) * ∫ r, h r) := by
    intro n; ring
  simp only [e1] at hmain
  convert hmain using 2
  have e2 : (fun r => h r * (-(reDigammaHalf r + Real.log (2 * π)) / (2 * π)))
      = fun r => (-(1 / (2 * π))) * (h r * reDigammaHalf r) - (Real.log (2 * π) / (2 * π)) * h r := by
    funext r; ring
  have e3 : (fun r => h r * cuspDiff r)
      = fun r => h r * reDigammaOne r - h r * reDigammaHalf r - Real.log π * h r := by
    funext r; simp only [cuspDiff]; ring
  have hI2 : ∫ r, h r * (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π))
      = -(1 / (2 * π)) * (∫ r, h r * reDigammaHalf r) - (Real.log (2 * π) / (2 * π)) * ∫ r, h r := by
    have := congrArg (fun F => ∫ r, F r) e2
    simp only at this
    rw [show (fun r => h r * (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π)))
        = fun r => h r * (-(reDigammaHalf r + Real.log (2 * π)) / (2 * π)) from rfl, this,
      integral_sub (hψ2.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
  have hI3 : ∫ r, h r * cuspDiff r
      = (∫ r, h r * reDigammaOne r) - (∫ r, h r * reDigammaHalf r) - Real.log π * ∫ r, h r := by
    rw [e3, integral_sub (f := fun r => h r * reDigammaOne r - h r * reDigammaHalf r)
      (g := fun r => Real.log π * h r) (hψ1.sub hψ2) (hi.const_mul _),
      integral_sub (f := fun r => h r * reDigammaOne r) (g := fun r => h r * reDigammaHalf r) hψ1 hψ2,
      integral_const_mul]
  rw [hI2, hI3]
  unfold cuspPsiTerm
  have hlog : Real.log (2 * π) = Real.log 2 + Real.log π := Real.log_mul (by norm_num) Real.pi_pos.ne'
  rw [hlog]
  generalize (∫ r, h r) = A
  generalize (∫ r, h r * reDigammaOne r) = B
  generalize (∫ r, h r * reDigammaHalf r) = Cc
  have : (2 * π) ≠ 0 := by positivity
  field_simp
  ring

/-! ## Part 5 : discharging the integrability of `h · Re ψ(1 + ir)`

`Re ψ(1 + ir) - Re ψ(½ + ir)` is bounded (`r ≠ 0`): the two digamma series differ termwise by
`1/(z+n+1) - 1/(z'+n+1)` with `z - z' = ½`, of size `≤ 1/(2(n+1)²)`.  Together with the linear bound on
`Re ψ(½ + ir)` (from the uniform kernel bound) this gives `|Re ψ(1 + ir)| ≤ A + B|r|` a.e., and
`r ↦ Re ψ(1 + ir)` is continuous off `r = 0`. -/

lemma mem_integerComplement_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z ∈ Complex.integerComplement := by
  rintro ⟨n, hn⟩
  have := congrArg Complex.im hn
  simp at this
  exact h this.symm

lemma reDigammaOne_sub_half_bound : ∃ M : ℝ, ∀ r : ℝ, r ≠ 0 → |reDigammaOne r - reDigammaHalf r| ≤ M := by
  have h1 : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ)) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have hg : Summable (fun n : ℕ => 1 / (2 * ((n:ℝ) + 1) ^ 2)) := by
    refine (h1.mul_left (1/2)).congr (fun n => ?_)
    push_cast; field_simp
  refine ⟨(∑' n : ℕ, 1 / (2 * ((n:ℝ) + 1) ^ 2)) + 3, fun r hr => ?_⟩
  set z : ℂ := 1 + r * Complex.I with hzdef
  set z' : ℂ := (1/2 : ℂ) + r * Complex.I with hz'def
  have hz : z ∈ Complex.integerComplement := mem_integerComplement_of_im_ne (by simp [hzdef, hr])
  have hz' : z' ∈ Complex.integerComplement := mem_integerComplement_of_im_ne (by simp [hz'def, hr])
  have hD := (Zeta23.DigammaSeries.hasSum_digamma_series hz').sub
    (Zeta23.DigammaSeries.hasSum_digamma_series hz)
  have hterm : ∀ n : ℕ,
      ‖(1 / ((n : ℂ) + 1) - 1 / (z' + n + 1)) - (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))‖
        ≤ 1 / (2 * ((n:ℝ) + 1) ^ 2) := by
    intro n
    set u : ℂ := z + n + 1 with hu
    set v : ℂ := z' + n + 1 with hv
    have hure : u.re = (n:ℝ) + 2 := by simp [hu, hzdef]; ring
    have hvre : v.re = (n:ℝ) + 3/2 := by simp [hv, hz'def]; ring
    have hun : (n:ℝ) + 2 ≤ ‖u‖ := hure ▸ Complex.re_le_norm u
    have hvn : (n:ℝ) + 3/2 ≤ ‖v‖ := hvre ▸ Complex.re_le_norm v
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hun; linarith
    have hv0 : v ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hvn; linarith
    have hvu : v - u = -(1/2 : ℂ) := by simp only [hu, hv, hzdef, hz'def]; ring
    have e : (1 / ((n : ℂ) + 1) - 1 / v) - (1 / ((n : ℂ) + 1) - 1 / u) = (v - u) / (u * v) := by
      field_simp; ring
    rw [e, norm_div, norm_mul, hvu]
    have hn' : ‖-(1/2 : ℂ)‖ = 1/2 := by simp
    rw [hn']
    have hpos : 0 < ‖u‖ * ‖v‖ := by positivity
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith [mul_le_mul hun hvn (by positivity) (by linarith : (0:ℝ) ≤ ‖u‖)]
  have hnorm := HasSum.norm_le_of_bounded hD hg.hasSum hterm
  have e1 : ‖(1 : ℂ) / z‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have : (1:ℝ) ≤ ‖z‖ := by
      have := Complex.re_le_norm z; simpa [hzdef] using this
    exact div_le_self zero_le_one this
  have e2 : ‖(1 : ℂ) / z'‖ ≤ 2 := by
    rw [norm_div, norm_one]
    have : (1/2:ℝ) ≤ ‖z'‖ := by
      have := Complex.re_le_norm z'; simpa [hz'def] using this
    rw [div_le_iff₀ (by linarith)]; linarith
  have hid : (Complex.digamma z' + (Real.eulerMascheroniConstant : ℂ) + 1 / z')
      - (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z)
      = (Complex.digamma z' - Complex.digamma z) + (1 / z' - 1 / z) := by ring
  rw [hid] at hnorm
  have h3 : ‖Complex.digamma z' - Complex.digamma z‖
      ≤ (∑' n : ℕ, 1 / (2 * ((n:ℝ) + 1) ^ 2)) + 3 := by
    have h4 : ‖(Complex.digamma z' - Complex.digamma z)‖
        ≤ ‖(Complex.digamma z' - Complex.digamma z) + (1 / z' - 1 / z)‖ + ‖1 / z' - 1 / z‖ := by
      calc _ = ‖(Complex.digamma z' - Complex.digamma z)
            + (1 / z' - 1 / z) - (1 / z' - 1 / z)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have h5 : ‖1 / z' - 1 / z‖ ≤ 3 := by
      calc _ ≤ ‖1 / z'‖ + ‖1 / z‖ := norm_sub_le _ _
        _ ≤ 3 := by linarith
    linarith
  have hre : reDigammaOne r - reDigammaHalf r = -((Complex.digamma z' - Complex.digamma z).re) := by
    simp [reDigammaOne, reDigammaHalf, hzdef, hz'def]
  rw [hre, abs_neg]
  exact (Complex.abs_re_le_norm _).trans h3

lemma reDigammaHalf_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, |reDigammaHalf r| ≤ A + 4 * π * |r| := by
  obtain ⟨C, hC0, hC⟩ := triKernel_sub_bound
  refine ⟨2 * π * C + |Real.log (2 * π)|, by positivity, fun r => ?_⟩
  have hf : |(-(reDigammaHalf r + Real.log (2 * π)) / (2 * π))| ≤ C + 2 * |r| :=
    le_of_tendsto' (triKernel_sub_limit r).abs (fun n => hC n r)
  have hπ : (2 * π) ≠ 0 := by positivity
  have e : reDigammaHalf r
      = (-(2 * π)) * ((-(reDigammaHalf r + Real.log (2 * π)) / (2 * π))) - Real.log (2 * π) := by
    field_simp; ring
  calc |reDigammaHalf r|
      = |(-(2 * π)) * ((-(reDigammaHalf r + Real.log (2 * π)) / (2 * π))) - Real.log (2 * π)| := by
        rw [← e]
    _ ≤ |(-(2 * π)) * ((-(reDigammaHalf r + Real.log (2 * π)) / (2 * π)))| + |Real.log (2 * π)| :=
        abs_sub _ _
    _ = 2 * π * |(-(reDigammaHalf r + Real.log (2 * π)) / (2 * π))| + |Real.log (2 * π)| := by
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    _ ≤ 2 * π * (C + 2 * |r|) + |Real.log (2 * π)| := by gcongr
    _ = 2 * π * C + |Real.log (2 * π)| + 4 * π * |r| := by ring

lemma reDigammaOne_continuousOn : ContinuousOn reDigammaOne {0}ᶜ := by
  intro r hr
  have hr' : r ≠ 0 := hr
  have hd : ContinuousAt Complex.digamma ((1 : ℂ) + r * Complex.I) :=
    (Zeta23.Stirling.differentiableAt_digamma
      (mem_integerComplement_of_im_ne (by simpa using hr'))).continuousAt
  have hg : ContinuousAt (fun r : ℝ => (1 : ℂ) + r * Complex.I) r :=
    (by fun_prop : Continuous (fun r : ℝ => (1 : ℂ) + r * Complex.I)).continuousAt
  have hc := ContinuousAt.comp (g := Complex.digamma) (f := fun r : ℝ => (1 : ℂ) + r * Complex.I) hd hg
  exact (Complex.continuous_re.continuousAt.comp hc).continuousWithinAt

lemma integrable_h_reDigammaOne (h : ℝ → ℝ) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) :
    Integrable (fun r => h r * reDigammaOne r) := by
  obtain ⟨A, hA0, hA⟩ := reDigammaHalf_bound
  obtain ⟨M, hM⟩ := reDigammaOne_sub_half_bound
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 1 one_ne_zero)
  have hB : Integrable (fun r => (A + M) * ‖h r‖ + 4 * π * ‖r * h r‖) :=
    (hi.norm.const_mul _).add (hi1.norm.const_mul _)
  have hmeas : AEStronglyMeasurable reDigammaOne volume := by
    have := reDigammaOne_continuousOn.aestronglyMeasurable (μ := volume) (measurableSet_singleton (0:ℝ)).compl
    rwa [MeasureTheory.restrict_compl_singleton] at this
  refine Integrable.mono' hB (hi.aestronglyMeasurable.mul hmeas) ?_
  filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem volume] with r hr
  have hr0 : r ≠ 0 := hr
  have h1 : |reDigammaOne r| ≤ A + 4 * π * |r| + M := by
    have := abs_sub_abs_le_abs_sub (reDigammaOne r) (reDigammaHalf r)
    linarith [hA r, hM r hr0]
  simp only [Real.norm_eq_abs, abs_mul]
  calc |h r| * |reDigammaOne r| ≤ |h r| * (A + 4 * π * |r| + M) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (A + M) * |h r| + 4 * π * (|r| * |h r|) := by ring

/-- **The exact remainder against the cusp, unconditionally** (hypotheses on `h` only: `h` and `r h(r)` integrable).
`[∫ h (triKernel n − pslKernel) − g(0) log n] − cuspPsiTerm h → (1/2π) ∫ h(r) (Re ψ(1+ir) − Re ψ(½+ir) − log π) dr`,
with `g(0) = (1/2π) ∫ h`. -/
theorem remainder_vs_cusp_unconditional (h : ℝ → ℝ) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) :
    Tendsto (fun n : ℕ =>
        ((∫ r, h r * (triKernel n r - pslKernel r)) - Real.log n * ((1 / (2 * π)) * ∫ r, h r))
          - cuspPsiTerm h) atTop
      (𝓝 ((1 / (2 * π)) * ∫ r, h r * cuspDiff r)) :=
  remainder_vs_cusp h hi hi1 (integrable_h_reDigammaOne h hi hi1)


/-! ## Part 6 : the non-hyperbolic kernel of every triangle group `(p,q,s)`

Orders live in `ℕ∞`; `⊤` is a cusp.  `invOrd m = 1/m` for `m` finite and `0` for `⊤` (junk value `0` for `m = 0`, never used:
a triangle group has orders `≥ 2`).  `ellTerm m` is the Selberg elliptic term of one elliptic point of order `m`
(`ellipticTerm`, Part 1), and `0` for a cusp (`ellipticTerm 0 = 0`: the cusp enters through the parabolic term, not here).
`groupArea p q s = 2π (1 - 1/p - 1/q - 1/s)` (`= (2π)(−χ)` of the orbifold; negative for spherical triples). -/

/-- `1/m`, with `1/⊤ = 0`. -/
noncomputable def invOrd (m : ℕ∞) : ℝ := ((m.toNat : ℕ) : ℝ)⁻¹

/-- Selberg elliptic term of one point of order `m`; `0` at a cusp `m = ⊤`. -/
noncomputable def ellTerm (m : ℕ∞) (r : ℝ) : ℝ := ellipticTerm m.toNat r

/-- Area of the `(p,q,s)` orbifold, `2π (1 - 1/p - 1/q - 1/s)`; a cusp has `1/⊤ = 0`. -/
noncomputable def groupArea (p q s : ℕ∞) : ℝ := 2 * π * (1 - invOrd p - invOrd q - invOrd s)

/-- Non-hyperbolic geometric density of the `(p,q,s)` triangle group: identity term + the three corner terms.
With `s = ⊤` it is the non-hyperbolic, non-parabolic density of the group with one cusp (as `pslKernel` for `(2,3,⊤)`). -/
noncomputable def nhKernel (p q s : ℕ∞) (r : ℝ) : ℝ :=
  identityKernel (groupArea p q s) r + ellTerm p r + ellTerm q r + ellTerm s r

lemma invOrd_top : invOrd ⊤ = 0 := by simp [invOrd]

lemma invOrd_coe (n : ℕ) : invOrd (n : ℕ∞) = 1 / (n : ℝ) := by simp [invOrd]

lemma invOrd_ofNat (n : ℕ) [n.AtLeastTwo] : invOrd (OfNat.ofNat n : ℕ∞) = 1 / (n : ℝ) := by
  simp [invOrd]

lemma ellipticTerm_zero (r : ℝ) : ellipticTerm 0 r = 0 := by
  simp [ellipticTerm, ellipticKernel]

lemma ellTerm_top (r : ℝ) : ellTerm ⊤ r = 0 := by
  simp [ellTerm, ellipticTerm_zero]

lemma ellTerm_coe (n : ℕ) (r : ℝ) : ellTerm (n : ℕ∞) r = ellipticTerm n r := by
  simp [ellTerm]

lemma ellTerm_ofNat (n : ℕ) [n.AtLeastTwo] (r : ℝ) : ellTerm (OfNat.ofNat n : ℕ∞) r = ellipticTerm n r := by
  simp [ellTerm]

/-- The `(2,3,n)` ladder and `PSL₂(ℤ)` are the `(2,3,·)` members of the family. -/
lemma nhKernel_two_three_coe (n : ℕ) (r : ℝ) : nhKernel 2 3 (n : ℕ∞) r = triKernel n r := by
  unfold nhKernel groupArea triKernel identityKernel triangleArea
  rw [invOrd_ofNat 2, invOrd_ofNat 3, invOrd_coe, ellTerm_ofNat 2, ellTerm_ofNat 3, ellTerm_coe]
  push_cast
  congr 3
  ring

lemma nhKernel_two_three_top (r : ℝ) : nhKernel 2 3 ⊤ r = pslKernel r := by
  unfold nhKernel groupArea pslKernel identityKernel psl2Area
  rw [invOrd_ofNat 2, invOrd_ofNat 3, invOrd_top, ellTerm_ofNat 2, ellTerm_ofNat 3, ellTerm_top]
  push_cast
  have : 2 * π * (1 - 1 / 2 - 1 / 3 - 0) = π / 3 := by ring
  rw [this]
  ring

/-- **(a) The corners `p`, `q` cancel exactly.**  For every `p q : ℕ∞` (whatever they are) the `(p,q,n)` kernel minus the
`(p,q,∞)` kernel is `-(r tanh πr)/(2n) + ellipticTerm n r`: only the area deficit `-2π/n` and the new corner `n` remain. -/
theorem nhKernel_sub_cusp (p q : ℕ∞) (n : ℕ) (r : ℝ) :
    nhKernel p q (n : ℕ∞) r - nhKernel p q ⊤ r = -(r * Real.tanh (π * r)) / (2 * n) + ellipticTerm n r := by
  unfold nhKernel groupArea identityKernel
  rw [invOrd_coe, invOrd_top, ellTerm_coe, ellTerm_top]
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- The difference does not depend on `(p, q)`: it is the `(2,3,n) - PSL₂(ℤ)` difference of `TriangleGeometric`. -/
theorem nhKernel_sub_cusp_eq_tri (p q : ℕ∞) (n : ℕ) (r : ℝ) :
    nhKernel p q (n : ℕ∞) r - nhKernel p q ⊤ r = triKernel n r - pslKernel r := by
  rw [nhKernel_sub_cusp, triKernel_sub_pslKernel]

/-- Area bookkeeping, any `(p,q)`: `Area(p,q,n) - Area(p,q,∞) = -2π/n`. -/
theorem groupArea_sub_cusp (p q : ℕ∞) (n : ℕ) :
    groupArea p q (n : ℕ∞) - groupArea p q ⊤ = -(2 * π) / n := by
  unfold groupArea
  rw [invOrd_coe, invOrd_top]
  ring

/-- **Pointwise limit, every `(p,q)`.**  `nhKernel p q n r - nhKernel p q ⊤ r - log n/(2π) → -(Re ψ(½+ir) + log 2π)/(2π)`,
the same limit for every pair of corners. -/
theorem nhKernel_sub_cusp_limit (p q : ℕ∞) (r : ℝ) :
    Tendsto (fun n : ℕ => nhKernel p q (n : ℕ∞) r - nhKernel p q ⊤ r - Real.log n / (2 * π)) atTop
      (𝓝 (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π))) := by
  simp only [nhKernel_sub_cusp_eq_tri]
  exact triKernel_sub_limit r

/-- **Integrated limit, every `(p,q)`** (`h`, `r h(r)` integrable):
`∫ h (nh(p,q,n) − nh(p,q,∞)) − (log n/2π) ∫ h → −(1/2π) ∫ h(r) [Re ψ(½+ir) + log 2π] dr`. -/
theorem nh_geometric_limit (p q : ℕ∞) (h : ℝ → ℝ) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) :
    Tendsto (fun n : ℕ => (∫ r, h r * (nhKernel p q (n : ℕ∞) r - nhKernel p q ⊤ r))
        - (Real.log n / (2 * π)) * ∫ r, h r) atTop
      (𝓝 (∫ r, h r * (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π)))) := by
  simp only [nhKernel_sub_cusp_eq_tri]
  exact triangle_geometric_limit h hi hi1

/-- **The exact remainder against the cusp's local `ψ`-term, every `(p,q)`** (same as `remainder_vs_cusp_unconditional`).
`cuspPsiTerm` is the universal local part `−g(0) log 2 − (1/2π) ∫ h Re ψ(1+ir)` of a width-one cusp's parabolic term. -/
theorem nh_remainder_vs_cusp (p q : ℕ∞) (h : ℝ → ℝ) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) :
    Tendsto (fun n : ℕ =>
        ((∫ r, h r * (nhKernel p q (n : ℕ∞) r - nhKernel p q ⊤ r)) - Real.log n * ((1 / (2 * π)) * ∫ r, h r))
          - cuspPsiTerm h) atTop
      (𝓝 ((1 / (2 * π)) * ∫ r, h r * cuspDiff r)) := by
  simp only [nhKernel_sub_cusp_eq_tri]
  exact remainder_vs_cusp_unconditional h hi hi1

/-! ### (b) Two groups against each other -/

/-- **Exact difference of two triangle groups with the same third corner.**  Only the area and the corners that differ
survive; `s` (an order or a cusp) drops out. -/
theorem nhKernel_corner_diff (p q p' q' s : ℕ∞) (r : ℝ) :
    nhKernel p q s r - nhKernel p' q' s r
      = identityKernel (2 * π * (invOrd p' + invOrd q' - invOrd p - invOrd q)) r
          + ellTerm p r + ellTerm q r - ellTerm p' r - ellTerm q' r := by
  unfold nhKernel groupArea identityKernel
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- **All of the group dependence sits in the cusp kernel**: the `(p,q,∞)` kernels differ exactly as the `(p,q,n)`
rungs do, for every `n`, so the difference of the limits (`nh_geometric_limit` is the same for both) is carried by the
`n`-independent function `nhKernel p q ⊤ − nhKernel p' q' ⊤`. -/
theorem nhKernel_cusp_diff_eq_rung_diff (p q p' q' : ℕ∞) (n : ℕ) (r : ℝ) :
    nhKernel p q ⊤ r - nhKernel p' q' ⊤ r = nhKernel p q (n : ℕ∞) r - nhKernel p' q' (n : ℕ∞) r := by
  rw [nhKernel_corner_diff, nhKernel_corner_diff]

/-- The two ladders `(p,q,n)` and `(p',q',n)` differ, after subtracting their cusp kernels and `log n/2π`, by exactly
zero: the subtracted sequences coincide termwise. -/
theorem nhKernel_ladders_coincide (p q p' q' : ℕ∞) (n : ℕ) (r : ℝ) :
    (nhKernel p q (n : ℕ∞) r - nhKernel p q ⊤ r - Real.log n / (2 * π))
      = (nhKernel p' q' (n : ℕ∞) r - nhKernel p' q' ⊤ r - Real.log n / (2 * π)) := by
  rw [nhKernel_sub_cusp_eq_tri, nhKernel_sub_cusp_eq_tri]

/-- Area of the `(2,4,n)` orbifold minus that of `(2,3,n)`: `π/6`, for every third corner. -/
theorem groupArea_two_four_sub_two_three (s : ℕ∞) : groupArea 2 4 s - groupArea 2 3 s = π / 6 := by
  unfold groupArea
  rw [invOrd_ofNat 2, invOrd_ofNat 3, invOrd_ofNat 4]
  push_cast
  ring

/-- `(2,4,s) − (2,3,s)`: `(r tanh πr)/24 + ellipticTerm 4 − ellipticTerm 3`, for every `s : ℕ∞` (a finite order or a cusp). -/
theorem nhKernel_two_four_sub_two_three (s : ℕ∞) (r : ℝ) :
    nhKernel 2 4 s r - nhKernel 2 3 s r
      = (r * Real.tanh (π * r)) / 24 + ellipticTerm 4 r - ellipticTerm 3 r := by
  rw [nhKernel_corner_diff, ellTerm_ofNat 2, ellTerm_ofNat 3, ellTerm_ofNat 4]
  unfold identityKernel
  rw [invOrd_ofNat 3, invOrd_ofNat 4]
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  push_cast
  field_simp
  ring

/-! ## Part 7 : closed forms, Bring, Klein, Bolza

`ellipticTerm m r = Σ_{k=1}^{m-1} cosh((π − 2πk/m) r) / (4 m sin(πk/m) cosh πr)`; the terms `k` and `m−k` are equal, so
each is a sum of `⌊m/2⌋` cosh's over `cosh πr`.  Checked against `∫ ellipticTerm m = (m − 1/m)/12` by hand
(`∫ cosh(ar)/cosh(πr) dr = 1/cos(a/2)`), see `NOTES.md`. -/

/-- Order 2 (Fricke): `1/(8 cosh πr)`, half of `ellipticKernel_two`. -/
theorem ellipticTerm_two (r : ℝ) : ellipticTerm 2 r = 1 / (8 * Real.cosh (π * r)) := by
  rw [ellipticTerm_eq]
  have hI : Finset.Ioo 0 2 = {1} := by decide
  rw [hI, Finset.sum_singleton]
  have e1 : (π - 2 * π * ((1:ℕ):ℝ) / ((2:ℕ):ℝ)) * r = 0 := by push_cast; ring
  have e2 : Real.sin (π * ((1:ℕ):ℝ) / ((2:ℕ):ℝ)) = 1 := by
    rw [show π * ((1:ℕ):ℝ) / ((2:ℕ):ℝ) = π / 2 by push_cast; ring]
    exact Real.sin_pi_div_two
  rw [e1, e2, Real.cosh_zero]
  push_cast
  ring

/-- Order 3: `cosh(πr/3) / (3√3 cosh πr)`. -/
theorem ellipticTerm_three (r : ℝ) :
    ellipticTerm 3 r = Real.cosh (π * r / 3) / (3 * √3 * Real.cosh (π * r)) := by
  rw [ellipticTerm_eq]
  have hI : Finset.Ioo 0 3 = {1, 2} := by decide
  rw [hI, Finset.sum_pair (by decide)]
  have e1 : (π - 2 * π * ((1:ℕ):ℝ) / ((3:ℕ):ℝ)) * r = π * r / 3 := by push_cast; ring
  have e2 : (π - 2 * π * ((2:ℕ):ℝ) / ((3:ℕ):ℝ)) * r = -(π * r / 3) := by push_cast; ring
  have s1 : Real.sin (π * ((1:ℕ):ℝ) / ((3:ℕ):ℝ)) = √3 / 2 := by
    rw [show π * ((1:ℕ):ℝ) / ((3:ℕ):ℝ) = π / 3 by push_cast; ring]
    exact Real.sin_pi_div_three
  have s2 : Real.sin (π * ((2:ℕ):ℝ) / ((3:ℕ):ℝ)) = √3 / 2 := by
    rw [show π * ((2:ℕ):ℝ) / ((3:ℕ):ℝ) = π - π / 3 by push_cast; ring, Real.sin_pi_sub]
    exact Real.sin_pi_div_three
  rw [e1, e2, s1, s2, Real.cosh_neg]
  have h3 : (0:ℝ) < √3 := by positivity
  have hc := Real.cosh_pos (π * r)
  push_cast
  field_simp
  ring

/-- Order 4: `(cosh(πr/2)/(4√2) + 1/16) / cosh πr`. -/
theorem ellipticTerm_four (r : ℝ) :
    ellipticTerm 4 r = (Real.cosh (π * r / 2) / (4 * √2) + 1 / 16) / Real.cosh (π * r) := by
  rw [ellipticTerm_eq]
  have hI : Finset.Ioo 0 4 = {1, 2, 3} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have e1 : (π - 2 * π * ((1:ℕ):ℝ) / ((4:ℕ):ℝ)) * r = π * r / 2 := by push_cast; ring
  have e2 : (π - 2 * π * ((2:ℕ):ℝ) / ((4:ℕ):ℝ)) * r = 0 := by push_cast; ring
  have e3 : (π - 2 * π * ((3:ℕ):ℝ) / ((4:ℕ):ℝ)) * r = -(π * r / 2) := by push_cast; ring
  have s1 : Real.sin (π * ((1:ℕ):ℝ) / ((4:ℕ):ℝ)) = √2 / 2 := by
    rw [show π * ((1:ℕ):ℝ) / ((4:ℕ):ℝ) = π / 4 by push_cast; ring]
    exact Real.sin_pi_div_four
  have s2 : Real.sin (π * ((2:ℕ):ℝ) / ((4:ℕ):ℝ)) = 1 := by
    rw [show π * ((2:ℕ):ℝ) / ((4:ℕ):ℝ) = π / 2 by push_cast; ring]
    exact Real.sin_pi_div_two
  have s3 : Real.sin (π * ((3:ℕ):ℝ) / ((4:ℕ):ℝ)) = √2 / 2 := by
    rw [show π * ((3:ℕ):ℝ) / ((4:ℕ):ℝ) = π - π / 4 by push_cast; ring, Real.sin_pi_sub]
    exact Real.sin_pi_div_four
  rw [e1, e2, e3, s1, s2, s3, Real.cosh_neg, Real.cosh_zero]
  have h2 : (0:ℝ) < √2 := by positivity
  have hc := Real.cosh_pos (π * r)
  push_cast
  field_simp
  ring

/-- Order 5: `(cosh(3πr/5)/sin(π/5) + cosh(πr/5)/sin(2π/5)) / (10 cosh πr)`. -/
theorem ellipticTerm_five (r : ℝ) :
    ellipticTerm 5 r = (Real.cosh (3 * π * r / 5) / Real.sin (π / 5)
      + Real.cosh (π * r / 5) / Real.sin (2 * π / 5)) / (10 * Real.cosh (π * r)) := by
  rw [ellipticTerm_eq]
  have hI : Finset.Ioo 0 5 = {1, 2, 3, 4} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have e1 : (π - 2 * π * ((1:ℕ):ℝ) / ((5:ℕ):ℝ)) * r = 3 * π * r / 5 := by push_cast; ring
  have e2 : (π - 2 * π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ)) * r = π * r / 5 := by push_cast; ring
  have e3 : (π - 2 * π * ((3:ℕ):ℝ) / ((5:ℕ):ℝ)) * r = -(π * r / 5) := by push_cast; ring
  have e4 : (π - 2 * π * ((4:ℕ):ℝ) / ((5:ℕ):ℝ)) * r = -(3 * π * r / 5) := by push_cast; ring
  have s1 : Real.sin (π * ((1:ℕ):ℝ) / ((5:ℕ):ℝ)) = Real.sin (π / 5) := by
    congr 1; push_cast; ring
  have s2 : Real.sin (π * ((2:ℕ):ℝ) / ((5:ℕ):ℝ)) = Real.sin (2 * π / 5) := by
    congr 1; push_cast; ring
  have s3 : Real.sin (π * ((3:ℕ):ℝ) / ((5:ℕ):ℝ)) = Real.sin (2 * π / 5) := by
    rw [← Real.sin_pi_sub]; congr 1; push_cast; ring
  have s4 : Real.sin (π * ((4:ℕ):ℝ) / ((5:ℕ):ℝ)) = Real.sin (π / 5) := by
    rw [← Real.sin_pi_sub]; congr 1; push_cast; ring
  have p1 : 0 < Real.sin (π / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have p2 : 0 < Real.sin (2 * π / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [e1, e2, e3, e4, s1, s2, s3, s4, Real.cosh_neg, Real.cosh_neg]
  have hc := Real.cosh_pos (π * r)
  push_cast
  field_simp
  ring

/-- Order 7: `(cosh(5πr/7)/sin(π/7) + cosh(3πr/7)/sin(2π/7) + cosh(πr/7)/sin(3π/7)) / (14 cosh πr)`. -/
theorem ellipticTerm_seven (r : ℝ) :
    ellipticTerm 7 r = (Real.cosh (5 * π * r / 7) / Real.sin (π / 7)
      + Real.cosh (3 * π * r / 7) / Real.sin (2 * π / 7)
      + Real.cosh (π * r / 7) / Real.sin (3 * π / 7)) / (14 * Real.cosh (π * r)) := by
  rw [ellipticTerm_eq]
  have hI : Finset.Ioo 0 7 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have e1 : (π - 2 * π * ((1:ℕ):ℝ) / ((7:ℕ):ℝ)) * r = 5 * π * r / 7 := by push_cast; ring
  have e2 : (π - 2 * π * ((2:ℕ):ℝ) / ((7:ℕ):ℝ)) * r = 3 * π * r / 7 := by push_cast; ring
  have e3 : (π - 2 * π * ((3:ℕ):ℝ) / ((7:ℕ):ℝ)) * r = π * r / 7 := by push_cast; ring
  have e4 : (π - 2 * π * ((4:ℕ):ℝ) / ((7:ℕ):ℝ)) * r = -(π * r / 7) := by push_cast; ring
  have e5 : (π - 2 * π * ((5:ℕ):ℝ) / ((7:ℕ):ℝ)) * r = -(3 * π * r / 7) := by push_cast; ring
  have e6 : (π - 2 * π * ((6:ℕ):ℝ) / ((7:ℕ):ℝ)) * r = -(5 * π * r / 7) := by push_cast; ring
  have s1 : Real.sin (π * ((1:ℕ):ℝ) / ((7:ℕ):ℝ)) = Real.sin (π / 7) := by
    congr 1; push_cast; ring
  have s2 : Real.sin (π * ((2:ℕ):ℝ) / ((7:ℕ):ℝ)) = Real.sin (2 * π / 7) := by
    congr 1; push_cast; ring
  have s3 : Real.sin (π * ((3:ℕ):ℝ) / ((7:ℕ):ℝ)) = Real.sin (3 * π / 7) := by
    congr 1; push_cast; ring
  have s4 : Real.sin (π * ((4:ℕ):ℝ) / ((7:ℕ):ℝ)) = Real.sin (3 * π / 7) := by
    rw [← Real.sin_pi_sub]; congr 1; push_cast; ring
  have s5 : Real.sin (π * ((5:ℕ):ℝ) / ((7:ℕ):ℝ)) = Real.sin (2 * π / 7) := by
    rw [← Real.sin_pi_sub]; congr 1; push_cast; ring
  have s6 : Real.sin (π * ((6:ℕ):ℝ) / ((7:ℕ):ℝ)) = Real.sin (π / 7) := by
    rw [← Real.sin_pi_sub]; congr 1; push_cast; ring
  have p1 : 0 < Real.sin (π / 7) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have p2 : 0 < Real.sin (2 * π / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have p3 : 0 < Real.sin (3 * π / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [e1, e2, e3, e4, e5, e6, s1, s2, s3, s4, s5, s6, Real.cosh_neg, Real.cosh_neg, Real.cosh_neg]
  have hc := Real.cosh_pos (π * r)
  push_cast
  field_simp
  ring

/-- Order 8: `(cosh(3πr/4)/sin(π/8) + √2 cosh(πr/2) + cosh(πr/4)/sin(3π/8) + 1/2) / (16 cosh πr)`. -/
theorem ellipticTerm_eight (r : ℝ) :
    ellipticTerm 8 r = (Real.cosh (3 * π * r / 4) / Real.sin (π / 8) + √2 * Real.cosh (π * r / 2)
      + Real.cosh (π * r / 4) / Real.sin (3 * π / 8) + 1 / 2) / (16 * Real.cosh (π * r)) := by
  rw [ellipticTerm_eq]
  have hI : Finset.Ioo 0 8 = {1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have e1 : (π - 2 * π * ((1:ℕ):ℝ) / ((8:ℕ):ℝ)) * r = 3 * π * r / 4 := by push_cast; ring
  have e2 : (π - 2 * π * ((2:ℕ):ℝ) / ((8:ℕ):ℝ)) * r = π * r / 2 := by push_cast; ring
  have e3 : (π - 2 * π * ((3:ℕ):ℝ) / ((8:ℕ):ℝ)) * r = π * r / 4 := by push_cast; ring
  have e4 : (π - 2 * π * ((4:ℕ):ℝ) / ((8:ℕ):ℝ)) * r = 0 := by push_cast; ring
  have e5 : (π - 2 * π * ((5:ℕ):ℝ) / ((8:ℕ):ℝ)) * r = -(π * r / 4) := by push_cast; ring
  have e6 : (π - 2 * π * ((6:ℕ):ℝ) / ((8:ℕ):ℝ)) * r = -(π * r / 2) := by push_cast; ring
  have e7 : (π - 2 * π * ((7:ℕ):ℝ) / ((8:ℕ):ℝ)) * r = -(3 * π * r / 4) := by push_cast; ring
  have s1 : Real.sin (π * ((1:ℕ):ℝ) / ((8:ℕ):ℝ)) = Real.sin (π / 8) := by
    congr 1; push_cast; ring
  have s2 : Real.sin (π * ((2:ℕ):ℝ) / ((8:ℕ):ℝ)) = √2 / 2 := by
    rw [show π * ((2:ℕ):ℝ) / ((8:ℕ):ℝ) = π / 4 by push_cast; ring]
    exact Real.sin_pi_div_four
  have s3 : Real.sin (π * ((3:ℕ):ℝ) / ((8:ℕ):ℝ)) = Real.sin (3 * π / 8) := by
    congr 1; push_cast; ring
  have s4 : Real.sin (π * ((4:ℕ):ℝ) / ((8:ℕ):ℝ)) = 1 := by
    rw [show π * ((4:ℕ):ℝ) / ((8:ℕ):ℝ) = π / 2 by push_cast; ring]
    exact Real.sin_pi_div_two
  have s5 : Real.sin (π * ((5:ℕ):ℝ) / ((8:ℕ):ℝ)) = Real.sin (3 * π / 8) := by
    rw [← Real.sin_pi_sub]; congr 1; push_cast; ring
  have s6 : Real.sin (π * ((6:ℕ):ℝ) / ((8:ℕ):ℝ)) = √2 / 2 := by
    rw [show π * ((6:ℕ):ℝ) / ((8:ℕ):ℝ) = π - π / 4 by push_cast; ring, Real.sin_pi_sub]
    exact Real.sin_pi_div_four
  have s7 : Real.sin (π * ((7:ℕ):ℝ) / ((8:ℕ):ℝ)) = Real.sin (π / 8) := by
    rw [← Real.sin_pi_sub]; congr 1; push_cast; ring
  have p1 : 0 < Real.sin (π / 8) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have p3 : 0 < Real.sin (3 * π / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [e1, e2, e3, e4, e5, e6, e7, s1, s2, s3, s4, s5, s6, s7, Real.cosh_neg, Real.cosh_neg, Real.cosh_neg,
    Real.cosh_zero]
  have h2 : (0:ℝ) < √2 := by positivity
  have hc := Real.cosh_pos (π * r)
  push_cast
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-! ### Areas, hyperbolicity, Riemann-Hurwitz -/

/-- A triple of orders (`⊤` = cusp). -/
structure TriType where
  p : ℕ∞
  q : ℕ∞
  r : ℕ∞

/-- Hyperbolic triangle group: all orders `≥ 2` and `1/p + 1/q + 1/r < 1`. -/
def TriType.IsHyperbolic (T : TriType) : Prop :=
  2 ≤ T.p ∧ 2 ≤ T.q ∧ 2 ≤ T.r ∧ invOrd T.p + invOrd T.q + invOrd T.r < 1

/-- The area of a hyperbolic triangle orbifold is positive. -/
theorem groupArea_pos {T : TriType} (h : T.IsHyperbolic) : 0 < groupArea T.p T.q T.r := by
  unfold groupArea
  have := h.2.2.2
  have := Real.pi_pos
  nlinarith

/-- **Bring** `(2,4,5)`: area `2π(1 − 1/2 − 1/4 − 1/5) = π/10`. -/
theorem groupArea_bring : groupArea 2 4 5 = π / 10 := by
  unfold groupArea
  rw [invOrd_ofNat 2, invOrd_ofNat 4, invOrd_ofNat 5]
  push_cast
  ring

/-- **Klein** `(2,3,7)`: area `π/21`. -/
theorem groupArea_klein : groupArea 2 3 7 = π / 21 := by
  unfold groupArea
  rw [invOrd_ofNat 2, invOrd_ofNat 3, invOrd_ofNat 7]
  push_cast
  ring

/-- **Bolza** `(2,3,8)`: area `π/12`. -/
theorem groupArea_bolza : groupArea 2 3 8 = π / 12 := by
  unfold groupArea
  rw [invOrd_ofNat 2, invOrd_ofNat 3, invOrd_ofNat 8]
  push_cast
  ring

/-- `(2,3,5)` (the icosahedral triple, E8 by McKay) is **spherical**: the formula gives the negative area `−π/15`. -/
theorem groupArea_icosahedral : groupArea 2 3 5 = -(π / 15) := by
  unfold groupArea
  rw [invOrd_ofNat 2, invOrd_ofNat 3, invOrd_ofNat 5]
  push_cast
  ring

theorem isHyperbolic_bring : (TriType.mk 2 4 5).IsHyperbolic := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  show invOrd 2 + invOrd _ + invOrd _ < 1
  rw [invOrd_ofNat 2, invOrd_ofNat 4, invOrd_ofNat 5]
  norm_num

theorem isHyperbolic_klein : (TriType.mk 2 3 7).IsHyperbolic := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  show invOrd 2 + invOrd _ + invOrd _ < 1
  rw [invOrd_ofNat 2, invOrd_ofNat 3, invOrd_ofNat 7]
  norm_num

theorem isHyperbolic_bolza : (TriType.mk 2 3 8).IsHyperbolic := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  show invOrd 2 + invOrd _ + invOrd _ < 1
  rw [invOrd_ofNat 2, invOrd_ofNat 3, invOrd_ofNat 8]
  norm_num

theorem not_isHyperbolic_icosahedral : ¬ (TriType.mk 2 3 5).IsHyperbolic := by
  rintro ⟨-, -, -, h⟩
  change invOrd 2 + invOrd 3 + invOrd 5 < 1 at h
  rw [invOrd_ofNat 2, invOrd_ofNat 3, invOrd_ofNat 5] at h
  norm_num at h

/-- The cusp triple `(2,3,∞)` is hyperbolic: `PSL₂(ℤ)`. -/
theorem isHyperbolic_psl : (TriType.mk 2 3 ⊤).IsHyperbolic := by
  refine ⟨by norm_num, by norm_num, le_top, ?_⟩
  show invOrd 2 + invOrd 3 + invOrd ⊤ < 1
  rw [invOrd_ofNat 2, invOrd_ofNat 3, invOrd_top]
  norm_num

/-- The area of a closed surface of genus `g`, `4π(g − 1)` (Gauss–Bonnet, curvature `−1`). -/
noncomputable def surfaceArea (g : ℕ) : ℝ := 4 * π * ((g : ℝ) - 1)

/-- **Riemann–Hurwitz, Bring.**  The Bring surface (genus 4, `Aut = S₅`, order 120) covers the `(2,4,5)` orbifold with
degree `120`: `120 · π/10 = 12π = 4π(4 − 1)`. -/
theorem bring_riemann_hurwitz : (120 : ℝ) * groupArea 2 4 5 = surfaceArea 4 := by
  rw [groupArea_bring, surfaceArea]
  push_cast
  ring

/-- Same in orbifold Euler characteristic: `120 (1 − 1/2 − 1/4 − 1/5) = 2·4 − 2`. -/
theorem bring_euler : (120 : ℚ) * (1 - 1 / 2 - 1 / 4 - 1 / 5) = 2 * 4 - 2 := by norm_num

/-- **Riemann–Hurwitz, Klein**: degree 168 (`PSL₂(7)`), genus 3. -/
theorem klein_riemann_hurwitz : (168 : ℝ) * groupArea 2 3 7 = surfaceArea 3 := by
  rw [groupArea_klein, surfaceArea]
  push_cast
  ring

/-- **Riemann–Hurwitz, Bolza**: degree 48 (`GL₂(𝔽₃)`), genus 2. -/
theorem bolza_riemann_hurwitz : (48 : ℝ) * groupArea 2 3 8 = surfaceArea 2 := by
  rw [groupArea_bolza, surfaceArea]
  push_cast
  ring

/-- Spherical `(2,3,5)`: `60 (1/2 + 1/3 + 1/5 − 1) = 2` (the sphere, `A₅`; `|2I| = 120` is the binary icosahedral group
of the E8 McKay graph). -/
theorem icosahedral_euler : (60 : ℚ) * (1 / 2 + 1 / 3 + 1 / 5 - 1) = 2 := by norm_num

/-- Genus of the surface covering a `(p,q,s)` orbifold with degree `d`: from `d · Area = 4π(g − 1)`. -/
theorem genus_of_degree (p q s : ℕ∞) (d : ℝ) (g : ℕ) (h : d * groupArea p q s = surfaceArea g) :
    d * (1 - invOrd p - invOrd q - invOrd s) = 2 * (g : ℝ) - 2 := by
  unfold groupArea surfaceArea at h
  have hπ : 0 < π := Real.pi_pos
  have : 2 * π * (d * (1 - invOrd p - invOrd q - invOrd s) - (2 * (g : ℝ) - 2)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (by positivity)
  · linarith

/-! ### (c) the non-hyperbolic kernels in closed form -/

/-- **Bring's curve, `(2,4,5)`.**  `Area = π/10`, identity density `(r tanh πr)/40`, corners 2, 4, 5. -/
theorem nhKernel_bring (r : ℝ) :
    nhKernel 2 4 5 r = (r * Real.tanh (π * r)) / 40
      + (3 / 16 + Real.cosh (π * r / 2) / (4 * √2)
          + (Real.cosh (3 * π * r / 5) / Real.sin (π / 5) + Real.cosh (π * r / 5) / Real.sin (2 * π / 5)) / 10)
        / Real.cosh (π * r) := by
  have hid : identityKernel (groupArea 2 4 5) r = (r * Real.tanh (π * r)) / 40 := by
    rw [groupArea_bring]; unfold identityKernel
    have hπ : π ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring
  unfold nhKernel
  rw [hid, ellTerm_ofNat 2, ellTerm_ofNat 4, ellTerm_ofNat 5, ellipticTerm_two, ellipticTerm_four, ellipticTerm_five]
  have hc := Real.cosh_pos (π * r)
  field_simp
  ring

/-- **Klein's quartic, `(2,3,7)`.**  `Area = π/21`, identity density `(r tanh πr)/84`. -/
theorem nhKernel_klein (r : ℝ) :
    nhKernel 2 3 7 r = (r * Real.tanh (π * r)) / 84
      + (1 / 8 + Real.cosh (π * r / 3) / (3 * √3)
          + (Real.cosh (5 * π * r / 7) / Real.sin (π / 7) + Real.cosh (3 * π * r / 7) / Real.sin (2 * π / 7)
              + Real.cosh (π * r / 7) / Real.sin (3 * π / 7)) / 14)
        / Real.cosh (π * r) := by
  have hid : identityKernel (groupArea 2 3 7) r = (r * Real.tanh (π * r)) / 84 := by
    rw [groupArea_klein]; unfold identityKernel
    have hπ : π ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring
  unfold nhKernel
  rw [hid, ellTerm_ofNat 2, ellTerm_ofNat 3, ellTerm_ofNat 7, ellipticTerm_two, ellipticTerm_three,
    ellipticTerm_seven]
  have hc := Real.cosh_pos (π * r)
  field_simp
  ring

/-- **Bolza's curve, `(2,3,8)`.**  `Area = π/12`, identity density `(r tanh πr)/48`. -/
theorem nhKernel_bolza (r : ℝ) :
    nhKernel 2 3 8 r = (r * Real.tanh (π * r)) / 48
      + (1 / 8 + Real.cosh (π * r / 3) / (3 * √3)
          + (Real.cosh (3 * π * r / 4) / Real.sin (π / 8) + √2 * Real.cosh (π * r / 2)
              + Real.cosh (π * r / 4) / Real.sin (3 * π / 8) + 1 / 2) / 16)
        / Real.cosh (π * r) := by
  have hid : identityKernel (groupArea 2 3 8) r = (r * Real.tanh (π * r)) / 48 := by
    rw [groupArea_bolza]; unfold identityKernel
    have hπ : π ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring
  unfold nhKernel
  rw [hid, ellTerm_ofNat 2, ellTerm_ofNat 3, ellTerm_ofNat 8, ellipticTerm_two, ellipticTerm_three,
    ellipticTerm_eight]
  have hc := Real.cosh_pos (π * r)
  field_simp
  ring

/-- **The hyperbolic difference of two ladders in closed form**: `(2,4,s) − (2,3,s)` is, for every `s`,
`(r tanh πr)/24 + [ (cosh(πr/2)/(4√2) + 1/16) − cosh(πr/3)/(3√3) ] / cosh πr`. -/
theorem nhKernel_two_four_sub_two_three_closed (s : ℕ∞) (r : ℝ) :
    nhKernel 2 4 s r - nhKernel 2 3 s r
      = (r * Real.tanh (π * r)) / 24
        + ((Real.cosh (π * r / 2) / (4 * √2) + 1 / 16) - Real.cosh (π * r / 3) / (3 * √3)) / Real.cosh (π * r) := by
  rw [nhKernel_two_four_sub_two_three, ellipticTerm_four, ellipticTerm_three]
  have hc := Real.cosh_pos (π * r)
  field_simp
  ring

/-! ## Part S : verbatim copy of `triangle_geometric/Scattering.lean` (lines 8-244)

The PSL2(Z) scattering split: `cont_density_split`.  Copied (intake files are not modules); `open Complex` is local to the namespace. -/

namespace Scattering

open Complex
open scoped ComplexConjugate

/-- The completed zeta function `Λ(s)` (Mathlib's `completedRiemannZeta`). -/
noncomputable def Lam (s : ℂ) : ℂ := completedRiemannZeta s

/-- The scattering determinant of `PSL₂(ℤ)`: `φ(s) = Λ(2s-1)/Λ(2s)`. -/
noncomputable def phi (s : ℂ) : ℂ := Lam (2 * s - 1) / Lam (2 * s)

lemma Lam_eq_mul {s : ℂ} (hs : 0 < s.re) : Lam s = Gammaℝ s * riemannZeta s := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  rw [Lam, riemannZeta_def_of_ne_zero h0]
  field_simp

lemma Lam_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : Lam s ≠ 0 := by
  have hs' : 0 < s.re := by linarith
  rw [Lam_eq_mul hs']
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs') (riemannZeta_ne_zero_of_one_le_re hs)

lemma differentiableAt_Lam {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : DifferentiableAt ℂ Lam s :=
  differentiableAt_completedZeta h0 h1

lemma Lam_one_sub (s : ℂ) : Lam (1 - s) = Lam s := completedRiemannZeta_one_sub s


lemma logDeriv_Lam_one_sub {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    logDeriv Lam (1 - s) = - logDeriv Lam s := by
  have hf : DifferentiableAt ℂ Lam (1 - s) :=
    differentiableAt_Lam (sub_ne_zero.mpr (Ne.symm h1)) (by intro h; apply h0; linear_combination -h)
  have hc := logDeriv_comp (f := Lam) (g := fun s : ℂ => 1 - s) (x := s) hf (by fun_prop)
  have hfun : (Lam ∘ fun s : ℂ => 1 - s) = Lam := funext fun t => Lam_one_sub t
  rw [hfun] at hc
  rw [hc]
  simp

lemma Lam_conj {s : ℂ} (hs : 0 < s.re) : Lam (conj s) = conj (Lam s) := by
  have hs' : 0 < (conj s).re := by simpa using hs
  rw [Lam_eq_mul hs, Lam_eq_mul hs', map_mul, riemannZeta_conj]
  congr 1
  simp only [Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  have e1 : (-conj s / 2) = conj (-s / 2) := by simp [map_div₀, map_ofNat]
  have e2 : conj s / 2 = conj (s / 2) := by simp [map_div₀, map_ofNat]
  rw [e1, e2]
  congr 1
  rw [Complex.cpow_conj _ _ (by simp [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, Real.pi_pos.ne])]
  simp

lemma logDeriv_Lam_conj {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    logDeriv Lam (conj s) = conj (logDeriv Lam s) := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hd : HasDerivAt Lam (deriv Lam s) s := (differentiableAt_Lam h0 h1).hasDerivAt
  have hd2 : HasDerivAt (conj ∘ Lam ∘ conj) (conj (deriv Lam s)) (conj s) := hd.conj_conj
  have hev : Lam =ᶠ[nhds (conj s)] (conj ∘ Lam ∘ conj) := by
    have hopen : {z : ℂ | 0 < z.re} ∈ nhds (conj s) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hs)
    filter_upwards [hopen] with z hz
    have := Lam_conj (s := conj z) (by simpa using hz)
    rw [conj_conj] at this
    simpa [Function.comp] using this
  have hd3 : HasDerivAt Lam (conj (deriv Lam s)) (conj s) := hd2.congr_of_eventuallyEq hev
  rw [logDeriv_apply, logDeriv_apply, hd3.deriv, Lam_conj hs, map_div₀]


/-! ### Target 1 : `φ'/φ(1/2 + ir) = -2 [Λ'/Λ(1 - 2ir) + Λ'/Λ(1 + 2ir)]` -/

lemma re_one_add (r : ℝ) : (1 + 2 * (r : ℂ) * I).re = 1 := by simp
lemma re_one_sub (r : ℝ) : (1 - 2 * (r : ℂ) * I).re = 1 := by simp

lemma ne_zero_one_add {r : ℝ} (_hr : r ≠ 0) : (1 + 2 * (r : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma ne_one_one_add {r : ℝ} (hr : r ≠ 0) : (1 + 2 * (r : ℂ) * I) ≠ 1 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hr this

lemma ne_zero_one_sub {r : ℝ} (_hr : r ≠ 0) : (1 - 2 * (r : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma ne_one_one_sub {r : ℝ} (hr : r ≠ 0) : (1 - 2 * (r : ℂ) * I) ≠ 1 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hr this

lemma ne_zero_two_mul {r : ℝ} (hr : r ≠ 0) : (2 * (r : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hr this

lemma ne_one_two_mul {r : ℝ} (_hr : r ≠ 0) : (2 * (r : ℂ) * I) ≠ 1 := by
  intro h; have := congrArg Complex.re h; simp at this

/-- `φ'/φ(1/2 + ir) = -2 [Λ'/Λ(1 - 2ir) + Λ'/Λ(1 + 2ir)]`, from `Λ(1 - s) = Λ(s)`. -/
theorem logDeriv_phi_half {r : ℝ} (hr : r ≠ 0) :
    logDeriv phi (1 / 2 + r * I) =
      -2 * (logDeriv Lam (1 - 2 * r * I) + logDeriv Lam (1 + 2 * r * I)) := by
  have e1 : 2 * (1 / 2 + (r : ℂ) * I) - 1 = 2 * r * I := by ring
  have e2 : 2 * (1 / 2 + (r : ℂ) * I) = 1 + 2 * r * I := by ring
  have hL1 : Lam (2 * r * I) ≠ 0 := by
    have : (2 * (r : ℂ) * I) = 1 - (1 - 2 * r * I) := by ring
    rw [this, Lam_one_sub]
    exact Lam_ne_zero (by simp)
  have hL2 : Lam (1 + 2 * r * I) ≠ 0 := Lam_ne_zero (by simp)
  have hd1 : DifferentiableAt ℂ Lam (2 * r * I) :=
    differentiableAt_Lam (ne_zero_two_mul hr) (ne_one_two_mul hr)
  have hd2 : DifferentiableAt ℂ Lam (1 + 2 * r * I) :=
    differentiableAt_Lam (ne_zero_one_add hr) (ne_one_one_add hr)
  have hphi : phi = fun s => (fun s => Lam (2 * s - 1)) s / (fun s => Lam (2 * s)) s := rfl
  rw [hphi, logDeriv_div (1 / 2 + (r : ℂ) * I)]
  · have c1 := logDeriv_comp (f := Lam) (g := fun s : ℂ => 2 * s - 1) (x := 1 / 2 + (r : ℂ) * I)
      (by rw [e1]; exact hd1) (by fun_prop)
    have c2 := logDeriv_comp (f := Lam) (g := fun s : ℂ => 2 * s) (x := 1 / 2 + (r : ℂ) * I)
      (by rw [e2]; exact hd2) (by fun_prop)
    have f1 : (fun s : ℂ => Lam (2 * s - 1)) = Lam ∘ fun s : ℂ => 2 * s - 1 := rfl
    have f2 : (fun s : ℂ => Lam (2 * s)) = Lam ∘ fun s : ℂ => 2 * s := rfl
    rw [f1, f2, c1, c2]
    have d1 : deriv (fun s : ℂ => 2 * s - 1) (1 / 2 + (r : ℂ) * I) = 2 := by simp
    have d2 : deriv (fun s : ℂ => 2 * s) (1 / 2 + (r : ℂ) * I) = 2 := by simp
    simp only [d1, d2]
    have h3 : logDeriv Lam (2 * r * I) = - logDeriv Lam (1 - 2 * r * I) := by
      have := logDeriv_Lam_one_sub (ne_zero_one_sub hr) (ne_one_one_sub hr)
      have e : (1 - (1 - 2 * (r : ℂ) * I)) = 2 * r * I := by ring
      rwa [e] at this
    rw [e1, e2, h3]; ring
  · show Lam (2 * (1 / 2 + (r : ℂ) * I) - 1) ≠ 0
    rw [e1]; exact hL1
  · show Lam (2 * (1 / 2 + (r : ℂ) * I)) ≠ 0
    rw [e2]; exact hL2
  · rw [show (fun s : ℂ => Lam (2 * s - 1)) = Lam ∘ fun s : ℂ => 2 * s - 1 from rfl]
    exact DifferentiableAt.comp _ (by rw [e1]; exact hd1) (by fun_prop)
  · rw [show (fun s : ℂ => Lam (2 * s)) = Lam ∘ fun s : ℂ => 2 * s from rfl]
    exact DifferentiableAt.comp _ (by rw [e2]; exact hd2) (by fun_prop)


/-- `φ'/φ(1/2 + ir)` is real, and equals `-4 Re Λ'/Λ(1 + 2ir)`. -/
theorem logDeriv_phi_half_eq_re {r : ℝ} (hr : r ≠ 0) :
    logDeriv phi (1 / 2 + r * I) = -4 * ((logDeriv Lam (1 + 2 * r * I)).re : ℂ) := by
  rw [logDeriv_phi_half hr]
  have hc : (1 - 2 * (r : ℂ) * I) = conj (1 + 2 * (r : ℂ) * I) := by simp [map_ofNat]; ring
  rw [hc, logDeriv_Lam_conj (by simp) (ne_one_one_add hr)]
  have : conj (logDeriv Lam (1 + 2 * (r : ℂ) * I)) + logDeriv Lam (1 + 2 * (r : ℂ) * I)
      = 2 * ((logDeriv Lam (1 + 2 * (r : ℂ) * I)).re : ℂ) := by
    apply Complex.ext <;> (simp; try ring)
  rw [this]; ring

theorem re_logDeriv_phi_half {r : ℝ} (hr : r ≠ 0) :
    (logDeriv phi (1 / 2 + r * I)).re = -4 * (logDeriv Lam (1 + 2 * r * I)).re := by
  rw [logDeriv_phi_half_eq_re hr]; simp

/-! ### Target 2 : `Λ'/Λ(s) = -½ log π + ½ ψ(s/2) + ζ'/ζ(s)` -/

lemma logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(1 / 2) * (Real.log π : ℂ) + (1 / 2) * Complex.digamma (s / 2) := by
  have hfun : Gammaℝ = fun z : ℂ => (π : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := rfl
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hs2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hG : DifferentiableAt ℂ Complex.Gamma (s / 2) := Complex.differentiableAt_Gamma _ hs2
  have hGne : Complex.Gamma (s / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero hs2
  have hP : HasDerivAt (fun z : ℂ => (π : ℂ) ^ (-z / 2)) ((π : ℂ) ^ (-s / 2) * Complex.log π * (-1 / 2)) s := by
    have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg).div_const 2
    exact h1.const_cpow (Or.inl hpi)
  have hPne : (π : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hpi]
  rw [hfun, logDeriv_mul s hPne hGne hP.differentiableAt]
  · rw [logDeriv_apply, hP.deriv]
    have hc := logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2) (x := s) hG (by fun_prop)
    have hc' : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s = Complex.digamma (s / 2) * (1 / 2) := by
      have := hc; simpa [Function.comp_def, Complex.digamma_def] using this
    rw [hc']
    have : Complex.log (π : ℂ) = (Real.log π : ℂ) := by
      rw [← Complex.ofReal_log Real.pi_pos.le]
    rw [this]
    field_simp
  · exact hG.comp s (by fun_prop)


lemma differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hs2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hG : DifferentiableAt ℂ Complex.Gamma (s / 2) := Complex.differentiableAt_Gamma _ hs2
  have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s := by
    simpa using ((hasDerivAt_id s).neg).div_const 2
  have hP := h1.const_cpow (c := (π : ℂ)) (Or.inl hpi)
  exact hP.differentiableAt.mul (hG.comp s (by fun_prop))

/-- `Λ'/Λ(s) = Γℝ'/Γℝ(s) + ζ'/ζ(s)` for `Re s ≥ 1`, `s ≠ 1`. -/
theorem logDeriv_Lam_eq {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) :
    logDeriv Lam s = logDeriv Gammaℝ s + logDeriv riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hev : Lam =ᶠ[nhds s] fun z => Gammaℝ z * riemannZeta z := by
    have hopen : {z : ℂ | 0 < z.re} ∈ nhds s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0
    filter_upwards [hopen] with z hz
    exact Lam_eq_mul hz
  have hG := differentiableAt_Gammaℝ hs0
  have hZ := differentiableAt_riemannZeta h1
  have hGne := Gammaℝ_ne_zero_of_re_pos hs0
  have hZne := riemannZeta_ne_zero_of_one_le_re hs
  rw [← logDeriv_mul s hGne hZne hG hZ]
  rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]

/-- **Target 2.** For `Re s ≥ 1`, `s ≠ 1`:
`Λ'/Λ(s) = -½ log π + ½ ψ(s/2) + ζ'/ζ(s)`. -/
theorem logDeriv_Lam_digamma {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) :
    logDeriv Lam s = -(1 / 2) * (Real.log π : ℂ) + (1 / 2) * Complex.digamma (s / 2)
      + logDeriv riemannZeta s := by
  rw [logDeriv_Lam_eq hs h1, logDeriv_Gammaℝ (by linarith)]


/-! ### Target 3 : the Γ-part and the ζ-part of the continuous-spectrum density -/

/-- `Re φ'/φ(1/2 + ir) = 2 log π - 2 Re ψ(1/2 + ir) - 4 Re ζ'/ζ(1 + 2ir)`. -/
theorem re_logDeriv_phi_half_split {r : ℝ} (hr : r ≠ 0) :
    (logDeriv phi (1 / 2 + r * I)).re =
      2 * Real.log π - 2 * (Complex.digamma (1 / 2 + r * I)).re
        - 4 * (logDeriv riemannZeta (1 + 2 * r * I)).re := by
  rw [re_logDeriv_phi_half hr,
    logDeriv_Lam_digamma (by simp) (ne_one_one_add hr)]
  have e : (1 + 2 * (r : ℂ) * I) / 2 = 1 / 2 + r * I := by ring
  rw [e]
  simp
  ring

/-- **Target 3.** The continuous-spectrum density of `PSL₂(ℤ)` splits into a Γ-part and a ζ-part:
`-(1/4π) Re φ'/φ(1/2 + ir) = (1/2π)[Re ψ(1/2 + ir) - log π] + (1/π) Re ζ'/ζ(1 + 2ir)`. -/
theorem cont_density_split {r : ℝ} (hr : r ≠ 0) :
    -(1 / (4 * π)) * (logDeriv phi (1 / 2 + r * I)).re =
      (1 / (2 * π)) * ((Complex.digamma (1 / 2 + r * I)).re - Real.log π)
        + (1 / π) * (logDeriv riemannZeta (1 + 2 * r * I)).re := by
  rw [re_logDeriv_phi_half_split hr]
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

end Scattering

/-! ## Part 8 : the hyperbolic part, as named data and named Props (nothing here is claimed to hold)

The hyperbolic term of the Selberg trace formula needs the closed-geodesic length spectrum of the group, which is not
in Mathlib and which this file does not compute.  It is therefore *data*: `HyperbolicData T` packages a length spectrum
with finite multiplicities and the hyperbolic term as a functional of `h`, tied to the length spectrum by the formula
`Σ_P Σ_{k≥1} ℓ(P) / (2 sinh(kℓ(P)/2)) · g(kℓ(P))` (`term_spec`).  `T` is a label: the structure does **not** assert that
the data is the length spectrum of the group `Δ(T)`.  The trace formula itself is the Prop `TraceFormula`. -/

/-- `g(u) = (1/2π) ∫ h(r) cos(ru) dr` (`= (1/2π) ∫ h(r) e^{-iru} dr` for even `h`). -/
noncomputable def gFun (h : ℝ → ℝ) (u : ℝ) : ℝ := (1 / (2 * π)) * ∫ r, h r * Real.cos (r * u)

/-- `g(0) = (1/2π) ∫ h`. -/
noncomputable def g0 (h : ℝ → ℝ) : ℝ := (1 / (2 * π)) * ∫ r, h r

lemma gFun_zero (h : ℝ → ℝ) : gFun h 0 = g0 h := by simp [gFun, g0]

/-- One term `ℓ/(2 sinh(kℓ/2)) · g(kℓ)` of the hyperbolic side (the `k`-th power of a primitive class of length `ℓ`). -/
noncomputable def hypSummand (ℓ : ℝ) (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  ℓ / (2 * Real.sinh (k * ℓ / 2)) * gFun h (k * ℓ)

/-- **Hyperbolic data of a triangle group**: the primitive closed-geodesic length spectrum (one index per primitive
hyperbolic conjugacy class, so repeated lengths are multiplicities), discrete with finite multiplicities, and the
hyperbolic term of the trace formula as a functional of `h`, equal to the sum over primitive classes and powers. -/
structure HyperbolicData (T : TriType) where
  ι : Type
  len : ι → ℝ
  len_pos : ∀ i, 0 < len i
  finite_below : ∀ L : ℝ, {i | len i ≤ L}.Finite
  term : (ℝ → ℝ) → ℝ
  term_spec : ∀ h, term h = ∑' i, ∑' k : ℕ, hypSummand (len i) h (k + 1)

/-- The spectral and parabolic data that accompany a `HyperbolicData` in the trace formula: the discrete-spectrum sum
`Σ_j h(r_j)`, the continuous-spectrum term and the parabolic term (both zero for a compact group). -/
structure SpectralData (T : TriType) where
  hyp : HyperbolicData T
  disc : (ℝ → ℝ) → ℝ
  cont : (ℝ → ℝ) → ℝ
  par : (ℝ → ℝ) → ℝ

/-- Compact group: no continuous spectrum, no parabolic term. -/
def IsCompactData {T : TriType} (D : SpectralData T) : Prop :=
  (∀ h, D.cont h = 0) ∧ (∀ h, D.par h = 0)

/-- **The Selberg trace formula for `T`, as a Prop** (not proved, not in Mathlib): for admissible `h`,
`Σ_j h(r_j) + Cont(h) = ∫ h · nhKernel + Hyp(h) + Par(h)`.  `adm` is the (abstract) class of admissible test functions. -/
def TraceFormula (adm : (ℝ → ℝ) → Prop) {T : TriType} (D : SpectralData T) : Prop :=
  ∀ h, adm h → D.disc h + D.cont h
    = (∫ r, h r * nhKernel T.p T.q T.r r) + D.hyp.term h + D.par h

/-- The class `adm` consists of `h` with `h` and `r h(r)` integrable (true for the Schwartz class). -/
def AdmIntegrable (adm : (ℝ → ℝ) → Prop) : Prop :=
  ∀ h, adm h → Integrable h ∧ Integrable (fun r => r * h r)

/-! ### Integrability of `h · nhKernel` -/

lemma nhKernel_continuous (p q s : ℕ∞) : Continuous (nhKernel p q s) := by
  have ht : Continuous (fun r : ℝ => Real.tanh (π * r)) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun r => (Real.cosh_pos _).ne')
  unfold nhKernel identityKernel ellTerm
  exact (((continuous_const.mul (continuous_id.mul ht)).add (ellipticTerm_continuous p.toNat)).add
    (ellipticTerm_continuous q.toNat)).add (ellipticTerm_continuous s.toNat)

lemma ellipticTerm_linear_bound (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ r, |ellipticTerm m r| ≤ B + |r| := by
  obtain ⟨C, hC0, hC⟩ := ellipticKernel_dev_bound
  refine ⟨(|Real.log m| / π + C) / 2, by positivity, fun r => ?_⟩
  have h1 := hC m r
  have h2 : |ellipticKernel m r| ≤ |Real.log m| / π + C + π * |r| / 2 := by
    have := abs_sub_abs_le_abs_sub (ellipticKernel m r) (Real.log m / π)
    have e : |Real.log m / π| = |Real.log m| / π := by
      rw [abs_div, abs_of_pos Real.pi_pos]
    linarith
  have hπ := Real.pi_lt_four
  have hr := abs_nonneg r
  unfold ellipticTerm
  rw [abs_div, abs_two]
  have : |ellipticKernel m r| / 2 ≤ (|Real.log m| / π + C + π * |r| / 2) / 2 := by linarith
  nlinarith

lemma nhKernel_bound (p q s : ℕ∞) : ∃ B C : ℝ, ∀ r, |nhKernel p q s r| ≤ B + C * |r| := by
  obtain ⟨Bp, hBp0, hp⟩ := ellipticTerm_linear_bound p.toNat
  obtain ⟨Bq, hBq0, hq⟩ := ellipticTerm_linear_bound q.toNat
  obtain ⟨Bs, hBs0, hs⟩ := ellipticTerm_linear_bound s.toNat
  refine ⟨Bp + Bq + Bs, |groupArea p q s| / (4 * π) + 3, fun r => ?_⟩
  have hid : |identityKernel (groupArea p q s) r| ≤ |groupArea p q s| / (4 * π) * |r| := by
    unfold identityKernel
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < 4 * π)]
    have ht : |Real.tanh (π * r)| ≤ 1 := (Real.abs_tanh_lt_one _).le
    have : |r| * |Real.tanh (π * r)| ≤ |r| := by
      calc |r| * |Real.tanh (π * r)| ≤ |r| * 1 := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
        _ = |r| := mul_one _
    have hA : 0 ≤ |groupArea p q s| / (4 * π) := by positivity
    exact mul_le_mul_of_nonneg_left this hA
  have habs : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
      _ ≤ |a + b| + |c| + |d| := by gcongr; exact abs_add_le _ _
      _ ≤ |a| + |b| + |c| + |d| := by gcongr; exact abs_add_le _ _
  have hp' := hp r
  have hq' := hq r
  have hs' := hs r
  have h4 := habs (identityKernel (groupArea p q s) r) (ellipticTerm p.toNat r) (ellipticTerm q.toNat r) (ellipticTerm s.toNat r)
  have h5 : nhKernel p q s r = identityKernel (groupArea p q s) r + ellipticTerm p.toNat r + ellipticTerm q.toNat r + ellipticTerm s.toNat r := rfl
  rw [h5]
  linarith


lemma integrable_h_nhKernel (p q s : ℕ∞) (h : ℝ → ℝ) (hi : Integrable h)
    (hi1 : Integrable (fun r => r * h r)) : Integrable (fun r => h r * nhKernel p q s r) := by
  obtain ⟨B, C, hBC⟩ := nhKernel_bound p q s
  have hB : Integrable (fun r => B * ‖h r‖ + C * ‖r * h r‖) :=
    (hi.norm.const_mul B).add (hi1.norm.const_mul C)
  refine Integrable.mono' hB (hi.aestronglyMeasurable.mul (nhKernel_continuous p q s).aestronglyMeasurable)
    (Eventually.of_forall fun r => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  calc |h r| * |nhKernel p q s r| ≤ |h r| * (B + C * |r|) :=
        mul_le_mul_of_nonneg_left (hBC r) (abs_nonneg _)
    _ = B * |h r| + C * (|r| * |h r|) := by ring

/-! ### The conditional ladder identity and limit

Everything below is conditional on `TraceFormula` for the rungs `(p,q,n)` (compact) and for the cusp group `(p,q,∞)`. -/

/-- **Ladder identity** (the two trace formulas subtracted; the integrals split by `integrable_h_nhKernel`):
`[S_n(h) − S_∞^disc(h)] − [Hyp_n(h) − Hyp_∞(h)] = ∫ h (nh(p,q,n) − nh(p,q,∞)) + Cont_∞(h) − Par_∞(h)`. -/
theorem ladder_identity {adm : (ℝ → ℝ) → Prop} {p q : ℕ∞}
    (Dn : ∀ n : ℕ, SpectralData ⟨p, q, (n : ℕ∞)⟩) (Dc : SpectralData ⟨p, q, ⊤⟩)
    (hc : ∀ n, IsCompactData (Dn n)) (htn : ∀ n, TraceFormula adm (Dn n)) (htc : TraceFormula adm Dc)
    {h : ℝ → ℝ} (hadm : adm h) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) (n : ℕ) :
    (((Dn n).disc h - Dc.disc h) - ((Dn n).hyp.term h - Dc.hyp.term h))
      = (∫ r, h r * (nhKernel p q (n : ℕ∞) r - nhKernel p q ⊤ r)) + Dc.cont h - Dc.par h := by
  have e1 : (Dn n).disc h + (Dn n).cont h
      = (∫ r, h r * nhKernel p q (n : ℕ∞) r) + (Dn n).hyp.term h + (Dn n).par h := htn n h hadm
  have e2 : Dc.disc h + Dc.cont h
      = (∫ r, h r * nhKernel p q ⊤ r) + Dc.hyp.term h + Dc.par h := htc h hadm
  rw [(hc n).1 h, (hc n).2 h] at e1
  have i1 := integrable_h_nhKernel p q (n : ℕ∞) h hi hi1
  have i2 := integrable_h_nhKernel p q ⊤ h hi hi1
  have hsplit : (∫ r, h r * (nhKernel p q (n : ℕ∞) r - nhKernel p q ⊤ r))
      = (∫ r, h r * nhKernel p q (n : ℕ∞) r) - ∫ r, h r * nhKernel p q ⊤ r := by
    simp_rw [mul_sub]
    exact integral_sub i1 i2
  rw [hsplit]
  linarith

/-- `L(h) = ∫ h(r) · (−(Re ψ(½+ir) + log 2π)/(2π)) dr`, the limit of `triangle_geometric_limit`, for every `(p,q)`. -/
noncomputable def ladderLimit (h : ℝ → ℝ) : ℝ :=
  ∫ r, h r * (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π))

/-- **Ladder limit.**  Under the same hypotheses,
`[S_n − S_∞^disc − (Hyp_n − Hyp_∞)](h) − g(0) log n → L(h) + Cont_∞(h) − Par_∞(h)`. -/
theorem ladder_limit {adm : (ℝ → ℝ) → Prop} {p q : ℕ∞}
    (Dn : ∀ n : ℕ, SpectralData ⟨p, q, (n : ℕ∞)⟩) (Dc : SpectralData ⟨p, q, ⊤⟩)
    (hc : ∀ n, IsCompactData (Dn n)) (htn : ∀ n, TraceFormula adm (Dn n)) (htc : TraceFormula adm Dc)
    {h : ℝ → ℝ} (hadm : adm h) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) :
    Tendsto (fun n : ℕ =>
        (((Dn n).disc h - Dc.disc h) - ((Dn n).hyp.term h - Dc.hyp.term h)) - Real.log n * g0 h) atTop
      (𝓝 (ladderLimit h + Dc.cont h - Dc.par h)) := by
  have hlim := (nh_geometric_limit p q h hi hi1).add_const (Dc.cont h - Dc.par h)
  have e : ∀ n : ℕ,
      (((Dn n).disc h - Dc.disc h) - ((Dn n).hyp.term h - Dc.hyp.term h)) - Real.log n * g0 h
        = ((∫ r, h r * (nhKernel p q (n : ℕ∞) r - nhKernel p q ⊤ r)) - (Real.log n / (2 * π)) * ∫ r, h r)
          + (Dc.cont h - Dc.par h) := by
    intro n
    rw [ladder_identity Dn Dc hc htn htc hadm hi hi1 n]
    unfold g0
    ring
  simp only [e]
  have e2 : ladderLimit h + Dc.cont h - Dc.par h = ladderLimit h + (Dc.cont h - Dc.par h) := by ring
  rw [e2]
  exact hlim

/-! ### The Γ-part and ζ-part of the continuous density, and what the hyperbolic difference must carry

For `PSL₂(ℤ) = (2,3,∞)`, `Cont(h) = −(1/4π) ∫ h(r) Re φ'/φ(½+ir) dr` and `cont_density_split` (Part S) gives, off `r = 0`,
`−(1/4π) Re φ'/φ(½+ir) = (1/2π)(Re ψ(½+ir) − log π) + (1/π) Re ζ'/ζ(1+2ir)`. -/

/-- The Γ-part `(1/2π)(Re ψ(½+ir) − log π)` of the continuous-spectrum density of `PSL₂(ℤ)`. -/
noncomputable def contDensityGamma (r : ℝ) : ℝ := (1 / (2 * π)) * (reDigammaHalf r - Real.log π)

/-- The ζ-part `(1/π) Re ζ'/ζ(1+2ir)` of the continuous-spectrum density of `PSL₂(ℤ)`. -/
noncomputable def contDensityZeta (r : ℝ) : ℝ :=
  (1 / π) * (logDeriv riemannZeta (1 + 2 * (r : ℂ) * Complex.I)).re

/-- `ζ-part(h) = ∫ h(r) (1/π) Re ζ'/ζ(1+2ir) dr`. -/
noncomputable def zetaPart (h : ℝ → ℝ) : ℝ := ∫ r, h r * contDensityZeta r

/-- **The scattering term of `PSL₂(ℤ)` splits (integrated `cont_density_split`).** -/
theorem cont_scattering_integrated (h : ℝ → ℝ) :
    (∫ r, h r * (-(1 / (4 * π)) * (logDeriv Scattering.phi (1 / 2 + (r : ℂ) * Complex.I)).re))
      = ∫ r, h r * (contDensityGamma r + contDensityZeta r) := by
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem volume] with r hr
  have hr0 : r ≠ 0 := hr
  have hsplit := Scattering.cont_density_split hr0
  simp only [contDensityGamma, contDensityZeta, reDigammaHalf]
  rw [hsplit]

/-- **The Γ-part of the continuous density cancels the ladder limit.**  If `h`, `r h` and `h · ζ-density` are integrable,
`L(h) + ∫ h (Γ-part + ζ-part) = −g(0) log(2π²) + ζ-part(h)`. -/
theorem ladderLimit_add_cont (h : ℝ → ℝ) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r))
    (hz : Integrable (fun r => h r * contDensityZeta r)) :
    ladderLimit h + (∫ r, h r * (contDensityGamma r + contDensityZeta r))
      = -(g0 h) * Real.log (2 * π ^ 2) + zetaPart h := by
  have hψ := integrable_h_reDigammaHalf h hi hi1
  have e2 : (fun r => h r * (-(reDigammaHalf r + Real.log (2 * π)) / (2 * π)))
      = fun r => (-(1 / (2 * π))) * (h r * reDigammaHalf r) - (Real.log (2 * π) / (2 * π)) * h r := by
    funext r; ring
  have hL : ladderLimit h
      = -(1 / (2 * π)) * (∫ r, h r * reDigammaHalf r) - (Real.log (2 * π) / (2 * π)) * ∫ r, h r := by
    unfold ladderLimit
    rw [show (fun r => h r * (-((Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + Real.log (2 * π)) / (2 * π)))
        = fun r => h r * (-(reDigammaHalf r + Real.log (2 * π)) / (2 * π)) from rfl, e2,
      integral_sub (hψ.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
  have e3 : (fun r => h r * (contDensityGamma r + contDensityZeta r))
      = fun r => ((1 / (2 * π)) * (h r * reDigammaHalf r) - (Real.log π / (2 * π)) * h r)
          + h r * contDensityZeta r := by
    funext r; simp only [contDensityGamma]; ring
  have hC : (∫ r, h r * (contDensityGamma r + contDensityZeta r))
      = (1 / (2 * π)) * (∫ r, h r * reDigammaHalf r) - (Real.log π / (2 * π)) * (∫ r, h r) + zetaPart h := by
    have hA : Integrable (fun r => (1 / (2 * π)) * (h r * reDigammaHalf r) - (Real.log π / (2 * π)) * h r) :=
      (hψ.const_mul _).sub (hi.const_mul _)
    rw [e3, integral_add hA hz,
      integral_sub (hψ.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
    rfl
  rw [hL, hC]
  unfold g0
  have hlog : Real.log (2 * π ^ 2) = Real.log 2 + 2 * Real.log π := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hlog2 : Real.log (2 * π) = Real.log 2 + Real.log π := Real.log_mul (by norm_num) Real.pi_pos.ne'
  rw [hlog, hlog2]
  generalize (∫ r, h r) = A
  generalize (∫ r, h r * reDigammaHalf r) = B
  have : (2 * π) ≠ 0 := by positivity
  field_simp
  ring

/-- **OPEN (named, not claimed): the accumulating spectrum.**  The discrete spectra of the rungs, relative to the cusp
group's discrete spectrum and renormalised by `g(0) log n`, converge to a functional `σ`:
`S_n(h) − S_∞^disc(h) − g(0) log n → σ(h)`. -/
def SpectralDifferenceLimit (adm : (ℝ → ℝ) → Prop) {p q : ℕ∞}
    (Dn : ∀ n : ℕ, SpectralData ⟨p, q, (n : ℕ∞)⟩) (Dc : SpectralData ⟨p, q, ⊤⟩)
    (σ : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ h, adm h → Tendsto (fun n : ℕ => ((Dn n).disc h - Dc.disc h) - Real.log n * g0 h) atTop (𝓝 (σ h))

/-- **The hyperbolic difference is determined by the spectral limit** (conditional on the two trace formulas):
if `SpectralDifferenceLimit σ` then `Hyp_n(h) − Hyp_∞(h) → σ(h) − (L(h) + Cont_∞(h) − Par_∞(h))`. -/
theorem hypDiff_limit {adm : (ℝ → ℝ) → Prop} {p q : ℕ∞}
    (Dn : ∀ n : ℕ, SpectralData ⟨p, q, (n : ℕ∞)⟩) (Dc : SpectralData ⟨p, q, ⊤⟩)
    (hc : ∀ n, IsCompactData (Dn n)) (htn : ∀ n, TraceFormula adm (Dn n)) (htc : TraceFormula adm Dc)
    (σ : (ℝ → ℝ) → ℝ) (hσ : SpectralDifferenceLimit adm Dn Dc σ)
    {h : ℝ → ℝ} (hadm : adm h) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) :
    Tendsto (fun n : ℕ => (Dn n).hyp.term h - Dc.hyp.term h) atTop
      (𝓝 (σ h - (ladderLimit h + Dc.cont h - Dc.par h))) := by
  have := (hσ h hadm).sub (ladder_limit Dn Dc hc htn htc hadm hi hi1)
  refine this.congr (fun n => ?_)
  ring

/-- **Converse**: if the hyperbolic difference converges to `V(h)` then the spectral difference converges, to
`V(h) + L(h) + Cont_∞(h) − Par_∞(h)`.  So `SpectralDifferenceLimit` and the convergence of the hyperbolic difference are
the same statement. -/
theorem spectralLimit_of_hypDiff_limit {adm : (ℝ → ℝ) → Prop} {p q : ℕ∞}
    (Dn : ∀ n : ℕ, SpectralData ⟨p, q, (n : ℕ∞)⟩) (Dc : SpectralData ⟨p, q, ⊤⟩)
    (hc : ∀ n, IsCompactData (Dn n)) (htn : ∀ n, TraceFormula adm (Dn n)) (htc : TraceFormula adm Dc)
    (V : (ℝ → ℝ) → ℝ) {h : ℝ → ℝ} (hadm : adm h) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r))
    (hV : Tendsto (fun n : ℕ => (Dn n).hyp.term h - Dc.hyp.term h) atTop (𝓝 (V h))) :
    Tendsto (fun n : ℕ => ((Dn n).disc h - Dc.disc h) - Real.log n * g0 h) atTop
      (𝓝 (V h + (ladderLimit h + Dc.cont h - Dc.par h))) := by
  have := hV.add (ladder_limit Dn Dc hc htn htc hadm hi hi1)
  refine this.congr (fun n => ?_)
  ring

/-- **OPEN (named, not claimed): `PSL₂(ℤ)`'s continuous term is the scattering term.**  For the cusp group `(2,3,∞)`,
`Cont_∞(h) = −(1/4π) ∫ h(r) Re φ'/φ(½+ir) dr` (`φ(s) = Λ(2s−1)/Λ(2s)`). -/
def ContIsScattering (adm : (ℝ → ℝ) → Prop) (Dc : SpectralData ⟨2, 3, ⊤⟩) : Prop :=
  ∀ h, adm h → Dc.cont h
    = ∫ r, h r * (-(1 / (4 * π)) * (logDeriv Scattering.phi (1 / 2 + (r : ℂ) * Complex.I)).re)

/-- `h · (ζ-density)` is integrable for admissible `h` (true if `Re ζ'/ζ(1+2ir)` grows at most polynomially, as it does
classically; not proved here). -/
def ZetaDensityIntegrable (adm : (ℝ → ℝ) → Prop) : Prop :=
  ∀ h, adm h → Integrable (fun r => h r * contDensityZeta r)

/-- **The `ζ'/ζ(1+2ir)` of the scattering term appears in the hyperbolic difference** (conditional): for the
`(2,3,n)` ladder against `PSL₂(ℤ)`, if the spectral difference has limit `σ`, then
`Hyp_n(h) − Hyp_∞(h) → σ(h) + g(0) log(2π²) + Par_∞(h) − ζ-part(h)`. -/
theorem hypDiff_limit_zeta {adm : (ℝ → ℝ) → Prop}
    (Dn : ∀ n : ℕ, SpectralData ⟨2, 3, (n : ℕ∞)⟩) (Dc : SpectralData ⟨2, 3, ⊤⟩)
    (hc : ∀ n, IsCompactData (Dn n)) (htn : ∀ n, TraceFormula adm (Dn n)) (htc : TraceFormula adm Dc)
    (hCont : ContIsScattering adm Dc) (hZ : ZetaDensityIntegrable adm)
    (σ : (ℝ → ℝ) → ℝ) (hσ : SpectralDifferenceLimit adm Dn Dc σ)
    {h : ℝ → ℝ} (hadm : adm h) (hi : Integrable h) (hi1 : Integrable (fun r => r * h r)) :
    Tendsto (fun n : ℕ => (Dn n).hyp.term h - Dc.hyp.term h) atTop
      (𝓝 (σ h + g0 h * Real.log (2 * π ^ 2) + Dc.par h - zetaPart h)) := by
  have hmain := hypDiff_limit Dn Dc hc htn htc σ hσ hadm hi hi1
  have hcont : Dc.cont h = ∫ r, h r * (contDensityGamma r + contDensityZeta r) := by
    rw [hCont h hadm, cont_scattering_integrated]
  have hL := ladderLimit_add_cont h hi hi1 (hZ h hadm)
  have e : σ h - (ladderLimit h + Dc.cont h - Dc.par h)
      = σ h + g0 h * Real.log (2 * π ^ 2) + Dc.par h - zetaPart h := by
    rw [hcont]
    linarith
  rw [e] at hmain
  exact hmain

/-- **OPEN (named, not claimed): the spectral limit is local.**  `σ(h) = a g(0) + b h(0)`: the accumulating spectrum,
relative to the cusp group's, carries only the two evaluation functionals that do not see the primes. -/
def SpectralLimitIsLocal (adm : (ℝ → ℝ) → Prop) (σ : (ℝ → ℝ) → ℝ) (a b : ℝ) : Prop :=
  ∀ h, adm h → σ h = a * g0 h + b * h 0

/-- **OPEN (named, not claimed): the ζ-part is the von Mangoldt sum.**
`(1/π) ∫ h Re ζ'/ζ(1+2ir) dr = −2 Σ_m Λ(m) m^{-1} g(2 log m)` (conditionally convergent at `Re s = 1`). -/
def ZetaPartIsPrimeSum (adm : (ℝ → ℝ) → Prop) : Prop :=
  ∀ h, adm h → zetaPart h
    = -2 * ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) / m * gFun h (2 * Real.log m)

/-- **The target the hyperbolic difference would have to meet** (`HypDifferenceCarriesPrimes a b`): the rung–cusp
difference of the hyperbolic terms converges, for every admissible `h`, to
`a g(0) + b h(0) + Par_∞(h) + 2 Σ_m Λ(m) m^{-1} g(2 log m)`.  Not claimed. -/
def HypDifferenceCarriesPrimes (adm : (ℝ → ℝ) → Prop) {p q : ℕ∞}
    (Dn : ∀ n : ℕ, SpectralData ⟨p, q, (n : ℕ∞)⟩) (Dc : SpectralData ⟨p, q, ⊤⟩) (a b : ℝ) : Prop :=
  ∀ h, adm h → Tendsto (fun n : ℕ => (Dn n).hyp.term h - Dc.hyp.term h) atTop
    (𝓝 (a * g0 h + b * h 0 + Dc.par h
      + 2 * ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) / m * gFun h (2 * Real.log m)))

/-- **What the `n → ∞` limit would need (exact implication).**  For the `(2,3,n)` ladder against `PSL₂(ℤ)`: the two
trace formulas, `Cont = scattering term`, integrability of the ζ-density, the spectral limit being local
(`SpectralLimitIsLocal a b`) and the ζ-part being the von Mangoldt sum together imply that the hyperbolic difference
converges to `(a + log 2π²) g(0) + b h(0) + Par_∞(h) + 2 Σ Λ(m) m^{-1} g(2 log m)`.  So the primes of `ζ'/ζ(1+2ir)` must
come entirely from the hyperbolic classes of `Δ(2,3,n)` versus those of `PSL₂(ℤ)`, as geodesic-like terms of length
`2 log m` and weight `2Λ(m)/m`.  None of the hypotheses is claimed to hold. -/
theorem hypDifference_carries_primes {adm : (ℝ → ℝ) → Prop} (hadmI : AdmIntegrable adm)
    (Dn : ∀ n : ℕ, SpectralData ⟨2, 3, (n : ℕ∞)⟩) (Dc : SpectralData ⟨2, 3, ⊤⟩)
    (hc : ∀ n, IsCompactData (Dn n)) (htn : ∀ n, TraceFormula adm (Dn n)) (htc : TraceFormula adm Dc)
    (hCont : ContIsScattering adm Dc) (hZ : ZetaDensityIntegrable adm)
    (σ : (ℝ → ℝ) → ℝ) (hσ : SpectralDifferenceLimit adm Dn Dc σ) (a b : ℝ)
    (hloc : SpectralLimitIsLocal adm σ a b) (hprime : ZetaPartIsPrimeSum adm) :
    HypDifferenceCarriesPrimes adm Dn Dc (a + Real.log (2 * π ^ 2)) b := by
  intro h hadm
  obtain ⟨hi, hi1⟩ := hadmI h hadm
  have := hypDiff_limit_zeta Dn Dc hc htn htc hCont hZ σ hσ hadm hi hi1
  have e : σ h + g0 h * Real.log (2 * π ^ 2) + Dc.par h - zetaPart h
      = (a + Real.log (2 * π ^ 2)) * g0 h + b * h 0 + Dc.par h
        + 2 * ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) / m * gFun h (2 * Real.log m) := by
    rw [hloc h hadm, hprime h hadm]
    ring
  rw [e] at this
  exact this

end RH.Plans.TriangleFamily
