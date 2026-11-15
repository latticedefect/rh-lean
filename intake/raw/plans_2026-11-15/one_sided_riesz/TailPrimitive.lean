-- rh-lean's own (2026-11-15; Tom: "Yes, Riesz door"). The Mellin transform of a primitive: for `e` measurable with
-- `|e t| ≤ t^m` on `t ≥ 1` and `m + 1 < Re w`,
-- `∫₁^∞ x^(−(w+1)) (∫₁^x e) dx = w⁻¹ ∫₁^∞ t^(−w) e(t) dt` (Fubini on the triangle `1 < t ≤ x`).
-- One integration is one order of Riesz smoothing; in the door it divides the multiplier by `s + k + 1`.
-- Mathlib only. Intake only: not built, not in the DAG.
import Mathlib

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology

/-- **The Mellin transform of a primitive.** Proof path: the step from the Riesz reader of order `k` to order `k + 1` in the
one-sided door. -/
theorem tail_primitive (e : ℝ → ℝ) (he : Measurable e) (m : ℝ) (hm : 0 ≤ m)
    (hbd : ∀ t : ℝ, 1 ≤ t → |e t| ≤ t ^ m) (w : ℂ) (hw : m + 1 < w.re) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(w + 1)) * ((∫ t in (1 : ℝ)..x, e t : ℝ) : ℂ)
      = w⁻¹ * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-w) * ((e t : ℝ) : ℂ) := by
  have hw0 : 0 < w.re := by linarith
  have hwne : w ≠ 0 := fun h => by simp [h] at hw0
  have hwre : (w.re : ℝ) ≠ 0 := hw0.ne'
  have hare : (-(w + 1)).re < -1 := by simp; linarith
  set μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ)) with hμ
  -- the kernel on the triangle `t ≤ x`
  let F : ℝ × ℝ → ℂ := fun p =>
    {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q => (q.1 : ℂ) ^ (-(w + 1)) * ((e q.2 : ℝ) : ℂ)) p
  have hFm : Measurable F := by
    refine Measurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    exact ((Complex.measurable_ofReal.comp measurable_fst).pow_const _).mul
      (Complex.measurable_ofReal.comp (he.comp measurable_snd))
  have hFval : ∀ x t : ℝ, F (x, t) = if t ≤ x then (x : ℂ) ^ (-(w + 1)) * ((e t : ℝ) : ℂ) else 0 := by
    intro x t
    simp only [F, Set.indicator, Set.mem_ofPred_eq]
  have hsecX : ∀ t : ℝ, (fun x => F (x, t))
      = (Ici t).indicator (fun x => (x : ℂ) ^ (-(w + 1)) * ((e t : ℝ) : ℂ)) := by
    intro t
    funext x
    rw [hFval]
    simp only [Set.indicator, Set.mem_Ici]
  have hsecT : ∀ x : ℝ, (fun t => F (x, t))
      = (Iic x).indicator (fun t => (x : ℂ) ^ (-(w + 1)) * ((e t : ℝ) : ℂ)) := by
    intro x
    funext t
    rw [hFval]
    simp only [Set.indicator, Set.mem_Iic]
  have hsub : ∀ t : ℝ, 1 < t → Ioi (1 : ℝ) ∩ Ici t = Ici t := fun t ht =>
    Set.inter_eq_right.mpr (fun x hx => lt_of_lt_of_le ht hx)
  -- the inner integral in `t`
  have hinner : ∀ x : ℝ, 1 < x →
      ∫ t, F (x, t) ∂μ = (x : ℂ) ^ (-(w + 1)) * ((∫ t in (1 : ℝ)..x, e t : ℝ) : ℂ) := by
    intro x hx
    rw [hsecT x, hμ, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_const_mul,
      intervalIntegral.integral_of_le hx.le, integral_complex_ofReal]
  -- the inner integral in `x`
  have houter : ∀ t : ℝ, 1 < t →
      ∫ x, F (x, t) ∂μ = w⁻¹ * ((t : ℂ) ^ (-w) * ((e t : ℝ) : ℂ)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [hsecX t, hμ, setIntegral_indicator measurableSet_Ici, hsub t ht, integral_Ici_eq_integral_Ioi,
      integral_mul_const, integral_Ioi_cpow_of_lt hare ht0]
    have h1 : -(w + 1) + 1 = -w := by ring
    rw [h1]
    field_simp
  -- the norm integral in `x`
  have hnorm : ∀ t : ℝ, 1 < t → ∫ x, ‖F (x, t)‖ ∂μ = |e t| * (t ^ (-w.re) / w.re) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have h2 : (fun x => ‖F (x, t)‖)
        = (Ici t).indicator (fun x => ‖(x : ℂ) ^ (-(w + 1)) * ((e t : ℝ) : ℂ)‖) := by
      funext x
      rw [hFval]
      by_cases h : t ≤ x <;> simp [Set.indicator, h]
    have h3 : ∀ x ∈ Ioi t, ‖(x : ℂ) ^ (-(w + 1)) * ((e t : ℝ) : ℂ)‖ = x ^ (-w.re - 1) * |e t| := by
      intro x hx
      have hx0 : (0 : ℝ) < x := lt_trans ht0 hx
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
      congr 2
      simp
      ring
    rw [h2, hμ, setIntegral_indicator measurableSet_Ici, hsub t ht, integral_Ici_eq_integral_Ioi,
      setIntegral_congr_fun measurableSet_Ioi h3, integral_mul_const,
      integral_Ioi_rpow_of_lt (by linarith) ht0]
    have h1 : -w.re - 1 + 1 = -w.re := by ring
    rw [h1]
    field_simp
  -- integrability on the product
  have hint : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    constructor
    · rw [hμ]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [hsecX t]
      exact ((integrableOn_Ioi_cpow_of_lt hare one_pos).mul_const _).indicator measurableSet_Ici
    · have hI : Integrable (fun t : ℝ => |e t| * (t ^ (-w.re) / w.re)) μ := by
        refine Integrable.mono' (g := fun t : ℝ => t ^ (m - w.re) / w.re)
          ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).div_const _) ?_ ?_
        · exact ((continuous_abs.measurable.comp he).mul
            ((measurable_id.pow_const _).div_const _)).aestronglyMeasurable
        · rw [hμ]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht1 : (1 : ℝ) < t := ht
          have ht0 : (0 : ℝ) < t := lt_trans one_pos ht1
          have hp : 0 ≤ t ^ (-w.re) / w.re := div_nonneg (Real.rpow_pos_of_pos ht0 _).le hw0.le
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hp]
          calc |e t| * (t ^ (-w.re) / w.re) ≤ t ^ m * (t ^ (-w.re) / w.re) :=
                mul_le_mul_of_nonneg_right (hbd t ht1.le) hp
            _ = t ^ (m - w.re) / w.re := by
                rw [sub_eq_add_neg, Real.rpow_add ht0]
                ring
      refine hI.congr ?_
      rw [hμ]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hnorm t ht).symm
  -- Fubini
  calc ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(w + 1)) * ((∫ t in (1 : ℝ)..x, e t : ℝ) : ℂ)
      = ∫ x, (∫ t, F (x, t) ∂μ) ∂μ :=
        setIntegral_congr_fun measurableSet_Ioi (fun x hx => (hinner x hx).symm)
    _ = ∫ t, (∫ x, F (x, t) ∂μ) ∂μ := integral_integral_swap (f := fun x t => F (x, t)) hint
    _ = ∫ t, w⁻¹ * ((t : ℂ) ^ (-w) * ((e t : ℝ) : ℂ)) ∂μ :=
        setIntegral_congr_fun measurableSet_Ioi (fun t ht => houter t ht)
    _ = w⁻¹ * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-w) * ((e t : ℝ) : ℂ) := by
        rw [integral_const_mul]

end RH.OneSided

#print axioms RH.OneSided.tail_primitive
