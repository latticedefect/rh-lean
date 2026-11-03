import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_Bochner_fejerDamp_isPositiveDefinite -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "FejerDamp" -- rule WRAP: the root namespaces the file works in stay open

open MeasureTheory Bochner

namespace FejerDamp

/-- Indicator of the window `[-a, T-a]`, i.e. of `{s | s + a ∈ [0,T]}`. -/
noncomputable def win (T a : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (-a) (T - a)) (fun _ => (1:ℝ))

lemma win_measurable (T a : ℝ) : Measurable (win T a) :=
  (measurable_const.indicator measurableSet_Icc)

lemma win_mul (T a b : ℝ) (s : ℝ) :
    win T a s * win T b s =
      Set.indicator (Set.Icc (-a) (T - a) ∩ Set.Icc (-b) (T - b)) (fun _ => (1:ℝ)) s := by
  unfold win
  by_cases ha : s ∈ Set.Icc (-a) (T - a) <;> by_cases hb : s ∈ Set.Icc (-b) (T - b) <;>
    simp [ha, hb, Set.mem_inter_iff]

/-- The overlap of the two windows has length `(T - |a-b|)⁺`: this is the Fejér weight. -/
lemma integral_win_mul {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    ∫ s : ℝ, win T a s * win T b s = max (T - |a - b|) 0 := by
  simp_rw [win_mul]
  have hkey : min (T - a) (T - b) - max (-a) (-b) = T - |a - b| := by
    rcases le_total a b with h | h
    · rw [min_eq_right (by linarith), max_eq_left (by linarith),
        abs_of_nonpos (by linarith : a - b ≤ 0)]
      ring
    · rw [min_eq_left (by linarith), max_eq_right (by linarith),
        abs_of_nonneg (by linarith : 0 ≤ a - b)]
      ring
  rw [Set.Icc_inter_Icc,
    MeasureTheory.integral_indicator_const (1:ℝ) measurableSet_Icc,
    Real.volume_real_Icc, smul_eq_mul, mul_one, hkey]


lemma win_integrable (T a b : ℝ) :
    Integrable (fun s : ℝ => ((win T a s * win T b s : ℝ) : ℂ)) volume := by
  have hb : ∀ s : ℝ, ‖((win T a s * win T b s : ℝ) : ℂ)‖ ≤
      Set.indicator (Set.Icc (-a) (T - a)) (fun _ => (1:ℝ)) s := by
    intro s
    unfold win
    by_cases ha : s ∈ Set.Icc (-a) (T - a) <;> by_cases hb' : s ∈ Set.Icc (-b) (T - b) <;>
      simp [ha, hb']
  refine Integrable.mono' ?_ ?_ (Filter.Eventually.of_forall hb)
  · exact (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const measure_Icc_lt_top.ne)
  · exact (Complex.continuous_ofReal.measurable.comp
      (((win_measurable T a).mul (win_measurable T b)))).aestronglyMeasurable

end FejerDamp

open FejerDamp

theorem solution (f : ℝ → ℂ) (hf_pd : IsPositiveDefinite f) (T : ℝ) (hT : 0 < T) :
    IsPositiveDefinite (fun u : ℝ => ((max (1 - |u| / T) 0 : ℝ) : ℂ) * f u) := by
  intro n x c
  set A : Fin n → Fin n → ℂ := fun j k => starRingEnd ℂ (c j) * c k * f (x j - x k) with hA
  set F : ℝ → ℂ := fun s => ∑ j : Fin n, ∑ k : Fin n,
    A j k * ((win T (x j) s * win T (x k) s : ℝ) : ℂ) with hF
  -- pointwise, `F s` is a positive-definite form for `f`
  have hFpt : ∀ s : ℝ, (F s).im = 0 ∧ 0 ≤ (F s).re := by
    intro s
    have h := hf_pd n x (fun j => c j * ((win T (x j) s : ℝ) : ℂ))
    have hrw : (∑ j : Fin n, ∑ k : Fin n,
        starRingEnd ℂ (c j * ((win T (x j) s : ℝ) : ℂ)) * (c k * ((win T (x k) s : ℝ) : ℂ)) *
          f (x j - x k)) = F s := by
      rw [hF]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hA]
      simp only [map_mul, Complex.conj_ofReal]
      push_cast
      ring
    rwa [hrw] at h
  have hFint : Integrable F volume := by
    rw [hF]
    exact integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (win_integrable T (x j) (x k)).const_mul _
  -- the sum in the goal is `T⁻¹` times the integral of `F`
  have hmax : ∀ u : ℝ, max (1 - |u| / T) 0 = T⁻¹ * max (T - |u|) 0 := by
    intro u
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ T⁻¹), mul_zero]
    congr 1
    field_simp
  have hgoal : (∑ j : Fin n, ∑ k : Fin n, starRingEnd ℂ (c j) * c k *
      (((max (1 - |x j - x k| / T) 0 : ℝ) : ℂ) * f (x j - x k)))
      = ((T : ℂ))⁻¹ * ∫ s : ℝ, F s := by
    rw [hF, integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (win_integrable T (x j) (x k)).const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => (win_integrable T (x j) (x k)).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_const_mul]
    have hre : (∫ s : ℝ, ((win T (x j) s * win T (x k) s : ℝ) : ℂ))
        = ((max (T - |x j - x k|) 0 : ℝ) : ℂ) := by
      rw [integral_complex_ofReal, integral_win_mul hT]
    rw [hre, hmax, hA]
    push_cast
    ring
  rw [hgoal]
  have hTinv : ((T : ℂ))⁻¹ = ((T⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [hTinv]
  have him : ∫ s : ℝ, (F s).im = (∫ s : ℝ, F s).im := integral_im hFint
  have hre : ∫ s : ℝ, (F s).re = (∫ s : ℝ, F s).re := integral_re hFint
  constructor
  · rw [Complex.im_ofReal_mul, ← him]
    simp [fun s => (hFpt s).1]
  · rw [Complex.re_ofReal_mul, ← hre]
    exact mul_nonneg (by positivity) (integral_nonneg fun s => (hFpt s).2)
