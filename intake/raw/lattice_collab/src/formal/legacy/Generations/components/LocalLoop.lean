import Mathlib

/-!
# The local loop theorem (V61)

A self-crossing of a trail `t ↦ ∫ v` is a vanishing integral `∫_{u₁}^{u₂} v = 0` (`trail_eq_iff`). Here: a simple zero
whose bending `Re (f''/f')` is negative ties a loop on every vertical line just to its LEFT and none on lines just to its
RIGHT. Proved by elementary means: an exact quadratic model, explicit remainder bounds, an intermediate-value argument
in two steps glued by a continuous-root lemma.

* `exists_continuousOn_root`: the root of a family strictly increasing in `m` and continuous in `y` moves continuously.
* `loop_poly_integral`: `∫_{m-d}^{m+d} (w + (b/2) w²) dv = 2d (c + (b/2)c² - (b/6)d²)` on `w = s₀ + iv`, `c = s₀ + im`.
-/

open Complex Real Set Filter Topology

namespace Generations

/-- **Continuous root.** The root of a family strictly increasing in `m` and continuous in `y` moves continuously. -/
theorem exists_continuousOn_root {F : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a < b)
    (hy : ∀ m ∈ Icc a b, ContinuousOn (fun y => F m y) (Icc c d))
    (hm : ∀ y ∈ Icc c d, ContinuousOn (fun m => F m y) (Icc a b))
    (hmono : ∀ y ∈ Icc c d, StrictMonoOn (fun m => F m y) (Icc a b))
    (hlo : ∀ y ∈ Icc c d, F a y < 0) (hhi : ∀ y ∈ Icc c d, 0 < F b y) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc c d) ∧ ∀ y ∈ Icc c d, φ y ∈ Ioo a b ∧ F (φ y) y = 0 := by
  have hex : ∀ y ∈ Icc c d, ∃ m ∈ Ioo a b, F m y = 0 := by
    intro y hy'
    obtain ⟨m, hm', hFm⟩ := intermediate_value_Ioo hab.le (hm y hy') ⟨hlo y hy', hhi y hy'⟩
    exact ⟨m, hm', hFm⟩
  classical
  let φ : ℝ → ℝ := fun y => if h : y ∈ Icc c d then Classical.choose (hex y h) else a
  have hφ : ∀ y ∈ Icc c d, φ y ∈ Ioo a b ∧ F (φ y) y = 0 := by
    intro y h
    simp only [φ, dif_pos h]
    exact Classical.choose_spec (hex y h)
  have below : ∀ y ∈ Icc c d, ∀ p ∈ Icc a b, F p y < 0 → p < φ y := by
    intro y hy' p hp hneg
    by_contra hle
    push_neg at hle
    have h1 := hφ y hy'
    have := ((hmono y hy').le_iff_le (Ioo_subset_Icc_self h1.1) hp).mpr hle
    simp only at this
    linarith [h1.2]
  have above : ∀ y ∈ Icc c d, ∀ q ∈ Icc a b, 0 < F q y → φ y < q := by
    intro y hy' q hq hpos
    by_contra hle
    push_neg at hle
    have h1 := hφ y hy'
    have := ((hmono y hy').le_iff_le hq (Ioo_subset_Icc_self h1.1)).mpr hle
    simp only at this
    linarith [h1.2]
  refine ⟨φ, ?_, hφ⟩
  intro y0 hy0
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  obtain ⟨h0, -⟩ := hφ y0 hy0
  set m0 := φ y0 with hm0
  have hp : max a (m0 - η / 2) ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (by linarith [h0.2])⟩
  have hq : min b (m0 + η / 2) ∈ Icc a b := ⟨le_min hab.le (by linarith [h0.1]), min_le_left _ _⟩
  have hFp : F (max a (m0 - η / 2)) y0 < 0 := by
    rcases le_total (m0 - η / 2) a with h | h
    · rw [max_eq_left h]; exact hlo y0 hy0
    · have hlt : max a (m0 - η / 2) < m0 := by rw [max_eq_right h]; linarith
      have := hmono y0 hy0 hp (Ioo_subset_Icc_self h0) hlt
      simp only at this
      linarith [(hφ y0 hy0).2]
  have hFq : 0 < F (min b (m0 + η / 2)) y0 := by
    rcases le_total b (m0 + η / 2) with h | h
    · rw [min_eq_left h]; exact hhi y0 hy0
    · have hlt : m0 < min b (m0 + η / 2) := by rw [min_eq_right h]; linarith
      have := hmono y0 hy0 (Ioo_subset_Icc_self h0) hq hlt
      simp only at this
      linarith [(hφ y0 hy0).2]
  have e1 := (hy _ hp) y0 hy0
  have e2 := (hy _ hq) y0 hy0
  rw [Metric.continuousWithinAt_iff] at e1 e2
  obtain ⟨δ1, hδ1, h1⟩ := e1 (-(F (max a (m0 - η / 2)) y0)) (by linarith)
  obtain ⟨δ2, hδ2, h2⟩ := e2 (F (min b (m0 + η / 2)) y0) hFq
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun {y} hy' hdist => ?_⟩
  have d1 := h1 hy' (lt_of_lt_of_le hdist (min_le_left _ _))
  have d2 := h2 hy' (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [Real.dist_eq] at d1 d2
  have hneg : F (max a (m0 - η / 2)) y < 0 := by have := (abs_lt.mp d1).2; linarith
  have hpos : 0 < F (min b (m0 + η / 2)) y := by have := (abs_lt.mp d2).1; linarith
  have lo := below y hy' _ hp hneg
  have hi := above y hy' _ hq hpos
  have l1 : m0 - η / 2 ≤ max a (m0 - η / 2) := le_max_right _ _
  have l2 : min b (m0 + η / 2) ≤ m0 + η / 2 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma loop_I_pow3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
lemma loop_I_pow4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num

/-- The quadratic model integrated exactly along a vertical line. -/
lemma loop_poly_integral (b : ℂ) (s₀ m d : ℝ) :
    ∫ v in (m - d)..(m + d), (((s₀ : ℂ) + v * I) + b / 2 * ((s₀ : ℂ) + v * I) ^ 2) =
      2 * d * (((s₀ : ℂ) + m * I) + b / 2 * ((s₀ : ℂ) + m * I) ^ 2 - b / 6 * (d : ℂ) ^ 2) := by
  set Φ : ℝ → ℂ := fun v => (((s₀ : ℂ) + v * I) ^ 2 / 2 + b * ((s₀ : ℂ) + v * I) ^ 3 / 6) * (-I) with hΦ
  have hd : ∀ v : ℝ, HasDerivAt Φ (((s₀ : ℂ) + v * I) + b / 2 * ((s₀ : ℂ) + v * I) ^ 2) v := by
    intro v
    have hw : HasDerivAt (fun v : ℝ => (s₀ : ℂ) + v * I) I v := by
      simpa using ((hasDerivAt_id v).ofReal_comp.mul_const I).const_add (s₀ : ℂ)
    have := (((hw.pow 2).div_const 2).add ((hw.pow 3).const_mul b |>.div_const 6)).mul_const (-I)
    convert this using 1
    push_cast
    ring_nf
    simp only [I_sq, loop_I_pow3, loop_I_pow4]
    ring
  have hc : Continuous (fun v : ℝ => ((s₀ : ℂ) + v * I) + b / 2 * ((s₀ : ℂ) + v * I) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc.intervalIntegrable _ _)]
  simp only [hΦ]
  push_cast
  ring_nf
  simp only [I_sq, loop_I_pow3, loop_I_pow4]
  ring

/-- Real part of the model `c + (b/2)c² - (b/6)d²`, `c = s₀ + im`. -/
lemma loop_model_re (b : ℂ) (s₀ m d : ℝ) :
    (((s₀ : ℂ) + m * I) + b / 2 * ((s₀ : ℂ) + m * I) ^ 2 - b / 6 * (d : ℂ) ^ 2).re =
      s₀ + b.re / 2 * (s₀ ^ 2 - m ^ 2) - b.im * s₀ * m - b.re * d ^ 2 / 6 := by
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

/-- Imaginary part of the model. -/
lemma loop_model_im (b : ℂ) (s₀ m d : ℝ) :
    (((s₀ : ℂ) + m * I) + b / 2 * ((s₀ : ℂ) + m * I) ^ 2 - b / 6 * (d : ℂ) ^ 2).im =
      m + b.re * s₀ * m + b.im / 2 * (s₀ ^ 2 - m ^ 2) - b.im * d ^ 2 / 6 := by
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

lemma loop_norm_path (s₀ v : ℝ) : ‖(s₀ : ℂ) + v * I‖ ≤ |s₀| + |v| := by
  calc ‖(s₀ : ℂ) + v * I‖ ≤ ‖(s₀ : ℂ)‖ + ‖(v : ℂ) * I‖ := norm_add_le _ _
    _ = |s₀| + |v| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]

/-- The remainder integral is cubically small. -/
lemma loop_rem_bound {g : ℂ → ℂ} {b : ℂ} {C r : ℝ} (hC : 0 ≤ C)
    (htay : ∀ w : ℂ, ‖w‖ ≤ r → ‖g w - (w + b / 2 * w ^ 2)‖ ≤ C * ‖w‖ ^ 3)
    {s₀ L a₁ a₂ : ℝ} (hL : L ≤ r) (hpts : ∀ v ∈ uIcc a₁ a₂, |s₀| + |v| ≤ L) :
    ‖∫ v in a₁..a₂, (g ((s₀ : ℂ) + v * I) - (((s₀ : ℂ) + v * I) + b / 2 * ((s₀ : ℂ) + v * I) ^ 2))‖ ≤
      C * L ^ 3 * |a₂ - a₁| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  have hv' := hpts v (uIoc_subset_uIcc hv)
  have hw := (loop_norm_path s₀ v).trans hv'
  calc _ ≤ C * ‖(s₀ : ℂ) + v * I‖ ^ 3 := htay _ (hw.trans hL)
    _ ≤ C * L ^ 3 := by gcongr

/-- The divided difference of the trail along `Re w = s₀`: `(1/2d) ∫_{m-d}^{m+d} g(s₀ + iv) dv`. -/
noncomputable def loopH (g : ℂ → ℂ) (s₀ m d : ℝ) : ℂ := (∫ v in (m - d)..(m + d), g ((s₀ : ℂ) + v * I)) / (2 * d)

/-- The quadratic model value of `loopH`. -/
noncomputable def loopModel (b : ℂ) (s₀ m d : ℝ) : ℂ :=
  ((s₀ : ℂ) + m * I) + b / 2 * ((s₀ : ℂ) + m * I) ^ 2 - b / 6 * (d : ℂ) ^ 2

lemma loop_split {g : ℂ → ℂ} (hg : Continuous g) (b : ℂ) (s₀ m d : ℝ) :
    ∫ v in (m - d)..(m + d), g ((s₀ : ℂ) + v * I) =
      2 * d * loopModel b s₀ m d +
        ∫ v in (m - d)..(m + d), (g ((s₀ : ℂ) + v * I) - (((s₀ : ℂ) + v * I) + b / 2 * ((s₀ : ℂ) + v * I) ^ 2)) := by
  have hc1 : Continuous fun v : ℝ => g ((s₀ : ℂ) + v * I) := hg.comp (by fun_prop)
  have hc2 : Continuous fun v : ℝ => ((s₀ : ℂ) + v * I) + b / 2 * ((s₀ : ℂ) + v * I) ^ 2 := by fun_prop
  rw [loopModel, ← loop_poly_integral b s₀ m d, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _)]
  ring

lemma loop_two_d_ne {d : ℝ} (hd : 0 < d) : (2 * (d : ℂ)) ≠ 0 := by
  have : (2 * d : ℝ) ≠ 0 := by positivity
  exact_mod_cast this

lemma loop_norm_two_d {d : ℝ} (hd : 0 < d) : ‖(2 * (d : ℂ))‖ = 2 * d := by
  rw [show (2 * (d : ℂ)) = ((2 * d : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- `loopH` is within `C L³` of its model. -/
lemma loopH_sub_model {g : ℂ → ℂ} (hg : Continuous g) {b : ℂ} {C r : ℝ} (hC : 0 ≤ C)
    (htay : ∀ w : ℂ, ‖w‖ ≤ r → ‖g w - (w + b / 2 * w ^ 2)‖ ≤ C * ‖w‖ ^ 3)
    {s₀ m d L : ℝ} (hd : 0 < d) (hL : L ≤ r) (hpt : |s₀| + |m| + d ≤ L) :
    ‖loopH g s₀ m d - loopModel b s₀ m d‖ ≤ C * L ^ 3 := by
  have hb := loop_rem_bound (g := g) (b := b) hC htay (s₀ := s₀) (a₁ := m - d) (a₂ := m + d) hL (by
    intro v hv
    rw [uIcc_of_le (by linarith)] at hv
    have : |v| ≤ |m| + d := by
      rw [abs_le]; constructor <;> [linarith [hv.1, neg_abs_le m]; linarith [hv.2, le_abs_self m]]
    linarith)
  have e : loopH g s₀ m d - loopModel b s₀ m d =
      (∫ v in (m - d)..(m + d), (g ((s₀ : ℂ) + v * I) -
        (((s₀ : ℂ) + v * I) + b / 2 * ((s₀ : ℂ) + v * I) ^ 2))) / (2 * d) := by
    rw [loopH, loop_split hg b s₀ m d, add_div, mul_div_cancel_left₀ _ (loop_two_d_ne hd)]
    ring
  rw [e, norm_div, loop_norm_two_d hd, div_le_iff₀ (by positivity)]
  have hlen : |m + d - (m - d)| = 2 * d := by rw [abs_of_nonneg (by linarith)]; ring
  rw [hlen] at hb
  exact hb

/-- Moving the centre from `m` to `m'` changes the remainder by at most `C L³ (m' - m)/d`. -/
lemma loopH_sub_model_diff {g : ℂ → ℂ} (hg : Continuous g) {b : ℂ} {C r : ℝ} (hC : 0 ≤ C)
    (htay : ∀ w : ℂ, ‖w‖ ≤ r → ‖g w - (w + b / 2 * w ^ 2)‖ ≤ C * ‖w‖ ^ 3)
    {s₀ m m' d L : ℝ} (hd : 0 < d) (hmm : m ≤ m') (hL : L ≤ r) (hpt : |s₀| + max |m| |m'| + d ≤ L) :
    ‖(loopH g s₀ m' d - loopModel b s₀ m' d) - (loopH g s₀ m d - loopModel b s₀ m d)‖ ≤
      C * L ^ 3 * (m' - m) / d := by
  set R : ℝ → ℂ := fun v => g ((s₀ : ℂ) + v * I) - (((s₀ : ℂ) + v * I) + b / 2 * ((s₀ : ℂ) + v * I) ^ 2)
    with hRdef
  have hRc : Continuous R := (hg.comp (by fun_prop)).sub (by fun_prop)
  have e : ∀ x : ℝ, loopH g s₀ x d - loopModel b s₀ x d = (∫ v in (x - d)..(x + d), R v) / (2 * d) := by
    intro x
    rw [loopH, loop_split hg b s₀ x d, add_div, mul_div_cancel_left₀ _ (loop_two_d_ne hd)]
    ring
  rw [e, e, ← sub_div, intervalIntegral.integral_interval_sub_interval_comm (hRc.intervalIntegrable _ _)
    (hRc.intervalIntegrable _ _) (hRc.intervalIntegrable _ _), norm_div, loop_norm_two_d hd,
    div_le_div_iff₀ (by positivity) hd]
  have hm1 : |m| ≤ max |m| |m'| := le_max_left _ _
  have hm2 : |m'| ≤ max |m| |m'| := le_max_right _ _
  have b1 := loop_rem_bound (g := g) (b := b) hC htay (s₀ := s₀) (a₁ := m' - d) (a₂ := m - d) hL (by
    intro v hv
    rw [uIcc_of_ge (by linarith)] at hv
    have : |v| ≤ max |m| |m'| + d := by
      rw [abs_le]; constructor <;> [linarith [hv.1, neg_abs_le m]; linarith [hv.2, le_abs_self m']]
    linarith)
  have b2 := loop_rem_bound (g := g) (b := b) hC htay (s₀ := s₀) (a₁ := m' + d) (a₂ := m + d) hL (by
    intro v hv
    rw [uIcc_of_ge (by linarith)] at hv
    have : |v| ≤ max |m| |m'| + d := by
      rw [abs_le]; constructor <;> [linarith [hv.1, neg_abs_le m]; linarith [hv.2, le_abs_self m']]
    linarith)
  have l1 : |m - d - (m' - d)| = m' - m := by rw [abs_of_nonpos (by linarith)]; ring
  have l2 : |m + d - (m' + d)| = m' - m := by rw [abs_of_nonpos (by linarith)]; ring
  rw [l1] at b1
  rw [l2] at b2
  calc ‖(∫ v in (m' - d)..(m - d), R v) - ∫ v in (m' + d)..(m + d), R v‖ * d
      ≤ (‖∫ v in (m' - d)..(m - d), R v‖ + ‖∫ v in (m' + d)..(m + d), R v‖) * d := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (C * L ^ 3 * (m' - m) + C * L ^ 3 * (m' - m)) * d := by gcongr
    _ = C * L ^ 3 * (m' - m) * (2 * d) := by ring

/-- The numerator of `loopH` is jointly continuous in the centre and half-width. -/
lemma continuous_loopNum {g : ℂ → ℂ} (hg : Continuous g) (s₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ => ∫ v in (p.1 - p.2)..(p.1 + p.2), g ((s₀ : ℂ) + v * I)) := by
  have hc : Continuous fun v : ℝ => g ((s₀ : ℂ) + v * I) := hg.comp (by fun_prop)
  have hP := intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
    (fun a b => hc.intervalIntegrable a b) 0
  have e : (fun p : ℝ × ℝ => ∫ v in (p.1 - p.2)..(p.1 + p.2), g ((s₀ : ℂ) + v * I)) =
      fun p => (∫ v in (0 : ℝ)..(p.1 + p.2), g ((s₀ : ℂ) + v * I)) -
        ∫ v in (0 : ℝ)..(p.1 - p.2), g ((s₀ : ℂ) + v * I) := by
    ext p
    exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  rw [e]
  exact (hP.comp (by fun_prop)).sub (hP.comp (by fun_prop))

lemma continuousOn_loopH {g : ℂ → ℂ} (hg : Continuous g) (s₀ : ℝ) {φ : ℝ → ℝ} {S : Set ℝ}
    (hφ : ContinuousOn φ S) (hS : ∀ d ∈ S, 0 < d) :
    ContinuousOn (fun d => loopH g s₀ (φ d) d) S := by
  unfold loopH
  refine ContinuousOn.div ((continuous_loopNum hg s₀).comp_continuousOn (hφ.prodMk continuousOn_id)) ?_ ?_
  · exact (continuous_const.mul Complex.continuous_ofReal).continuousOn
  · intro d hd; exact loop_two_d_ne (hS d hd)

/-! ### The five inequalities of the box (pure real arithmetic) -/

lemma loop_ineq_im_top {τ κ β D K d M S x : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 0 ≤ κ)
    (hK : K = |β| * D ^ 2 / 6 + 1) (hd0 : 0 < d) (hd : d ≤ D * τ) (hS1 : |β| / 2 * (1 + K ^ 2) ≤ S)
    (hS2 : M ≤ S) (hSτ : S * τ < 1 / 6)
    (hx : |x - (K * τ ^ 2 + κ * τ ^ 2 * (K * τ ^ 2) + β / 2 * (τ ^ 4 - (K * τ ^ 2) ^ 2) - β * d ^ 2 / 6)| ≤
      M * τ ^ 3) : 0 < x := by
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hS0 : 0 ≤ S := le_trans (by positivity) hS1
  have hdd : d ^ 2 ≤ D ^ 2 * τ ^ 2 := by rw [← mul_pow]; gcongr
  have h1 : β * d ^ 2 / 6 ≤ |β| * D ^ 2 / 6 * τ ^ 2 := by
    have a1 : β * d ^ 2 ≤ |β| * d ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self β) (sq_nonneg d)
    have a2 : |β| * d ^ 2 ≤ |β| * (D ^ 2 * τ ^ 2) := mul_le_mul_of_nonneg_left hdd (abs_nonneg β)
    nlinarith
  have h2 : -(|β| / 2 * (1 + K ^ 2) * τ ^ 4) ≤ β / 2 * (τ ^ 4 - (K * τ ^ 2) ^ 2) := by
    have e : β / 2 * (τ ^ 4 - (K * τ ^ 2) ^ 2) = β / 2 * ((1 - K ^ 2) * τ ^ 4) := by ring
    rw [e]
    have a : |β / 2 * ((1 - K ^ 2) * τ ^ 4)| ≤ |β| / 2 * (1 + K ^ 2) * τ ^ 4 := by
      rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ τ ^ 4)]
      have : |1 - K ^ 2| ≤ 1 + K ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg K]
      have hb := abs_nonneg β
      calc |β| / 2 * (|1 - K ^ 2| * τ ^ 4) ≤ |β| / 2 * ((1 + K ^ 2) * τ ^ 4) := by gcongr
        _ = _ := by ring
    linarith [neg_abs_le (β / 2 * ((1 - K ^ 2) * τ ^ 4))]
  have h3 : 0 ≤ κ * τ ^ 2 * (K * τ ^ 2) := by positivity
  have h4 : τ ^ 4 ≤ τ ^ 3 := by
    have : τ ^ 4 = τ ^ 3 * τ := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hτ1
  have h5 : |β| / 2 * (1 + K ^ 2) * τ ^ 4 ≤ S * τ ^ 3 :=
    (mul_le_mul_of_nonneg_right hS1 (by positivity)).trans (mul_le_mul_of_nonneg_left h4 hS0)
  have h6 : M * τ ^ 3 ≤ S * τ ^ 3 := mul_le_mul_of_nonneg_right hS2 (by positivity)
  have h7 : S * τ ^ 3 ≤ τ ^ 2 / 6 := by
    have : S * τ ^ 3 = (S * τ) * τ ^ 2 := by ring
    rw [this]; nlinarith [pow_pos hτ 2]
  have hKτ : K * τ ^ 2 - |β| * D ^ 2 / 6 * τ ^ 2 = τ ^ 2 := by rw [hK]; ring
  have := (abs_le.mp hx).1
  nlinarith [pow_pos hτ 2]

lemma loop_ineq_im_bot {τ κ β D K d M S x : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 0 ≤ κ)
    (hK : K = |β| * D ^ 2 / 6 + 1) (hd0 : 0 < d) (hd : d ≤ D * τ) (hS1 : |β| / 2 * (1 + K ^ 2) ≤ S)
    (hS2 : M ≤ S) (hSτ : S * τ < 1 / 6)
    (hx : |x - (-(K * τ ^ 2) + κ * τ ^ 2 * (-(K * τ ^ 2)) + β / 2 * (τ ^ 4 - (-(K * τ ^ 2)) ^ 2) -
      β * d ^ 2 / 6)| ≤ M * τ ^ 3) : x < 0 := by
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hS0 : 0 ≤ S := le_trans (by positivity) hS1
  have hdd : d ^ 2 ≤ D ^ 2 * τ ^ 2 := by rw [← mul_pow]; gcongr
  have h1 : -(|β| * D ^ 2 / 6 * τ ^ 2) ≤ β * d ^ 2 / 6 := by
    have a1 : -(|β| * d ^ 2) ≤ β * d ^ 2 := by
      have := neg_abs_le β; nlinarith [sq_nonneg d]
    have a2 : |β| * d ^ 2 ≤ |β| * (D ^ 2 * τ ^ 2) := mul_le_mul_of_nonneg_left hdd (abs_nonneg β)
    nlinarith
  have h2 : β / 2 * (τ ^ 4 - (-(K * τ ^ 2)) ^ 2) ≤ |β| / 2 * (1 + K ^ 2) * τ ^ 4 := by
    have e : β / 2 * (τ ^ 4 - (-(K * τ ^ 2)) ^ 2) = β / 2 * ((1 - K ^ 2) * τ ^ 4) := by ring
    rw [e]
    have a : |β / 2 * ((1 - K ^ 2) * τ ^ 4)| ≤ |β| / 2 * (1 + K ^ 2) * τ ^ 4 := by
      rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ τ ^ 4)]
      have : |1 - K ^ 2| ≤ 1 + K ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg K]
      have hb := abs_nonneg β
      calc |β| / 2 * (|1 - K ^ 2| * τ ^ 4) ≤ |β| / 2 * ((1 + K ^ 2) * τ ^ 4) := by gcongr
        _ = _ := by ring
    linarith [le_abs_self (β / 2 * ((1 - K ^ 2) * τ ^ 4))]
  have h3 : κ * τ ^ 2 * (-(K * τ ^ 2)) ≤ 0 := by
    have : 0 ≤ κ * τ ^ 2 * (K * τ ^ 2) := by positivity
    linarith
  have h4 : τ ^ 4 ≤ τ ^ 3 := by
    have : τ ^ 4 = τ ^ 3 * τ := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hτ1
  have h5 : |β| / 2 * (1 + K ^ 2) * τ ^ 4 ≤ S * τ ^ 3 :=
    (mul_le_mul_of_nonneg_right hS1 (by positivity)).trans (mul_le_mul_of_nonneg_left h4 hS0)
  have h6 : M * τ ^ 3 ≤ S * τ ^ 3 := mul_le_mul_of_nonneg_right hS2 (by positivity)
  have h7 : S * τ ^ 3 ≤ τ ^ 2 / 6 := by
    have : S * τ ^ 3 = (S * τ) * τ ^ 2 := by ring
    rw [this]; nlinarith [pow_pos hτ 2]
  have hKτ : K * τ ^ 2 - |β| * D ^ 2 / 6 * τ ^ 2 = τ ^ 2 := by rw [hK]; ring
  have := (abs_le.mp hx).2
  nlinarith [pow_pos hτ 2]

lemma loop_ineq_mono {τ κ β K α M S m m' d x x' : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 0 ≤ κ) (hmm : m < m')
    (hm : |m| ≤ K * τ ^ 2) (hm' : |m'| ≤ K * τ ^ 2) (hSβ : |β| * K ≤ S) (hSM : M / α ≤ S) (hSτ : S * τ < 1 / 6)
    (hdiff : |(x' - (m' + κ * τ ^ 2 * m' + β / 2 * (τ ^ 4 - m' ^ 2) - β * d ^ 2 / 6)) -
      (x - (m + κ * τ ^ 2 * m + β / 2 * (τ ^ 4 - m ^ 2) - β * d ^ 2 / 6))| ≤ M / α * τ ^ 2 * (m' - m)) :
    x < x' := by
  have hδ : 0 < m' - m := by linarith
  have hK0 : 0 ≤ K := by
    have h := le_trans (abs_nonneg m) hm
    by_contra hneg
    push_neg at hneg
    have : K * τ ^ 2 < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) hSβ
  have hτ2 : τ ^ 2 ≤ τ := by nlinarith
  have hb : β / 2 * (m' + m) ≤ S * τ := by
    have a1 : |β / 2 * (m' + m)| ≤ |β| * K * τ ^ 2 := by
      rw [abs_mul, abs_div, abs_two]
      have : |m' + m| ≤ 2 * (K * τ ^ 2) := (abs_add_le _ _).trans (by linarith)
      have hb0 := abs_nonneg β
      calc |β| / 2 * |m' + m| ≤ |β| / 2 * (2 * (K * τ ^ 2)) := by gcongr
        _ = |β| * K * τ ^ 2 := by ring
    have a2 : |β| * K * τ ^ 2 ≤ S * τ := by
      calc |β| * K * τ ^ 2 ≤ S * τ ^ 2 := by gcongr
        _ ≤ S * τ := by gcongr
    linarith [le_abs_self (β / 2 * (m' + m))]
  have hM : M / α * τ ^ 2 ≤ S * τ := by
    calc M / α * τ ^ 2 ≤ S * τ ^ 2 := by gcongr
      _ ≤ S * τ := by gcongr
  have hmod : (m' + κ * τ ^ 2 * m' + β / 2 * (τ ^ 4 - m' ^ 2) - β * d ^ 2 / 6) -
      (m + κ * τ ^ 2 * m + β / 2 * (τ ^ 4 - m ^ 2) - β * d ^ 2 / 6) =
        (m' - m) * (1 + κ * τ ^ 2 - β / 2 * (m' + m)) := by ring
  have hlow := (abs_le.mp hdiff).1
  have hk : 0 ≤ κ * τ ^ 2 := by positivity
  have hfac : 1 / 2 ≤ 1 + κ * τ ^ 2 - β / 2 * (m' + m) - M / α * τ ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left hfac hδ.le
  nlinarith

lemma loop_ineq_re_left {τ κ β K α d m M S x : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 0 ≤ κ) (hκα : κ * α ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hd : d = α * τ) (hm : |m| ≤ K * τ ^ 2) (hS1 : κ / 2 * (1 + K ^ 2) ≤ S)
    (hS2 : |β| * K ≤ S) (hS3 : M ≤ S) (hSτ : S * τ < 1 / 6)
    (hx : |x - (-τ ^ 2 - κ / 2 * (τ ^ 4 - m ^ 2) + β * τ ^ 2 * m + κ * d ^ 2 / 6)| ≤ M * τ ^ 3) : x < 0 := by
  have hS0 : 0 ≤ S := le_trans (by positivity) hS1
  have hK0 : 0 ≤ K * τ ^ 2 := le_trans (abs_nonneg m) hm
  have h1 : κ * d ^ 2 / 6 ≤ τ ^ 2 / 6 := by
    rw [hd]
    have : κ * α ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_pos hτ 2]
  have hm2 : m ^ 2 ≤ K ^ 2 * τ ^ 4 := by
    have : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
    rw [this]; nlinarith [abs_nonneg m]
  have h2 : -(κ / 2 * (τ ^ 4 - m ^ 2)) ≤ S * τ ^ 4 := by
    have : -(κ / 2 * (τ ^ 4 - m ^ 2)) ≤ κ / 2 * (1 + K ^ 2) * τ ^ 4 := by nlinarith [pow_pos hτ 4]
    linarith [mul_le_mul_of_nonneg_right hS1 (by positivity : (0 : ℝ) ≤ τ ^ 4)]
  have h3 : β * τ ^ 2 * m ≤ S * τ ^ 4 := by
    have a : β * τ ^ 2 * m ≤ |β| * τ ^ 2 * |m| := by
      have : β * m ≤ |β| * |m| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [pow_pos hτ 2]
    have b : |β| * τ ^ 2 * |m| ≤ |β| * K * τ ^ 4 := by
      have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ |β| * τ ^ 2)
      nlinarith
    linarith [mul_le_mul_of_nonneg_right hS2 (by positivity : (0 : ℝ) ≤ τ ^ 4)]
  have h4 : τ ^ 4 ≤ τ ^ 3 := by
    have : τ ^ 4 = τ ^ 3 * τ := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hτ1
  have h5 : S * τ ^ 4 ≤ S * τ ^ 3 := mul_le_mul_of_nonneg_left h4 hS0
  have h6 : M * τ ^ 3 ≤ S * τ ^ 3 := mul_le_mul_of_nonneg_right hS3 (by positivity)
  have h7 : S * τ ^ 3 ≤ τ ^ 2 / 6 := by
    have : S * τ ^ 3 = (S * τ) * τ ^ 2 := by ring
    rw [this]; nlinarith [pow_pos hτ 2]
  have := (abs_le.mp hx).2
  nlinarith [pow_pos hτ 2]

lemma loop_ineq_re_right {τ κ β K D d m M S x : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 0 ≤ κ)
    (hκD : 12 ≤ κ * D ^ 2) (hd : d = D * τ) (hm : |m| ≤ K * τ ^ 2) (hS1 : κ / 2 * (1 + K ^ 2) ≤ S)
    (hS2 : |β| * K ≤ S) (hS3 : M ≤ S) (hSτ : S * τ < 1 / 6)
    (hx : |x - (-τ ^ 2 - κ / 2 * (τ ^ 4 - m ^ 2) + β * τ ^ 2 * m + κ * d ^ 2 / 6)| ≤ M * τ ^ 3) : 0 < x := by
  have hS0 : 0 ≤ S := le_trans (by positivity) hS1
  have hK0 : 0 ≤ K * τ ^ 2 := le_trans (abs_nonneg m) hm
  have h1 : 2 * τ ^ 2 ≤ κ * d ^ 2 / 6 := by
    rw [hd]; nlinarith [pow_pos hτ 2]
  have h2 : -(S * τ ^ 4) ≤ -(κ / 2 * (τ ^ 4 - m ^ 2)) := by
    have : κ / 2 * (τ ^ 4 - m ^ 2) ≤ κ / 2 * (1 + K ^ 2) * τ ^ 4 := by
      have e : τ ^ 4 - m ^ 2 ≤ (1 + K ^ 2) * τ ^ 4 := by
        nlinarith [sq_nonneg m, sq_nonneg K, pow_pos hτ 4, mul_nonneg (sq_nonneg K) (pow_pos hτ 4).le]
      have := mul_le_mul_of_nonneg_left e (by positivity : (0 : ℝ) ≤ κ / 2)
      linarith
    linarith [mul_le_mul_of_nonneg_right hS1 (by positivity : (0 : ℝ) ≤ τ ^ 4)]
  have h3 : -(S * τ ^ 4) ≤ β * τ ^ 2 * m := by
    have a : -(|β| * τ ^ 2 * |m|) ≤ β * τ ^ 2 * m := by
      have : -(|β| * |m|) ≤ β * m := by rw [← abs_mul]; exact neg_abs_le _
      nlinarith [pow_pos hτ 2]
    have b : |β| * τ ^ 2 * |m| ≤ |β| * K * τ ^ 4 := by
      have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ |β| * τ ^ 2)
      nlinarith
    linarith [mul_le_mul_of_nonneg_right hS2 (by positivity : (0 : ℝ) ≤ τ ^ 4)]
  have h4 : τ ^ 4 ≤ τ ^ 3 := by
    have : τ ^ 4 = τ ^ 3 * τ := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hτ1
  have h5 : S * τ ^ 4 ≤ S * τ ^ 3 := mul_le_mul_of_nonneg_left h4 hS0
  have h6 : M * τ ^ 3 ≤ S * τ ^ 3 := mul_le_mul_of_nonneg_right hS3 (by positivity)
  have h7 : S * τ ^ 3 ≤ τ ^ 2 / 6 := by
    have : S * τ ^ 3 = (S * τ) * τ ^ 2 := by ring
    rw [this]; nlinarith [pow_pos hτ 2]
  have := (abs_le.mp hx).1
  nlinarith [pow_pos hτ 2]

/-- **Own loop on the left.** If `g(w) = w + (b/2)w² + O(|w|³)` with `Re b < 0`, then for every small `τ > 0` the
trail along `Re w = -τ²` crosses itself around `Im w = 0`: `∫_{u₁}^{u₂} g(-τ² + iv) dv = 0` with
`-Λτ ≤ u₁ < 0 < u₂ ≤ Λτ`. -/
theorem loop_left {g : ℂ → ℂ} (hg : Continuous g) {b : ℂ} (hb : b.re < 0) {C r : ℝ} (hC : 0 ≤ C)
    (hr : 0 < r) (htay : ∀ w : ℂ, ‖w‖ ≤ r → ‖g w - (w + b / 2 * w ^ 2)‖ ≤ C * ‖w‖ ^ 3) :
    ∃ Λ > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∃ u₁ u₂ : ℝ, -(Λ * τ) ≤ u₁ ∧ u₁ < 0 ∧ 0 < u₂ ∧
      u₂ ≤ Λ * τ ∧ ∫ v in u₁..u₂, g (((-τ ^ 2 : ℝ) : ℂ) + v * I) = 0 := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = -b.re := ⟨_, rfl⟩
  have hκ : 0 < κ := by linarith only [hκdef, hb]
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = min 1 (1 / κ) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hαdef]; exact lt_min one_pos (by positivity)
  have hα1 : α ≤ 1 := by rw [hαdef]; exact min_le_left _ _
  have hκα : κ * α ≤ 1 := by
    have : α ≤ 1 / κ := by rw [hαdef]; exact min_le_right _ _
    calc κ * α ≤ κ * (1 / κ) := by gcongr
      _ = 1 := by field_simp
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 3 + 4 / κ := ⟨_, rfl⟩
  have hD3 : 3 ≤ D := by
    have : 0 < 4 / κ := by positivity
    linarith only [this, hDdef]
  have hκD : 12 ≤ κ * D ^ 2 := by
    have h1 : 4 / κ ≤ D := by linarith only [hDdef]
    have h2 : 4 ≤ κ * D := by
      calc (4 : ℝ) = κ * (4 / κ) := by field_simp
        _ ≤ κ * D := by gcongr
    calc (12 : ℝ) = 4 * 3 := by norm_num
      _ ≤ (κ * D) * D := mul_le_mul h2 hD3 (by norm_num) (by positivity)
      _ = κ * D ^ 2 := by ring
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = |b.im| * D ^ 2 / 6 + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 ≤ |b.im| * D ^ 2 / 6 := by positivity
    linarith only [this, hKdef]
  have hK0 : 0 < K := by linarith only [hK1]
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = 1 + K + D := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by linarith only [hΛdef, hK1, hD3]
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = C * Λ ^ 3 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = κ / 2 * (1 + K ^ 2) + |b.im| * K + |b.im| / 2 * (1 + K ^ 2) + M + M / α := ⟨_, rfl⟩
  have hp1 : 0 ≤ κ / 2 * (1 + K ^ 2) := by positivity
  have hp2 : 0 ≤ |b.im| * K := by positivity
  have hp3 : 0 ≤ |b.im| / 2 * (1 + K ^ 2) := by positivity
  have hp4 : 0 ≤ M / α := by positivity
  have hS0 : 0 ≤ S := by linarith only [hSdef, hp1, hp2, hp3, hp4, hM0]
  have hSκ : κ / 2 * (1 + K ^ 2) ≤ S := by linarith only [hSdef, hp1, hp2, hp3, hp4, hM0]
  have hSβ : |b.im| * K ≤ S := by linarith only [hSdef, hp1, hp2, hp3, hp4, hM0]
  have hSβ2 : |b.im| / 2 * (1 + K ^ 2) ≤ S := by linarith only [hSdef, hp1, hp2, hp3, hp4, hM0]
  have hSM : M ≤ S := by linarith only [hSdef, hp1, hp2, hp3, hp4, hM0]
  have hSMα : M / α ≤ S := by linarith only [hSdef, hp1, hp2, hp3, hp4, hM0]
  obtain ⟨τ₀, hτ₀def⟩ : ∃ τ₀ : ℝ, τ₀ = min (min 1 (α / (2 * K))) (min (r / Λ) (1 / (6 * S + 6))) :=
    ⟨_, rfl⟩
  have hτ₀ : 0 < τ₀ := by
    rw [hτ₀def]; exact lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨Λ, hΛ0, τ₀, hτ₀, fun τ hτ hττ₀ => ?_⟩
  have hτ1 : τ ≤ 1 := by
    have := hττ₀.le; rw [hτ₀def] at this; exact le_trans this (le_trans (min_le_left _ _) (min_le_left _ _))
  have hτK : 2 * K * τ ≤ α := by
    have h := hττ₀.le; rw [hτ₀def] at h
    have : τ ≤ α / (2 * K) := le_trans h (le_trans (min_le_left _ _) (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  have hτr : Λ * τ ≤ r := by
    have h := hττ₀.le; rw [hτ₀def] at h
    have : τ ≤ r / Λ := le_trans h (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [le_div_iff₀ hΛ0] at this; linarith only [this]
  have hτS : S * τ < 1 / 6 := by
    have h := hττ₀; rw [hτ₀def] at h
    have : τ < 1 / (6 * S + 6) := lt_of_lt_of_le h (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at this
    linarith only [this, hτ]
  have hτ2 : τ ^ 2 ≤ τ := by nlinarith only [hτ, hτ1]
  have hKτ2 : K * τ ^ 2 ≤ K * τ := mul_le_mul_of_nonneg_left hτ2 hK0.le
  have hKτ : 0 < K * τ ^ 2 := by positivity
  have hKτα : K * τ ^ 2 < α * τ := by
    have := mul_le_mul_of_nonneg_right hτK hτ.le
    nlinarith only [this, hKτ]
  have hατ : 0 < α * τ := by positivity
  have hαD : α * τ ≤ D * τ := mul_le_mul_of_nonneg_right (by linarith only [hα1, hD3]) hτ.le
  -- the line `Re w = -τ²`
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = -τ ^ 2 := ⟨_, rfl⟩
  have hs₀abs : |s₀| = τ ^ 2 := by rw [hs₀, abs_neg, abs_of_nonneg (by positivity)]
  have hre : ∀ m d : ℝ, (loopModel b s₀ m d).re =
      -τ ^ 2 - κ / 2 * (τ ^ 4 - m ^ 2) + b.im * τ ^ 2 * m + κ * d ^ 2 / 6 := by
    intro m d; rw [loopModel, loop_model_re, hs₀, hκdef]; ring
  have him : ∀ m d : ℝ, (loopModel b s₀ m d).im =
      m + κ * τ ^ 2 * m + b.im / 2 * (τ ^ 4 - m ^ 2) - b.im * d ^ 2 / 6 := by
    intro m d; rw [loopModel, loop_model_im, hs₀, hκdef]; ring
  have hbox : ∀ x d : ℝ, x ≤ K * τ ^ 2 → 0 < d → d ≤ D * τ → |s₀| + x + d ≤ Λ * τ := by
    intro x d hx hd0 hd
    have e : Λ * τ = τ + K * τ + D * τ := by rw [hΛdef]; ring
    rw [hs₀abs, e]; linarith only [hx, hd, hτ2, hKτ2]
  have hErr : ∀ m d : ℝ, |m| ≤ K * τ ^ 2 → 0 < d → d ≤ D * τ →
      ‖loopH g s₀ m d - loopModel b s₀ m d‖ ≤ M * τ ^ 3 := by
    intro m d hm hd0 hd
    have := loopH_sub_model hg hC htay (s₀ := s₀) hd0 hτr (hbox |m| d hm hd0 hd)
    calc _ ≤ C * (Λ * τ) ^ 3 := this
      _ = M * τ ^ 3 := by rw [hMdef]; ring
  have hReErr : ∀ m d : ℝ, |m| ≤ K * τ ^ 2 → 0 < d → d ≤ D * τ →
      |(loopH g s₀ m d).re - (loopModel b s₀ m d).re| ≤ M * τ ^ 3 := fun m d hm hd0 hd => by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hErr m d hm hd0 hd)
  have hImErr : ∀ m d : ℝ, |m| ≤ K * τ ^ 2 → 0 < d → d ≤ D * τ →
      |(loopH g s₀ m d).im - (loopModel b s₀ m d).im| ≤ M * τ ^ 3 := fun m d hm hd0 hd => by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hErr m d hm hd0 hd)
  have hpos : ∀ d ∈ Icc (α * τ) (D * τ), 0 < d := fun d hd => lt_of_lt_of_le hατ hd.1
  -- step 1: the imaginary part has a unique root `φ d` in `m`, moving continuously
  obtain ⟨φ, hφc, hφ⟩ := exists_continuousOn_root (F := fun m d => (loopH g s₀ m d).im)
    (a := -(K * τ ^ 2)) (b := K * τ ^ 2) (c := α * τ) (d := D * τ) (by linarith)
    (fun m _ => Complex.continuous_im.comp_continuousOn
      (continuousOn_loopH hg s₀ (φ := fun _ => m) continuousOn_const hpos))
    (fun d _ => by
      have : Continuous fun m : ℝ => loopH g s₀ m d := by
        unfold loopH
        exact ((continuous_loopNum hg s₀).comp (continuous_id.prodMk continuous_const)).div_const _
      exact (Complex.continuous_im.comp this).continuousOn)
    (fun d hd m hm m' hm' hlt => by
      have hd0 := hpos d hd
      have hmabs : |m| ≤ K * τ ^ 2 := abs_le.mpr ⟨hm.1, hm.2⟩
      have hmabs' : |m'| ≤ K * τ ^ 2 := abs_le.mpr ⟨hm'.1, hm'.2⟩
      have hdiff := loopH_sub_model_diff hg hC htay (s₀ := s₀) hd0 hlt.le hτr
        (hbox _ d (max_le hmabs hmabs') hd0 hd.2)
      have hdiff' : |((loopH g s₀ m' d).im - (loopModel b s₀ m' d).im) -
          ((loopH g s₀ m d).im - (loopModel b s₀ m d).im)| ≤ M / α * τ ^ 2 * (m' - m) := by
        rw [← Complex.sub_im, ← Complex.sub_im, ← Complex.sub_im]
        refine (Complex.abs_im_le_norm _).trans (hdiff.trans ?_)
        rw [div_le_iff₀ hd0]
        have hmm : 0 ≤ m' - m := by linarith only [hlt]
        have e : C * (Λ * τ) ^ 3 * (m' - m) = M / α * τ ^ 2 * (m' - m) * (α * τ) := by
          rw [hMdef]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left hd.1 (by positivity)
      rw [him, him] at hdiff'
      exact loop_ineq_mono hτ hτ1 hκ.le hlt hmabs hmabs' hSβ hSMα hτS hdiff')
    (fun d hd => by
      have hd0 := hpos d hd
      have h := hImErr (-(K * τ ^ 2)) d (by rw [abs_neg, abs_of_pos hKτ]) hd0 hd.2
      rw [him] at h
      exact loop_ineq_im_bot hτ hτ1 hκ.le hKdef hd0 hd.2 hSβ2 hSM hτS h)
    (fun d hd => by
      have hd0 := hpos d hd
      have h := hImErr (K * τ ^ 2) d (by rw [abs_of_pos hKτ]) hd0 hd.2
      rw [him] at h
      exact loop_ineq_im_top hτ hτ1 hκ.le hKdef hd0 hd.2 hSβ2 hSM hτS h)
  -- step 2: along the root curve the real part changes sign
  have hψc : ContinuousOn (fun d => (loopH g s₀ (φ d) d).re) (Icc (α * τ) (D * τ)) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_loopH hg s₀ hφc hpos)
  have hφabs : ∀ d ∈ Icc (α * τ) (D * τ), |φ d| ≤ K * τ ^ 2 := fun d hd =>
    abs_le.mpr ⟨(hφ d hd).1.1.le, (hφ d hd).1.2.le⟩
  have hl : (loopH g s₀ (φ (α * τ)) (α * τ)).re < 0 := by
    have hd : α * τ ∈ Icc (α * τ) (D * τ) := ⟨le_rfl, hαD⟩
    have h := hReErr _ _ (hφabs _ hd) hατ hαD
    rw [hre] at h
    exact loop_ineq_re_left hτ hτ1 hκ.le hκα hα0.le hα1 rfl (hφabs _ hd) hSκ hSβ hSM hτS h
  have hh : 0 < (loopH g s₀ (φ (D * τ)) (D * τ)).re := by
    have hd : D * τ ∈ Icc (α * τ) (D * τ) := ⟨hαD, le_rfl⟩
    have h := hReErr _ _ (hφabs _ hd) (lt_of_lt_of_le hατ hαD) le_rfl
    rw [hre] at h
    exact loop_ineq_re_right hτ hτ1 hκ.le hκD rfl (hφabs _ hd) hSκ hSβ hSM hτS h
  obtain ⟨d, hd, hψ⟩ := intermediate_value_Icc hαD hψc ⟨hl.le, hh.le⟩
  have hd0 := hpos d hd
  have hH : loopH g s₀ (φ d) d = 0 := Complex.ext (by simpa using hψ) (by simpa using (hφ d hd).2)
  have hint : ∫ v in (φ d - d)..(φ d + d), g ((s₀ : ℂ) + v * I) = 0 := by
    unfold loopH at hH
    rcases div_eq_zero_iff.mp hH with h | h
    · exact h
    · exact absurd h (loop_two_d_ne hd0)
  have hφd := (hφ d hd).1
  refine ⟨φ d - d, φ d + d, ?_, ?_, ?_, ?_, ?_⟩
  · have e : Λ * τ = τ + K * τ + D * τ := by rw [hΛdef]; ring
    rw [e]; linarith only [hφd.1, hd.2, hKτ2, hτ]
  · linarith only [hφd.2, hd.1, hKτα]
  · linarith only [hφd.1, hd.1, hKτα]
  · have e : Λ * τ = τ + K * τ + D * τ := by rw [hΛdef]; ring
    rw [e]; linarith only [hφd.2, hd.2, hKτ2, hτ]
  · rw [← hs₀]; exact hint

lemma loop_ineq_right_pos {ε κ β C δ m d x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hd0 : 0 < d) (hmd : |m| + d ≤ δ) (hδ : 8 * C * δ ≤ κ / 6)
    (hεA : (κ / 2 + β ^ 2 / κ + 4 * C) * ε ≤ 1 / 2)
    (hx : |x - (ε - κ / 2 * (ε ^ 2 - m ^ 2) - β * ε * m + κ * d ^ 2 / 6)| ≤ C * (ε + (|m| + d)) ^ 3) :
    0 < x := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = |m| + d := ⟨_, rfl⟩
  rw [← ha] at hx hmd
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hcube : (ε + a) ^ 3 ≤ 4 * (ε ^ 3 + a ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg hε.le ha0) (sq_nonneg (ε - a))]
  have ha3 : a ^ 3 ≤ δ * a ^ 2 := by
    have : a ^ 3 = a * a ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hmd]) (sq_nonneg a)
  have ha2 : a ^ 2 ≤ 2 * (m ^ 2 + d ^ 2) := by
    rw [ha]; have := sq_abs m; nlinarith [sq_nonneg (|m| - d)]
  have hδ0 : 0 ≤ δ := le_trans ha0 hmd
  have hrem : C * (ε + a) ^ 3 ≤ 4 * C * ε ^ 3 + 8 * C * δ * (m ^ 2 + d ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hcube hC
    have h2 : C * a ^ 3 ≤ C * (δ * (2 * (m ^ 2 + d ^ 2))) :=
      mul_le_mul_of_nonneg_left (ha3.trans (mul_le_mul_of_nonneg_left ha2 hδ0)) hC
    nlinarith
  have hβ : β * ε * m ≤ κ / 4 * m ^ 2 + β ^ 2 / κ * ε ^ 2 := by
    have h1 : κ * (β * ε * m) ≤ κ * (κ / 4 * m ^ 2 + β ^ 2 / κ * ε ^ 2) := by
      have e : κ * (κ / 4 * m ^ 2 + β ^ 2 / κ * ε ^ 2) = κ ^ 2 / 4 * m ^ 2 + β ^ 2 * ε ^ 2 := by
        field_simp
      rw [e]; nlinarith [sq_nonneg (κ * m / 2 - β * ε)]
    exact le_of_mul_le_mul_left h1 hκ
  have hδm : 8 * C * δ * (m ^ 2 + d ^ 2) ≤ κ / 6 * (m ^ 2 + d ^ 2) :=
    mul_le_mul_of_nonneg_right hδ (by positivity)
  have hε3 : ε ^ 3 ≤ ε ^ 2 := by
    have : ε ^ 3 = ε ^ 2 * ε := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hε1
  have hlin : (κ / 2 + β ^ 2 / κ + 4 * C) * ε ^ 2 ≤ ε / 2 := by
    have : (κ / 2 + β ^ 2 / κ + 4 * C) * ε ^ 2 = ((κ / 2 + β ^ 2 / κ + 4 * C) * ε) * ε := by ring
    rw [this]; nlinarith
  have hx1 := (abs_le.mp hx).1
  have h4C : 4 * C * ε ^ 3 ≤ 4 * C * ε ^ 2 := mul_le_mul_of_nonneg_left hε3 (by positivity)
  nlinarith [sq_nonneg m, sq_nonneg d]

/-- **No own loop on the right.** With the same hypotheses, on every line `Re w = ε` with `0 < ε < ε₀` the
trail is injective on the window `[-δ, δ]`: no `∫_{u₁}^{u₂} g(ε + iv) dv` vanishes there. -/
theorem loop_right_none {g : ℂ → ℂ} (hg : Continuous g) {b : ℂ} (hb : b.re < 0) {C r : ℝ} (hC : 0 ≤ C)
    (hr : 0 < r) (htay : ∀ w : ℂ, ‖w‖ ≤ r → ‖g w - (w + b / 2 * w ^ 2)‖ ≤ C * ‖w‖ ^ 3) :
    ∃ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ u₁ u₂ : ℝ, -δ ≤ u₁ → u₁ < u₂ → u₂ ≤ δ →
      ∫ v in u₁..u₂, g ((ε : ℂ) + v * I) ≠ 0 := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = -b.re := ⟨_, rfl⟩
  have hκ : 0 < κ := by linarith only [hκdef, hb]
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (r / 2) (κ / (48 * C + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 2 := by rw [hδdef]; exact min_le_left _ _
  have hδκ : 8 * C * δ ≤ κ / 6 := by
    have h1 : δ ≤ κ / (48 * C + 1) := by rw [hδdef]; exact min_le_right _ _
    have h2 : 8 * C * δ ≤ 8 * C * (κ / (48 * C + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 8 * C * (κ / (48 * C + 1)) ≤ κ / 6 := by
      rw [show 8 * C * (κ / (48 * C + 1)) = (8 * C * κ) / (48 * C + 1) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith only [h2, h3]
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = κ / 2 + b.im ^ 2 / κ + 4 * C := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  obtain ⟨ε₀, hε₀def⟩ : ∃ ε₀ : ℝ, ε₀ = min 1 (min (r / 2) (1 / (2 * A + 1))) := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := by rw [hε₀def]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ0, ε₀, hε₀, fun ε hε hεε₀ u₁ u₂ hu₁ hlt hu₂ => ?_⟩
  have hε1 : ε ≤ 1 := by
    have := hεε₀.le; rw [hε₀def] at this; exact this.trans (min_le_left _ _)
  have hεr : ε ≤ r / 2 := by
    have := hεε₀.le; rw [hε₀def] at this; exact this.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεA : A * ε ≤ 1 / 2 := by
    have := hεε₀.le; rw [hε₀def] at this
    have h : ε ≤ 1 / (2 * A + 1) := this.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith only [h, hA0, hε]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (u₁ + u₂) / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (u₂ - u₁) / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; linarith only [hlt]
  have hmd : |m| + d ≤ δ := by
    rcases le_total 0 m with h | h
    · rw [abs_of_nonneg h, hm, hd]; linarith only [hu₂]
    · rw [abs_of_nonpos h, hm, hd]; linarith only [hu₁]
  have hu₁' : u₁ = m - d := by rw [hm, hd]; ring
  have hu₂' : u₂ = m + d := by rw [hm, hd]; ring
  intro h0
  have hH : loopH g ε m d = 0 := by
    rw [loopH, ← hu₁', ← hu₂', h0, zero_div]
  have hpt : |ε| + |m| + d ≤ r := by rw [abs_of_pos hε]; linarith only [hmd, hδr, hεr]
  have herr := loopH_sub_model hg hC htay (s₀ := ε) (L := |ε| + |m| + d) hd0 hpt le_rfl
  have hre : |(loopH g ε m d).re - (loopModel b ε m d).re| ≤ C * (ε + (|m| + d)) ^ 3 := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (herr.trans (le_of_eq ?_))
    rw [abs_of_pos hε]; ring
  rw [loopModel, loop_model_re] at hre
  have hmodel : ε + b.re / 2 * (ε ^ 2 - m ^ 2) - b.im * ε * m - b.re * d ^ 2 / 6 =
      ε - κ / 2 * (ε ^ 2 - m ^ 2) - b.im * ε * m + κ * d ^ 2 / 6 := by rw [hκdef]; ring
  rw [hmodel] at hre
  have hpos := loop_ineq_right_pos hε hε1 hκ hC hd0 hmd hδκ (by rw [← hAdef]; exact hεA) hre
  rw [hH, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-! ### From the model to ζ -/

/-- **Second-order Taylor bound** for an analytic function, coefficients identified as derivatives. -/
theorem analyticAt_taylor2 {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ w : ℂ, ‖w‖ ≤ r →
      ‖f (x + w) - (f x + deriv f x * w + deriv (deriv f) x / 2 * w ^ 2)‖ ≤ C * ‖w‖ ^ 3 := by
  obtain ⟨p, R, hp⟩ := hf
  have hO := hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3
  have hps : ∀ y : ℂ, p.partialSum 3 y = f x + deriv f x * y + deriv (deriv f) x / 2 * y ^ 2 := by
    intro y
    have h0 : p 0 (fun _ => y) = f x := hp.hasFPowerSeriesAt.coeff_zero _
    have h1 := hp.factorial_smul y 1
    have h2 := hp.factorial_smul y 2
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h1 h2
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, iteratedDeriv_one] at h1 h2
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    simp only [Nat.factorial, Nat.succ_eq_add_one, zero_add, mul_one, one_smul, pow_one, smul_eq_mul] at h1 h2
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0]
    have e2 : p 2 (fun _ => y) = deriv (deriv f) x / 2 * y ^ 2 := by
      have : (2 : ℕ) • p 2 (fun _ => y) = y ^ 2 * deriv (deriv f) x := h2
      rw [two_nsmul] at this
      linear_combination this / 2
    rw [h1, e2]
    ring
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hc
  refine ⟨max c 0, ε / 2, le_max_right _ _, by positivity, fun w hw => ?_⟩
  have hd : dist w 0 < ε := by rw [dist_zero_right]; linarith
  have := hball hd
  simp only at this
  rw [hps] at this
  calc _ ≤ c * ‖‖w‖ ^ 3‖ := this
    _ = c * ‖w‖ ^ 3 := by rw [norm_pow, norm_norm]
    _ ≤ max c 0 * ‖w‖ ^ 3 := by gcongr; exact le_max_left _ _

/-- Radial clamp onto the closed ball of radius `r` (identity inside, continuous everywhere). -/
noncomputable def ballClamp (r : ℝ) (w : ℂ) : ℂ := ((r / max ‖w‖ r : ℝ) : ℂ) * w

lemma ballClamp_of_le {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ r) : ballClamp r w = w := by
  rw [ballClamp, max_eq_right hw, div_self hr.ne', Complex.ofReal_one, one_mul]

lemma norm_ballClamp_le {r : ℝ} (hr : 0 < r) (w : ℂ) : ‖ballClamp r w‖ ≤ r := by
  have hm : 0 < max ‖w‖ r := lt_of_lt_of_le hr (le_max_right _ _)
  rw [ballClamp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hr.le

lemma continuous_ballClamp {r : ℝ} (hr : 0 < r) : Continuous (ballClamp r) := by
  unfold ballClamp
  have hm : Continuous fun w : ℂ => max ‖w‖ r := continuous_norm.max continuous_const
  refine (Complex.continuous_ofReal.comp (continuous_const.div hm fun w => ?_)).mul continuous_id
  exact (lt_of_lt_of_le hr (le_max_right _ _)).ne'

/-- The rescaled zeta near a simple zero on the critical line satisfies the model hypotheses. -/
lemma zeta_model_data {t : ℝ} (hz : riemannZeta (1 / 2 + (t : ℂ) * I) = 0)
    (hz' : deriv riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 / 4 ∧
      Continuous (fun w => riemannZeta (1 / 2 + (t : ℂ) * I + ballClamp r w) /
        deriv riemannZeta (1 / 2 + (t : ℂ) * I)) ∧
      ∀ w : ℂ, ‖w‖ ≤ r →
        ‖riemannZeta (1 / 2 + (t : ℂ) * I + ballClamp r w) / deriv riemannZeta (1 / 2 + (t : ℂ) * I) -
          (w + deriv (deriv riemannZeta) (1 / 2 + (t : ℂ) * I) / deriv riemannZeta (1 / 2 + (t : ℂ) * I) / 2 *
            w ^ 2)‖ ≤ C * ‖w‖ ^ 3 := by
  set ρ : ℂ := 1 / 2 + (t : ℂ) * I with hρ
  set A : ℂ := deriv riemannZeta ρ with hA
  obtain ⟨C₀, r₀, hC₀, hr₀, htay⟩ := analyticAt_taylor2 (loop_analyticAt_zeta (loop_crit_ne_one t))
  refine ⟨C₀ / ‖A‖, min r₀ (1 / 4), by positivity, lt_min hr₀ (by norm_num), min_le_right _ _, ?_, ?_⟩
  · have hr : 0 < min r₀ (1 / 4) := lt_min hr₀ (by norm_num)
    refine Continuous.div_const ?_ _
    refine continuous_iff_continuousAt.mpr fun w => ?_
    have hne : ρ + ballClamp (min r₀ (1 / 4)) w ≠ 1 := by
      intro h
      have h1 := congrArg Complex.re h
      have h2 := Complex.abs_re_le_norm (ballClamp (min r₀ (1 / 4)) w)
      have h3 := norm_ballClamp_le hr w
      have h4 : min r₀ (1 / 4) ≤ 1 / 4 := min_le_right _ _
      simp [hρ] at h1
      have := (abs_le.mp (h2.trans (h3.trans h4))).2
      linarith
    have hc : ContinuousAt (fun w => ρ + ballClamp (min r₀ (1 / 4)) w) w :=
      (continuous_const.add (continuous_ballClamp hr)).continuousAt
    exact ContinuousAt.comp (g := riemannZeta) (f := fun w => ρ + ballClamp (min r₀ (1 / 4)) w) (x := w)
      (differentiableAt_riemannZeta hne).continuousAt hc
  · intro w hw
    have hr : 0 < min r₀ (1 / 4) := lt_min hr₀ (by norm_num)
    rw [ballClamp_of_le hr hw]
    have hw0 : ‖w‖ ≤ r₀ := hw.trans (min_le_left _ _)
    have hT := htay w hw0
    rw [hz] at hT
    have hA0 : A ≠ 0 := hz'
    have e : riemannZeta (ρ + w) / A - (w + deriv (deriv riemannZeta) ρ / A / 2 * w ^ 2) =
        (riemannZeta (ρ + w) - (0 + A * w + deriv (deriv riemannZeta) ρ / 2 * w ^ 2)) / A := by
      field_simp
      ring
    rw [e, norm_div, div_le_iff₀ (norm_pos_iff.mpr hA0)]
    calc _ ≤ C₀ * ‖w‖ ^ 3 := hT
      _ = C₀ / ‖A‖ * ‖w‖ ^ 3 * ‖A‖ := by field_simp

/-- **Own loop of a zeta zero (left side).** At a simple zero `1/2 + it`, `t ≥ 7`, for every small `τ > 0` the trail
along `σ = 1/2 - τ²` crosses itself around height `t`: `∫_{t₁}^{t₂} ζ(1/2 - τ² + iu) du = 0` with
`t - Λτ ≤ t₁ < t < t₂ ≤ t + Λτ`. -/
theorem zeta_own_loop_left {t : ℝ} (ht : 7 ≤ t) (hz : riemannZeta (1 / 2 + (t : ℂ) * I) = 0)
    (hz' : deriv riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) :
    ∃ Λ > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∃ t₁ t₂ : ℝ, t - Λ * τ ≤ t₁ ∧ t₁ < t ∧ t < t₂ ∧
      t₂ ≤ t + Λ * τ ∧ ∫ u in t₁..t₂, riemannZeta (((1 / 2 - τ ^ 2 : ℝ) : ℂ) + u * I) = 0 := by
  set ρ : ℂ := 1 / 2 + (t : ℂ) * I with hρ
  set A : ℂ := deriv riemannZeta ρ with hA
  have hb : (deriv (deriv riemannZeta) ρ / A).re < 0 := (touchdown_bends_clockwise ht hz hz').2
  obtain ⟨C, r, hC, hr, hr4, hgc, htay⟩ := zeta_model_data hz hz'
  obtain ⟨Λ, hΛ, τ₀, hτ₀, hloop⟩ := loop_left hgc hb hC hr htay
  refine ⟨Λ, hΛ, min τ₀ (min 1 (r / (Λ + 1))), lt_min hτ₀ (lt_min one_pos (by positivity)),
    fun τ hτ hττ₀ => ?_⟩
  have hτ0 : τ < τ₀ := lt_of_lt_of_le hττ₀ (min_le_left _ _)
  have hτ1 : τ ≤ 1 := hττ₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτr : τ * (Λ + 1) ≤ r := by
    have := hττ₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨u₁, u₂, h1, h2, h3, h4, hint⟩ := hloop τ hτ hτ0
  refine ⟨t + u₁, t + u₂, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hτ2 : τ ^ 2 ≤ τ := by nlinarith
  have hcongr : Set.EqOn (fun v : ℝ => riemannZeta (ρ + ballClamp r (((-τ ^ 2 : ℝ) : ℂ) + v * I)) / A)
      (fun v : ℝ => riemannZeta (((1 / 2 - τ ^ 2 : ℝ) : ℂ) + (t + v) * I) / A) (Set.uIcc u₁ u₂) := by
    intro v hv
    have hvabs : |v| ≤ Λ * τ := by
      rw [Set.uIcc_of_le (by linarith)] at hv
      rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
    have hn : ‖((-τ ^ 2 : ℝ) : ℂ) + v * I‖ ≤ r := by
      refine (loop_norm_path _ v).trans ?_
      rw [abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    simp only
    rw [ballClamp_of_le hr hn]
    congr 2
    rw [hρ]; push_cast; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div] at hint
  have hA0 : A ≠ 0 := hz'
  have hint' : ∫ v in u₁..u₂, riemannZeta (((1 / 2 - τ ^ 2 : ℝ) : ℂ) + (t + v) * I) = 0 := by
    rcases div_eq_zero_iff.mp hint with h | h
    · exact h
    · exact absurd h hA0
  have hsub := intervalIntegral.integral_comp_add_left
    (fun u : ℝ => riemannZeta (((1 / 2 - τ ^ 2 : ℝ) : ℂ) + u * I)) t (a := u₁) (b := u₂)
  simp only at hsub
  have e : (fun v : ℝ => riemannZeta (((1 / 2 - τ ^ 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)) =
      fun v : ℝ => riemannZeta (((1 / 2 - τ ^ 2 : ℝ) : ℂ) + ((t : ℂ) + v) * I) := by
    ext v; push_cast; ring_nf
  rw [← hsub]
  simpa [Complex.ofReal_add] using hint'

/-- **No own loop of a zeta zero on the right side.** At a simple zero `1/2 + it`, `t ≥ 7`, there is a window
`[t - δ, t + δ]` on which every trail along `σ = 1/2 + ε`, `0 < ε < ε₀`, is injective. -/
theorem zeta_no_loop_right {t : ℝ} (ht : 7 ≤ t) (hz : riemannZeta (1 / 2 + (t : ℂ) * I) = 0)
    (hz' : deriv riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) :
    ∃ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ t₁ t₂ : ℝ, t - δ ≤ t₁ → t₁ < t₂ → t₂ ≤ t + δ →
      ∫ u in t₁..t₂, riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + u * I) ≠ 0 := by
  set ρ : ℂ := 1 / 2 + (t : ℂ) * I with hρ
  set A : ℂ := deriv riemannZeta ρ with hA
  have hb : (deriv (deriv riemannZeta) ρ / A).re < 0 := (touchdown_bends_clockwise ht hz hz').2
  obtain ⟨C, r, hC, hr, hr4, hgc, htay⟩ := zeta_model_data hz hz'
  obtain ⟨δ, hδ, ε₀, hε₀, hnone⟩ := loop_right_none hgc hb hC hr htay
  refine ⟨min δ (r / 2), lt_min hδ (by positivity), min ε₀ (r / 2), lt_min hε₀ (by positivity),
    fun ε hε hεε₀ t₁ t₂ h1 hlt h2 => ?_⟩
  have hδ' : min δ (r / 2) ≤ δ := min_le_left _ _
  have hδr : min δ (r / 2) ≤ r / 2 := min_le_right _ _
  have hεr : ε ≤ r / 2 := hεε₀.le.trans (min_le_right _ _)
  have hne := hnone ε hε (lt_of_lt_of_le hεε₀ (min_le_left _ _)) (t₁ - t) (t₂ - t) (by linarith)
    (by linarith) (by linarith)
  intro h0
  apply hne
  have hcongr : Set.EqOn (fun v : ℝ => riemannZeta (ρ + ballClamp r ((ε : ℂ) + v * I)) / A)
      (fun v : ℝ => riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (t + v) * I) / A) (Set.uIcc (t₁ - t) (t₂ - t)) := by
    intro v hv
    have hvabs : |v| ≤ min δ (r / 2) := by
      rw [Set.uIcc_of_le (by linarith)] at hv
      rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
    have hn : ‖(ε : ℂ) + v * I‖ ≤ r := by
      refine (loop_norm_path _ v).trans ?_
      rw [abs_of_pos hε]; linarith
    simp only
    rw [ballClamp_of_le hr hn]
    congr 2
    rw [hρ]; push_cast; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div]
  have hsub := intervalIntegral.integral_comp_add_left
    (fun u : ℝ => riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + u * I)) t (a := t₁ - t) (b := t₂ - t)
  simp only [add_sub_cancel] at hsub
  have e : ∫ v in (t₁ - t)..(t₂ - t), riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + ((t : ℂ) + v) * I) =
      ∫ u in t₁..t₂, riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + u * I) := by
    rw [← hsub]; congr 1; ext v; push_cast; ring_nf
  rw [e, h0, zero_div]

/-- The `σ`-trail of ζ. -/
noncomputable def sigmaTrail (σ s : ℝ) : ℂ := ∫ u in (0 : ℝ)..s, riemannZeta ((σ : ℂ) + u * I)

lemma continuous_zeta_vertical {σ : ℝ} (hσ : σ ≠ 1) : Continuous fun u : ℝ => riemannZeta ((σ : ℂ) + u * I) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hne : (σ : ℂ) + u * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hσ this
  have hf : ContinuousAt (fun u : ℝ => (σ : ℂ) + u * I) u := by fun_prop
  exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => (σ : ℂ) + u * I) (x := u)
    (differentiableAt_riemannZeta hne).continuousAt hf

/-- **The local loop law.** At every simple zero `1/2 + it` of ζ with `t ≥ 7`:
* just LEFT of the critical line the trail ties its own loop around height `t`:
  for small `τ`, `T_{1/2-τ²}(t₁) = T_{1/2-τ²}(t₂)` with `t₁ < t < t₂`;
* just RIGHT of it the trail is simple near height `t`: `T_{1/2+ε}` is injective on `[t - δ, t + δ]`. -/
theorem local_loop_law {t : ℝ} (ht : 7 ≤ t) (hz : riemannZeta (1 / 2 + (t : ℂ) * I) = 0)
    (hz' : deriv riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) :
    (∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∃ t₁ t₂ : ℝ, t₁ < t ∧ t < t₂ ∧
      sigmaTrail (1 / 2 - τ ^ 2) t₁ = sigmaTrail (1 / 2 - τ ^ 2) t₂) ∧
    (∃ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → Set.InjOn (sigmaTrail (1 / 2 + ε)) (Set.Icc (t - δ) (t + δ))) := by
  constructor
  · obtain ⟨Λ, hΛ, τ₀, hτ₀, h⟩ := zeta_own_loop_left ht hz hz'
    refine ⟨min τ₀ 1, lt_min hτ₀ one_pos, fun τ hτ hτ₀' => ?_⟩
    obtain ⟨t₁, t₂, -, h1, h2, -, hint⟩ := h τ hτ (lt_of_lt_of_le hτ₀' (min_le_left _ _))
    refine ⟨t₁, t₂, h1, h2, ?_⟩
    have hσ : (1 / 2 - τ ^ 2 : ℝ) ≠ 1 := by nlinarith [sq_nonneg τ]
    exact ((trail_eq_iff (continuous_zeta_vertical hσ) t₁ t₂).mpr hint).symm
  · obtain ⟨δ, hδ, ε₀, hε₀, h⟩ := zeta_no_loop_right ht hz hz'
    refine ⟨δ, hδ, min ε₀ (1 / 4), lt_min hε₀ (by norm_num), fun ε hε hεε₀ x hx y hy hxy => ?_⟩
    have hε' : ε < ε₀ := lt_of_lt_of_le hεε₀ (min_le_left _ _)
    have hε4 : ε < 1 / 4 := lt_of_lt_of_le hεε₀ (min_le_right _ _)
    have hσ : (1 / 2 + ε : ℝ) ≠ 1 := by linarith
    have hc := continuous_zeta_vertical hσ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h ε hε hε' x y hx.1 hlt hy.2 ((trail_eq_iff hc x y).mp hxy.symm)
    · exact h ε hε hε' y x hy.1 hgt hx.2 ((trail_eq_iff hc y x).mp hxy)

end Generations
