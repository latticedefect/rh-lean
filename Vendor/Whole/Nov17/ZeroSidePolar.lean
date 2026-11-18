-- VENDORED from intake/raw/plans_2026-11-17/real_axis_door/ZeroSidePolar.lean@78f64cc30 (whole file, sealed as it is; source sha256 38fa3daa6422f7fc5f260dd01e22a67fae04cba7fb2d8892b4275e8ff39b5c97): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The explicit formula on windows, polarised (step 1 of `NOTES.md` §8).

The record has the explicit formula for one window, sealed in `Vendor/Whole/Nov05/EFBridge.lean`:
`W_x(g) = Σ_{ρ on the line} m_ρ ĝ(γ)² + Σ_{ρ off the line} m_ρ (A_g(ρ)² − B_g(ρ)²)`. Here it is polarised to two
windows: `B_x(g, h) = Σ_{on} m_ρ ĝ(γ) ĥ(γ) + Σ_{off} m_ρ (A_g A_h − B_g B_h)`.
The convergence of the on-line sum comes from the sealed boundary measure. The convergence of the off-line sum is
private in the sealed file; it is re-derived here from a decay bound for the transform of a window, uniform in the
strip, and the frozen `xiZeros_summable_divisor_inv_sq`.
-/
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_Hadamard
import Vendor.Whole.Nov05.EFBridge
import Theorems.Thm_RH_Thesis_Xi_xiZeros_summable_divisor_inv_sq
import Theorems.Thm_RH_RungRoute_xiDivisor_nonneg
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff

namespace RH.Connections.NullWindow

open MeasureTheory Set Filter Topology RH.Thesis RH.Thesis.Xi RH.ConnectWeil RH.EFBridge
open scoped ArithmeticFunction

/-! ### The sealed formula in public names -/

/-- **The sealed explicit formula on windows, in public names.** For a window `g` of level `x`,
`W_x(g) = Σ_{ρ on the line} m_ρ ĝ(γ)² + Σ_{ρ off the line} m_ρ (A_g(ρ)² − B_g(ρ)²)`, with `A`, `B` the cosh and sinh
parts of the transform at `ρ` (`RH.EFBridge.coshPart`, `sinhPart`). On the route: the formula a proof of `KernelNull`
polarises and passes to the kernel. -/
theorem weilForm_eq_zeroSide {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g =
      (∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) * cosTransform g u.val.im ^ 2)
        + ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else
            (xiDivisor u.val : ℝ) * (coshPart g u.val ^ 2 - sinhPart g u.val ^ 2) := by
  have h := weilForm_eq_onLine_add_offLine hx hg
  rw [offLineSum_eq hg] at h
  exact h

/-! ### Windows: sums, differences, and the linearity of the parts -/

theorem isWindow_sub_fun {y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) :
    IsWindow y (fun w => g w - h w) where
  smooth := hg.smooth.sub hh.smooth
  even := fun w => by simp [hg.even, hh.even]
  support := fun w hw => by simp [hg.support w hw, hh.support w hw]

theorem cosTransform_sub_fun {y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (τ : ℝ) :
    cosTransform (fun w => g w - h w) τ = cosTransform g τ - cosTransform h τ := by
  unfold cosTransform
  simp_rw [sub_mul]
  exact integral_sub (int_cos hg τ) (int_cos hh τ)

theorem coshPart_add_fun {y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (ρ : ℂ) :
    coshPart (fun w => g w + h w) ρ = coshPart g ρ + coshPart h ρ := by
  unfold coshPart
  simp_rw [add_mul]
  exact integral_add (window_integrable_mul hg (by fun_prop)) (window_integrable_mul hh (by fun_prop))

theorem coshPart_sub_fun {y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (ρ : ℂ) :
    coshPart (fun w => g w - h w) ρ = coshPart g ρ - coshPart h ρ := by
  unfold coshPart
  simp_rw [sub_mul]
  exact integral_sub (window_integrable_mul hg (by fun_prop)) (window_integrable_mul hh (by fun_prop))

theorem sinhPart_add_fun {y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (ρ : ℂ) :
    sinhPart (fun w => g w + h w) ρ = sinhPart g ρ + sinhPart h ρ := by
  unfold sinhPart
  simp_rw [add_mul]
  exact integral_add (window_integrable_mul hg (by fun_prop)) (window_integrable_mul hh (by fun_prop))

theorem sinhPart_sub_fun {y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (ρ : ℂ) :
    sinhPart (fun w => g w - h w) ρ = sinhPart g ρ - sinhPart h ρ := by
  unfold sinhPart
  simp_rw [sub_mul]
  exact integral_sub (window_integrable_mul hg (by fun_prop)) (window_integrable_mul hh (by fun_prop))

/-! ### The form's side -/

/-- **The polarisation of the form**: for windows `g`, `h` of a level, `W_x(g + h) − W_x(g − h) = 4 B_x(g, h)`, with
`B_x` the sealed `weilBilin`. On the route: from the sealed `weilForm_combo_all` on the family `(g, h)`. -/
theorem weilForm_polar {y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (x : ℝ) :
    weilForm x (fun w => g w + h w) - weilForm x (fun w => g w - h w) = 4 * weilBilin x g h := by
  set φ : Fin 2 → ℝ → ℝ := ![g, h] with hφdef
  have hφ : ∀ i, IsWindow y (φ i) := by
    intro i
    fin_cases i
    · simpa [hφdef] using hg
    · simpa [hφdef] using hh
  have e1 : (fun w => g w + h w) = combo φ ![1, 1] := by
    funext w
    simp [combo, Fin.sum_univ_two, hφdef]
  have e2 : (fun w => g w - h w) = combo φ ![1, -1] := by
    funext w
    simp [combo, Fin.sum_univ_two, hφdef, sub_eq_add_neg]
  have hsym : gram x φ 1 0 = gram x φ 0 1 := congrFun (congrFun (gram_transpose hφ x) 0) 1
  have hG : gram x φ 0 1 = (1 / Real.pi) * archBilin g h - 2 * primeBilin x g h := by
    simp [gram, hφdef]
  have hc0 : poleVec φ 0 = poleMoment g := by simp [poleVec, hφdef]
  have hc1 : poleVec φ 1 = poleMoment h := by simp [poleVec, hφdef]
  rw [e1, e2, weilForm_combo_all_vendored hφ x, weilForm_combo_all_vendored hφ x]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsym, hG, hc0, hc1]
  unfold weilBilin
  ring

/-- For even functions the polarised form of `Def_RH_Connections_NullWindow` is the sealed `weilBilin`. -/
theorem weilB_eq_weilBilin {g h : ℝ → ℝ} (hg : ∀ w, g (-w) = g w) (hh : ∀ w, h (-w) = h w) (x : ℝ) :
    weilB x g h = weilBilin x g h := by
  unfold weilB weilBilin archBilin primeBilin
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [crossAutocorr_comm hh hg (Real.log n)]
  ring

/-! ### The zero side -/

/-- The on-line part of the explicit formula converges, for every window. On the route: from the sealed boundary
measure (`RH.EFBridge.integrable_boundaryMeasure`). -/
theorem onLine_summable {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Summable fun u : XiZeros =>
      (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) * cosTransform g u.val.im ^ 2 := by
  have hI := integrable_boundaryMeasure hg
  unfold boundaryMeasure at hI
  have hs := (hasSum_integral_measure hI).summable
  refine (hs.mul_left (1 / Real.pi)).congr fun u => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (wt_nonneg u), smul_eq_mul]
  unfold wt
  split_ifs
  · field_simp
    exact mul_comm _ _
  · simp

/-- The off-line part of the explicit formula converges for `g`. In the sealed file this is a private statement; here
it is a property, proved for windows below. -/
def OffLineSummable (g : ℝ → ℝ) : Prop :=
  Summable fun u : XiZeros => if u.val.re = 1 / 2 then 0 else
    (xiDivisor u.val : ℝ) * (coshPart g u.val ^ 2 - sinhPart g u.val ^ 2)

/-- The off-line part converges as soon as the parts at the zeros satisfy `|A² − B²| ≤ K/‖ρ‖²`. On the route: the
frozen `xiZeros_summable_divisor_inv_sq` does the rest. -/
theorem offLineSummable_of_bound {g : ℝ → ℝ} (K : ℝ)
    (hK : ∀ u : XiZeros, |coshPart g u.val ^ 2 - sinhPart g u.val ^ 2| ≤ K / ‖u.val‖ ^ 2) : OffLineSummable g := by
  refine Summable.of_norm_bounded (xiZeros_summable_divisor_inv_sq.mul_left K) fun u => ?_
  have hm : (0 : ℝ) ≤ xiDivisor u.val := RH.RungRoute.xiDivisor_nonneg u
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_zero]
    have h0 : (0 : ℝ) ≤ K / ‖u.val‖ ^ 2 := le_trans (abs_nonneg _) (hK u)
    have h1 : (0 : ℝ) ≤ (xiDivisor u.val : ℝ) * (K / ‖u.val‖ ^ 2) := mul_nonneg hm h0
    calc (0 : ℝ) ≤ (xiDivisor u.val : ℝ) * (K / ‖u.val‖ ^ 2) := h1
      _ = K * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by ring
  · rw [abs_mul, abs_of_nonneg hm]
    calc (xiDivisor u.val : ℝ) * |coshPart g u.val ^ 2 - sinhPart g u.val ^ 2|
        ≤ (xiDivisor u.val : ℝ) * (K / ‖u.val‖ ^ 2) := mul_le_mul_of_nonneg_left (hK u) hm
      _ = K * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by ring

/-- **The explicit formula on windows, polarised**, given the convergence of the off-line parts of `g + h` and
`g − h`: `B_x(g, h) = Σ_{ρ on the line} m_ρ ĝ(γ) ĥ(γ) + Σ_{ρ off the line} m_ρ (A_g(ρ) A_h(ρ) − B_g(ρ) B_h(ρ))`. On the
route: the zero side of the pairing of two windows, which the nullity of the kernel of `ξ` is read from. -/
theorem weilBilin_eq_zeroSide_of_summable {x : ℝ} (hx : 1 < x) {g h : ℝ → ℝ} (hg : IsWindow x g)
    (hh : IsWindow x h) (hsP : OffLineSummable (fun w => g w + h w))
    (hsM : OffLineSummable (fun w => g w - h w)) :
    weilBilin x g h =
      (∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
          (cosTransform g u.val.im * cosTransform h u.val.im))
        + ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else
            (xiDivisor u.val : ℝ) * (coshPart g u.val * coshPart h u.val - sinhPart g u.val * sinhPart h u.val) := by
  have hP := isWindow_add hg hh
  have hM := isWindow_sub_fun hg hh
  have hpol := weilForm_polar hg hh x
  rw [weilForm_eq_zeroSide hx hP, weilForm_eq_zeroSide hx hM] at hpol
  have hon : (∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
        cosTransform (fun w => g w + h w) u.val.im ^ 2)
      - (∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
        cosTransform (fun w => g w - h w) u.val.im ^ 2)
      = 4 * ∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
          (cosTransform g u.val.im * cosTransform h u.val.im) := by
    rw [← (onLine_summable hP).tsum_sub (onLine_summable hM), ← tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [cosTransform_add hg hh, cosTransform_sub_fun hg hh]
    ring
  have hoff : (∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else
        (xiDivisor u.val : ℝ) * (coshPart (fun w => g w + h w) u.val ^ 2 - sinhPart (fun w => g w + h w) u.val ^ 2))
      - (∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else
        (xiDivisor u.val : ℝ) * (coshPart (fun w => g w - h w) u.val ^ 2 - sinhPart (fun w => g w - h w) u.val ^ 2))
      = 4 * ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else
          (xiDivisor u.val : ℝ) * (coshPart g u.val * coshPart h u.val - sinhPart g u.val * sinhPart h u.val) := by
    rw [← hsP.tsum_sub hsM, ← tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [coshPart_add_fun hg hh, coshPart_sub_fun hg hh, sinhPart_add_fun hg hh, sinhPart_sub_fun hg hh]
    split_ifs
    · ring
    · ring
  linarith [hpol, hon, hoff]

/-! ### The decay of a window's transform, uniform in the strip -/

/-- The transform `∫ f(t) e^{zt} dt` at a complex `z`. -/
noncomputable def cTransform (f : ℝ → ℝ) (z : ℂ) : ℂ := ∫ t : ℝ, (f t : ℂ) * Complex.exp (z * (t : ℂ))

/-- A function vanishing outside `[−a, a]` has derivative vanishing outside `[−a, a]`. -/
theorem deriv_zero_of_support {f : ℝ → ℝ} {a : ℝ} (h : ∀ t, a < |t| → f t = 0) :
    ∀ t, a < |t| → deriv f t = 0 := by
  intro t ht
  have hopen : IsOpen {s : ℝ | a < |s|} := isOpen_lt continuous_const continuous_abs
  have hev : f =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs => h s hs
  rw [hev.deriv_eq]
  simp

/-- For a continuous `f` vanishing outside `[−a, a]` and `|Re z| ≤ ½`: `‖∫ f(t) e^{zt} dt‖ ≤ e^{a/2} ∫ |f|`. -/
theorem norm_cTransform_le {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ}
    (hsupp : ∀ t, a < |t| → f t = 0) {z : ℂ} (hz : |z.re| ≤ 1 / 2) :
    ‖cTransform f z‖ ≤ Real.exp (a / 2) * ∫ t, |f t| := by
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-a) a)) fun t ht => hsupp t ?_
    by_contra hle
    exact ht ⟨by linarith [neg_abs_le t, not_lt.mp hle], by linarith [le_abs_self t, not_lt.mp hle]⟩
  have hint : Integrable fun t => |f t| := (hf.abs.integrable_of_hasCompactSupport hcs.abs)
  have hpt : ∀ t : ℝ, ‖(f t : ℂ) * Complex.exp (z * (t : ℂ))‖ ≤ Real.exp (a / 2) * |f t| := by
    intro t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (z * (t : ℂ)).re = z.re * t := by simp [Complex.mul_re]
    rw [hre, mul_comm]
    by_cases ht : a < |t|
    · rw [hsupp t ht]; simp
    · have h1 : z.re * t ≤ a / 2 := by
        have h2 : z.re * t ≤ |z.re| * |t| := by
          calc z.re * t ≤ |z.re * t| := le_abs_self _
            _ = |z.re| * |t| := abs_mul _ _
        have h3 : |z.re| * |t| ≤ 1 / 2 * a :=
          mul_le_mul hz (not_lt.mp ht) (abs_nonneg _) (by norm_num)
        linarith
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (abs_nonneg _)
  unfold cTransform
  calc ‖∫ t : ℝ, (f t : ℂ) * Complex.exp (z * (t : ℂ))‖
      ≤ ∫ t : ℝ, ‖(f t : ℂ) * Complex.exp (z * (t : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, Real.exp (a / 2) * |f t| :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _) (hint.const_mul _)
          (Filter.Eventually.of_forall hpt)
    _ = Real.exp (a / 2) * ∫ t, |f t| := integral_const_mul _ _

/-- One integration by parts: for a differentiable `u` with continuous derivative and compact support, and `z ≠ 0`,
`∫ u(t) e^{zt} dt = −(1/z) ∫ u′(t) e^{zt} dt`. -/
theorem cTransform_eq_deriv {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu' : Continuous (deriv u))
    (hc : HasCompactSupport u) {z : ℂ} (hz : z ≠ 0) :
    cTransform u z = -(1 / z) * cTransform (deriv u) z := by
  set U : ℝ → ℂ := fun t => (u t : ℂ) with hU
  set U' : ℝ → ℂ := fun t => ((deriv u t : ℝ) : ℂ) with hU'
  set V : ℝ → ℂ := fun t => Complex.exp (z * (t : ℂ)) / z with hV
  set V' : ℝ → ℂ := fun t => Complex.exp (z * (t : ℂ)) with hV'
  have hUd : ∀ t, HasDerivAt U (U' t) t := fun t => (hu t).hasDerivAt.ofReal_comp
  have hVd : ∀ t, HasDerivAt V (V' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
    have h2 := (h1.cexp).div_const z
    refine h2.congr_deriv ?_
    field_simp
    rfl
  have hUc : Continuous U := Complex.continuous_ofReal.comp hu.continuous
  have hU'c : Continuous U' := Complex.continuous_ofReal.comp hu'
  have hV'c : Continuous V' := by fun_prop
  have hVc : Continuous V := hV'c.div_const z
  have hcU : HasCompactSupport U := hc.comp_left Complex.ofReal_zero
  have hcU' : HasCompactSupport U' := hc.deriv.comp_left Complex.ofReal_zero
  have i1 : Integrable (U * V') := (hUc.mul hV'c).integrable_of_hasCompactSupport hcU.mul_right
  have i2 : Integrable (U' * V) := (hU'c.mul hVc).integrable_of_hasCompactSupport hcU'.mul_right
  have i3 : Integrable (U * V) := (hUc.mul hVc).integrable_of_hasCompactSupport hcU.mul_right
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ => hUd t) (fun t _ => hVd t) i1 i2 i3
  have e : (∫ t : ℝ, U' t * V t) = (1 / z) * ∫ t : ℝ, U' t * V' t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [hV, hV']
    ring
  unfold cTransform
  calc (∫ t : ℝ, (u t : ℂ) * Complex.exp (z * (t : ℂ))) = ∫ t : ℝ, U t * V' t := rfl
    _ = -∫ t : ℝ, U' t * V t := h
    _ = -(1 / z) * ∫ t : ℝ, ((deriv u t : ℝ) : ℂ) * Complex.exp (z * (t : ℂ)) := by rw [e]; ring

/-- Two integrations by parts: for a window `g` and `z ≠ 0`, `∫ g(t) e^{zt} dt = (1/z²) ∫ g″(t) e^{zt} dt`. -/
theorem cTransform_eq_deriv2 {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) {z : ℂ} (hz : z ≠ 0) :
    cTransform g z = (1 / z ^ 2) * cTransform (deriv (deriv g)) z := by
  have hc : HasCompactSupport g := RH.Thesis.CC.window_hasCompactSupport hg
  have h1 := contDiff_infty_iff_deriv.mp hg.smooth
  have h2 := contDiff_infty_iff_deriv.mp h1.2
  rw [cTransform_eq_deriv h1.1 h1.2.continuous hc hz, cTransform_eq_deriv h2.1 h2.2.continuous hc.deriv hz]
  field_simp

/-- **The decay of a window's transform at the zeros.** For a window `g` of level `x` there is `K` with
`|A_g(ρ)² − B_g(ρ)²| ≤ K/‖ρ‖²` at every zero `ρ` of `ξ`. On the route: uniform in the strip, which the sealed decay of
the cosine transform on the line is not. -/
theorem parts_decay {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∃ K : ℝ, ∀ u : XiZeros, |coshPart g u.val ^ 2 - sinhPart g u.val ^ 2| ≤ K / ‖u.val‖ ^ 2 := by
  set a : ℝ := Real.log x / 2 with ha
  have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg (Real.log_nonneg hx.le) (by norm_num)
  set C0 : ℝ := Real.exp (a / 2) * ∫ t, |g t| with hC0
  set C2 : ℝ := Real.exp (a / 2) * ∫ t, |deriv (deriv g) t| with hC2
  have hC0n : 0 ≤ C0 := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun t => abs_nonneg _)
  have hC2n : 0 ≤ C2 := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun t => abs_nonneg _)
  have hd1 := contDiff_infty_iff_deriv.mp hg.smooth
  have hd2 := contDiff_infty_iff_deriv.mp hd1.2
  have hs2 : ∀ t, a < |t| → deriv (deriv g) t = 0 :=
    deriv_zero_of_support (deriv_zero_of_support hg.support)
  refine ⟨2 * C0 ^ 2 + 2 * C0 * C2, fun u => ?_⟩
  set ρ : ℂ := u.val with hρ
  obtain ⟨_, hre0, hre1⟩ := (xi_zero_iff ρ).mp u.property
  set z : ℂ := ρ - 1 / 2 with hzdef
  have hzre : z.re = ρ.re - 1 / 2 := by simp [hzdef]
  have hzim : z.im = ρ.im := by simp [hzdef]
  have hzabs : |z.re| ≤ 1 / 2 := by rw [hzre, abs_le]; constructor <;> linarith
  set T : ℂ := cTransform g z with hT
  have hA : T.re = coshPart g ρ := mellinWindow_re hg ρ
  have hB : T.im = sinhPart g ρ := mellinWindow_im hg ρ
  have hnorm : ‖T‖ ^ 2 = coshPart g ρ ^ 2 + sinhPart g ρ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hA, hB]; ring
  have hT0 : ‖T‖ ≤ C0 := norm_cTransform_le hg.smooth.continuous hg.support hzabs
  have hρn : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hρpos : 0 < ‖ρ‖ ^ 2 := by rw [hρn]; nlinarith [sq_nonneg ρ.im]
  have hle : |coshPart g ρ ^ 2 - sinhPart g ρ ^ 2| ≤ ‖T‖ ^ 2 := by
    rw [hnorm, abs_le]; constructor <;> nlinarith [sq_nonneg (coshPart g ρ), sq_nonneg (sinhPart g ρ)]
  refine hle.trans ?_
  rw [le_div_iff₀ hρpos]
  by_cases hbig : ‖ρ‖ ^ 2 ≤ 2
  · have h1 : ‖T‖ ^ 2 ≤ C0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hT0 2
    nlinarith [mul_nonneg hC0n hC2n, sq_nonneg C0, sq_nonneg ‖T‖]
  · have hbig' : 2 < ‖ρ‖ ^ 2 := not_le.mp hbig
    have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hzlow : ‖ρ‖ ^ 2 / 2 ≤ ‖z‖ ^ 2 := by
      rw [hzn, hzim, hρn]; nlinarith [sq_nonneg z.re]
    have hzpos : 0 < ‖z‖ ^ 2 := by linarith
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0] at hzpos; simp at hzpos
    have hT2 : ‖T‖ * ‖z‖ ^ 2 ≤ C2 := by
      rw [hT, cTransform_eq_deriv2 hg hz0, norm_mul, norm_div, norm_one, norm_pow]
      have h3 : ‖cTransform (deriv (deriv g)) z‖ ≤ C2 :=
        norm_cTransform_le hd2.2.continuous hs2 hzabs
      rw [one_div, mul_comm, ← mul_assoc, mul_inv_cancel₀ hzpos.ne', one_mul]
      exact h3
    have h4 : ‖T‖ * ‖ρ‖ ^ 2 ≤ 2 * C2 := by nlinarith [norm_nonneg T]
    nlinarith [norm_nonneg T, mul_nonneg hC0n hC2n, sq_nonneg C0, mul_le_mul hT0 h4 (by positivity) hC0n]

/-- The off-line part of the explicit formula converges for every window. -/
theorem offLineSummable_window {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : OffLineSummable g := by
  obtain ⟨K, hK⟩ := parts_decay hx hg
  exact offLineSummable_of_bound K hK

/-- **The explicit formula on windows, polarised.** For windows `g`, `h` of level `x`,
`B_x(g, h) = Σ_{ρ on the line} m_ρ ĝ(γ) ĥ(γ) + Σ_{ρ off the line} m_ρ (A_g(ρ) A_h(ρ) − B_g(ρ) B_h(ρ))`, with `B_x` the
sealed `weilBilin`. On the route: the zero side of the pairing of two windows, with no hypothesis beyond the windows;
the nullity of the kernel of `ξ` is read from it. -/
theorem weilBilin_eq_zeroSide {x : ℝ} (hx : 1 < x) {g h : ℝ → ℝ} (hg : IsWindow x g) (hh : IsWindow x h) :
    weilBilin x g h =
      (∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
          (cosTransform g u.val.im * cosTransform h u.val.im))
        + ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else
            (xiDivisor u.val : ℝ) * (coshPart g u.val * coshPart h u.val - sinhPart g u.val * sinhPart h u.val) :=
  weilBilin_eq_zeroSide_of_summable hx hg hh (offLineSummable_window hx (isWindow_add hg hh))
    (offLineSummable_window hx (isWindow_sub_fun hg hh))

/-- The same for the polarised form of `Def_RH_Connections_NullWindow`. -/
theorem weilB_eq_zeroSide {x : ℝ} (hx : 1 < x) {g h : ℝ → ℝ} (hg : IsWindow x g) (hh : IsWindow x h) :
    weilB x g h =
      (∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
          (cosTransform g u.val.im * cosTransform h u.val.im))
        + ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else
            (xiDivisor u.val : ℝ) * (coshPart g u.val * coshPart h u.val - sinhPart g u.val * sinhPart h u.val) := by
  rw [weilB_eq_weilBilin hg.even hh.even x]
  exact weilBilin_eq_zeroSide hx hg hh

end RH.Connections.NullWindow

#print axioms RH.Connections.NullWindow.weilForm_eq_zeroSide
#print axioms RH.Connections.NullWindow.isWindow_sub_fun
#print axioms RH.Connections.NullWindow.cosTransform_sub_fun
#print axioms RH.Connections.NullWindow.coshPart_add_fun
#print axioms RH.Connections.NullWindow.coshPart_sub_fun
#print axioms RH.Connections.NullWindow.sinhPart_add_fun
#print axioms RH.Connections.NullWindow.sinhPart_sub_fun
#print axioms RH.Connections.NullWindow.weilForm_polar
#print axioms RH.Connections.NullWindow.weilB_eq_weilBilin
#print axioms RH.Connections.NullWindow.onLine_summable
#print axioms RH.Connections.NullWindow.offLineSummable_of_bound
#print axioms RH.Connections.NullWindow.weilBilin_eq_zeroSide_of_summable
#print axioms RH.Connections.NullWindow.deriv_zero_of_support
#print axioms RH.Connections.NullWindow.norm_cTransform_le
#print axioms RH.Connections.NullWindow.cTransform_eq_deriv
#print axioms RH.Connections.NullWindow.cTransform_eq_deriv2
#print axioms RH.Connections.NullWindow.parts_decay
#print axioms RH.Connections.NullWindow.offLineSummable_window
#print axioms RH.Connections.NullWindow.weilBilin_eq_zeroSide
#print axioms RH.Connections.NullWindow.weilB_eq_zeroSide
