/-
`RH.GroundExists` — ground states of the level forms exist (the input `hgs` of the null-window doors
`riemannHypothesis_of_cut_overlap`, `_kernel_overlap`, `_nearNull_overlap`). The bottom of the form at level `x`
over unit windows is a lower bound (`lowerAt_bottom`); a minimizing sequence of unit windows converging to `θ`
makes `θ` a ground state at the bottom, by the variational inequality (`variational_sq`) and the continuity of
`B_x(·, h)` for a fixed window `h`; what remains is that a minimizing sequence has a convergent subsequence.
-/
import Vendor.Whole.Nov17.LocalisedLimit
import Vendor.Whole.Nov17.ZeroSidePolar
import Vendor.Whole.Nov17.KernelLimit
import Vendor.Whole.Nov16.KValues
import Vendor.Whole.Nov03.FillM3M7
import Theorems.Thm_RH_QiChain_abs_autocorr_le
import Theorems.Thm_RH_Thesis_Base_plancherel_window
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_RiemannRochAttack_weilForm_smul
import Theorems.Thm_RH_ConnectWeil_weilForm_eq_weilBilin
import Theorems.Thm_RH_ZQSwitch_OneWindow_exists_window_pole_pos
import Vendor.Whole.Nov17.CutOverlap
import Theorems.Thm_RH_Bet_archKernel_ge_log
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis

open MeasureTheory Set Filter Topology RH.Thesis RH.Connections.NullWindow
open scoped ArithmeticFunction

namespace RH.GroundExists

/-! ### Windows -/

/-- A window has compact support. -/
theorem window_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall 0 (Real.log x / 2)) fun w hw => hg.support w (by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hw)

/-- A window is integrable. -/
theorem window_integrable {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Integrable g :=
  hg.smooth.continuous.integrable_of_hasCompactSupport (window_hasCompactSupport hg)

/-- The product of two windows is integrable. -/
theorem window_integrable_mul {x y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow x g) (hh : IsWindow y h) :
    Integrable (fun w => g w * h w) :=
  (hg.smooth.continuous.mul hh.smooth.continuous).integrable_of_hasCompactSupport
    ((window_hasCompactSupport hg).mul_right)

/-- `g + t h` is a window of level `x` when `g` and `h` are. -/
theorem window_add_smul {x : ℝ} {g h : ℝ → ℝ} (hg : IsWindow x g) (hh : IsWindow x h) (t : ℝ) :
    IsWindow x (fun w => g w + t * h w) :=
  ⟨hg.smooth.add (contDiff_const.mul hh.smooth), fun w => by rw [hg.even, hh.even],
    fun w hw => by rw [hg.support w hw, hh.support w hw]; ring⟩

/-- `c g` is a window of level `x` when `g` is. -/
theorem window_smul {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (c : ℝ) : IsWindow x (fun w => c * g w) :=
  ⟨contDiff_const.mul hg.smooth, fun w => by rw [hg.even], fun w hw => by rw [hg.support w hw, mul_zero]⟩

/-! ### The bottom of the form at a level -/

/-- The crude lower bound at level `x`: `k(0) − 2 Σ_{n ≤ x} Λ(n) n^{−1/2}`. -/
noncomputable def crudeBottom (x : ℝ) : ℝ :=
  archKernel 0 - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)

/-- `k(0) − 2 Σ_{n ≤ x} Λ(n) n^{−1/2}` bounds the form at level `x` below: `k ≥ k(0)` on `(0, ∞)` and Plancherel give
the archimedean part at least `k(0) ∫ g²`, the pole part is a square, and `|A_g| ≤ ∫ g²`. On the null-window route:
the bottom of each level's form is finite. -/
theorem lowerAt_crude (x : ℝ) : LowerAt x (crudeBottom x) := by
  intro g hg
  have hpl := RH.Thesis.Base.plancherel_window hg
  have hI : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi 0) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hg).integrableOn
  have hmono : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel 0 ≤
      ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ :=
    setIntegral_mono_on (hI.mul_const _) (RH.Bet.integrableOn_sq_arch hg) measurableSet_Ioi
      fun τ hτ => mul_le_mul_of_nonneg_left (RH.OddThree.archKernel_mono' le_rfl (le_of_lt hτ)) (sq_nonneg _)
  rw [integral_mul_const, hpl] at hmono
  have harch : archKernel 0 * ∫ w, g w ^ 2 ≤
      (1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
    calc archKernel 0 * ∫ w, g w ^ 2 = (1 / Real.pi) * (Real.pi * (∫ w, g w ^ 2) * archKernel 0) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)
  have hprime : primeComb x g ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)) * ∫ w, g w ^ 2 := by
    unfold primeComb
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    have hc : 0 ≤ Λ n / Real.sqrt (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (RH.QiChain.abs_autocorr_le hg _)) hc
  unfold weilForm crudeBottom
  nlinarith [sq_nonneg (poleMoment g)]

/-- The bottom of the form at level `x`: the infimum of `W_x(g)` over windows `g` of level `x` with `∫ g² = 1`. -/
noncomputable def bottom (x : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ g : ℝ → ℝ, IsWindow x g ∧ ∫ w, g w ^ 2 = 1 ∧ r = weilForm x g}

/-- The values of the form on unit windows of level `x` are bounded below (by `crudeBottom x`). -/
theorem bddBelow_values (x : ℝ) :
    BddBelow {r : ℝ | ∃ g : ℝ → ℝ, IsWindow x g ∧ ∫ w, g w ^ 2 = 1 ∧ r = weilForm x g} :=
  ⟨crudeBottom x, by
    rintro r ⟨g, hg, h1, rfl⟩
    simpa [h1] using lowerAt_crude x g hg⟩

/-- The bottom bounds the form below at level `x`: `bottom x · ∫ g² ≤ W_x(g)` for every window `g` of level `x`. On the
null-window route: the `LowerAt` part of a ground state, at the bottom. -/
theorem lowerAt_bottom (x : ℝ) : LowerAt x (bottom x) := by
  intro g hg
  set c := ∫ w, g w ^ 2 with hc
  have hc0 : 0 ≤ c := integral_nonneg fun w => sq_nonneg _
  rcases hc0.eq_or_lt with h0 | hpos
  · have h := lowerAt_crude x g hg
    rw [← hc, ← h0, mul_zero] at h
    rw [← h0, mul_zero]
    exact h
  set s := 1 / Real.sqrt c
  have hs2 : s ^ 2 = 1 / c := by
    rw [div_pow, Real.sq_sqrt hpos.le, one_pow]
  have hunit : ∫ w, (s * g w) ^ 2 = 1 := by
    simp_rw [mul_pow]
    rw [integral_const_mul, ← hc, hs2, one_div_mul_cancel hpos.ne']
  have hle : bottom x ≤ weilForm x (fun w => s * g w) :=
    csInf_le (bddBelow_values x) ⟨_, window_smul hg s, hunit, rfl⟩
  rw [RH.RiemannRochAttack.weilForm_smul, hs2] at hle
  calc bottom x * c ≤ (1 / c * weilForm x g) * c := mul_le_mul_of_nonneg_right hle hpos.le
    _ = weilForm x g := by field_simp

/-! ### The variational inequality -/

/-- If `a + 2bt + ct² ≥ 0` for every real `t`, then `b² ≤ ac`. -/
theorem sq_le_of_quadratic {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2) : b ^ 2 ≤ a * c := by
  have hd := discrim_le_zero (a := c) (b := 2 * b) (c := a) fun t => by
    have := h t; nlinarith [this]
  unfold discrim at hd
  nlinarith [hd]

/-- **The variational inequality.** For a lower bound `m` at level `x`, a unit window `g` and a window `h` of level `x`:
`(B_x(g, h) − m ∫ g h)² ≤ (W_x(g) − m)(W_x(h) − m ∫ h²)`. On the null-window route: along a minimizing sequence the left
side tends to 0, which is the weak eigen-equation in the limit. -/
theorem variational_sq {x m : ℝ} (hm : LowerAt x m) {g h : ℝ → ℝ} (hg : IsWindow x g) (hg1 : ∫ w, g w ^ 2 = 1)
    (hh : IsWindow x h) :
    (RH.ConnectWeil.weilBilin x g h - m * ∫ w, g w * h w) ^ 2 ≤
      (weilForm x g - m) * (weilForm x h - m * ∫ w, h w ^ 2) := by
  have hgg := window_integrable_mul hg hg
  have hgh := window_integrable_mul hg hh
  have hhh := window_integrable_mul hh hh
  refine sq_le_of_quadratic fun t => ?_
  have hW := hm _ (window_add_smul hg hh t)
  have hlin := RH.Plans.FillM3M7.weilForm_lin2 hg hh x 1 t
  simp only [one_mul] at hlin
  rw [hlin, ← RH.ConnectWeil.weilForm_eq_weilBilin, ← RH.ConnectWeil.weilForm_eq_weilBilin,
    ← RH.Plans.FillM3M7.weilBilin_comm hg hh x] at hW
  have hsq : ∫ w, (g w + t * h w) ^ 2 =
      (∫ w, g w ^ 2) + 2 * t * (∫ w, g w * h w) + t ^ 2 * (∫ w, h w ^ 2) := by
    have e : ∀ w, (g w + t * h w) ^ 2 = g w * g w + (2 * t * (g w * h w) + t ^ 2 * (h w * h w)) :=
      fun w => by ring
    simp_rw [e]
    rw [integral_add hgg (show Integrable (fun w => 2 * t * (g w * h w) + t ^ 2 * (h w * h w)) from
        (hgh.const_mul (2 * t)).add (hhh.const_mul (t ^ 2))),
      integral_add (hgh.const_mul (2 * t)) (hhh.const_mul (t ^ 2)), integral_const_mul, integral_const_mul]
    simp only [sq]
    ring
  rw [hsq, hg1] at hW
  nlinarith [hW]

/-! ### Continuity of the pairing with a fixed window -/

/-- An `L²` function vanishing outside `[−a, a]` is integrable. -/
theorem integrable_of_memLp_support {a : ℝ} {θ : ℝ → ℝ} (h2 : MemLp θ 2 volume)
    (hs : ∀ w, a < |w| → θ w = 0) : Integrable θ := by
  have hon : IntegrableOn θ (Icc (-a) a) := (h2.restrict (Icc (-a) a)).integrable one_le_two
  refine hon.integrable_of_forall_notMem_eq_zero fun w hw => hs w ?_
  simp only [mem_Icc, not_and_or, not_le] at hw
  rcases hw with h | h
  · exact lt_abs.mpr (Or.inr (by linarith))
  · exact lt_abs.mpr (Or.inl h)

/-- Pairing with a bounded measurable function is continuous for `L¹` convergence. -/
theorem tendsto_integral_mul {f : ℕ → ℝ → ℝ} {F φ : ℝ → ℝ} {M : ℝ} (hf : ∀ j, Integrable (f j))
    (hF : Integrable F) (hφm : AEStronglyMeasurable φ) (hφ : ∀ w, |φ w| ≤ M)
    (hL1 : Tendsto (fun j => ∫ w, |f j w - F w|) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ w, f j w * φ w) atTop (𝓝 (∫ w, F w * φ w)) := by
  have hb : ∀ᵐ w ∂volume, ‖φ w‖ ≤ M := Eventually.of_forall fun w => by simpa using hφ w
  have hint : ∀ j, Integrable (fun w => f j w * φ w) := fun j => (hf j).mul_bdd hφm hb
  have hintF : Integrable (fun w => F w * φ w) := hF.mul_bdd hφm hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) (by simpa using hL1.const_mul M)
  rw [← integral_sub (hint j) hintF, Real.norm_eq_abs]
  calc |∫ w, (f j w * φ w - F w * φ w)| ≤ ∫ w, |f j w * φ w - F w * φ w| := abs_integral_le_integral_abs
    _ ≤ ∫ w, M * |f j w - F w| := by
        refine integral_mono ((hint j).sub hintF).abs (((hf j).sub hF).abs.const_mul M) fun w => ?_
        rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hφ w) (abs_nonneg _)
    _ = M * ∫ w, |f j w - F w| := integral_const_mul _ _

/-- `|ĝ(τ) − F̂(τ)| ≤ ∫ |g − F|` for integrable `g`, `F`. -/
theorem abs_cosTransform_sub_le {g F : ℝ → ℝ} (hg : Integrable g) (hF : Integrable F) (τ : ℝ) :
    |cosTransform g τ - cosTransform F τ| ≤ ∫ w, |g w - F w| := by
  have hc : ∀ f : ℝ → ℝ, Integrable f → Integrable (fun w => f w * Real.cos (τ * w)) := fun f hf =>
    hf.mul_bdd (by fun_prop) (Eventually.of_forall fun w => by simpa using Real.abs_cos_le_one (τ * w))
  unfold cosTransform
  rw [← integral_sub (hc g hg) (hc F hF)]
  calc |∫ w, (g w * Real.cos (τ * w) - F w * Real.cos (τ * w))|
      ≤ ∫ w, |g w * Real.cos (τ * w) - F w * Real.cos (τ * w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, |g w - F w| := by
        refine integral_mono ((hc g hg).sub (hc F hF)).abs (hg.sub hF).abs fun w => ?_
        rw [← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- `|ĝ(τ)| ≤ ∫ |g|` for integrable `g`. -/
theorem abs_cosTransform_le {g : ℝ → ℝ} (hg : Integrable g) (τ : ℝ) : |cosTransform g τ| ≤ ∫ w, |g w| := by
  have h := abs_cosTransform_sub_le hg (integrable_zero ℝ ℝ volume) τ
  have h0 : cosTransform (0 : ℝ → ℝ) τ = 0 := by simp [cosTransform]
  simpa [h0] using h

/-- The transform of an integrable function is continuous. -/
theorem continuous_cosTransform {g : ℝ → ℝ} (hg : Integrable g) : Continuous (cosTransform g) :=
  continuous_of_dominated (bound := fun w => |g w|)
    (fun τ => (hg.aestronglyMeasurable.mul (by fun_prop : Continuous fun w => Real.cos (τ * w)).aestronglyMeasurable))
    (fun τ => Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    hg.abs (Eventually.of_forall fun w => by fun_prop)

/-- For a window `h`, `ĝ ĥ k` is integrable on `(0, ∞)` for every integrable `g`. On the null-window route: the
integrability part of a ground state's eigen-equation. -/
theorem integrableOn_arch_pair {y : ℝ} {g h : ℝ → ℝ} (hg : Integrable g) (hh : IsWindow y h) :
    IntegrableOn (fun τ => cosTransform g τ * cosTransform h τ * archKernel τ) (Ioi 0) := by
  have hk := window_cos_arch_integrable hh
  have := hk.bdd_mul (c := ∫ w, |g w|) (continuous_cosTransform hg).aestronglyMeasurable
    (Eventually.of_forall fun τ => by simpa using abs_cosTransform_le hg τ)
  show Integrable _ _
  simpa only [mul_assoc] using this

/-- The archimedean pairing with a fixed window is continuous for `L¹` convergence. -/
theorem tendsto_arch_pair {y : ℝ} {f : ℕ → ℝ → ℝ} {F h : ℝ → ℝ} (hf : ∀ j, Integrable (f j)) (hF : Integrable F)
    (hh : IsWindow y h) (hL1 : Tendsto (fun j => ∫ w, |f j w - F w|) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ τ in Ioi (0 : ℝ), cosTransform (f j) τ * cosTransform h τ * archKernel τ) atTop
      (𝓝 (∫ τ in Ioi (0 : ℝ), cosTransform F τ * cosTransform h τ * archKernel τ)) := by
  have hk := window_cos_arch_integrable hh
  set C := ∫ τ in Ioi (0 : ℝ), |cosTransform h τ * archKernel τ|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) (by simpa using hL1.mul_const C)
  rw [← integral_sub (integrableOn_arch_pair (hf j) hh) (integrableOn_arch_pair hF hh), Real.norm_eq_abs]
  calc |∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ * cosTransform h τ * archKernel τ -
          cosTransform F τ * cosTransform h τ * archKernel τ)|
      ≤ ∫ τ in Ioi (0 : ℝ), |cosTransform (f j) τ * cosTransform h τ * archKernel τ -
          cosTransform F τ * cosTransform h τ * archKernel τ| := abs_integral_le_integral_abs
    _ ≤ ∫ τ in Ioi (0 : ℝ), (∫ w, |f j w - F w|) * |cosTransform h τ * archKernel τ| := by
        refine setIntegral_mono_on ((integrableOn_arch_pair (hf j) hh).sub (integrableOn_arch_pair hF hh)).abs
          (hk.abs.const_mul _) measurableSet_Ioi fun τ _ => ?_
        rw [show cosTransform (f j) τ * cosTransform h τ * archKernel τ - cosTransform F τ * cosTransform h τ *
            archKernel τ = (cosTransform (f j) τ - cosTransform F τ) * (cosTransform h τ * archKernel τ) by ring,
          abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_cosTransform_sub_le (hf j) hF τ) (abs_nonneg _)
    _ = (∫ w, |f j w - F w|) * C := integral_const_mul _ _

/-- The cross-correlation with a fixed window at a fixed shift is continuous for `L¹` convergence. -/
theorem tendsto_crossAutocorr {y : ℝ} {f : ℕ → ℝ → ℝ} {F h : ℝ → ℝ} (hf : ∀ j, Integrable (f j))
    (hF : Integrable F) (hh : IsWindow y h) (u : ℝ) (hL1 : Tendsto (fun j => ∫ w, |f j w - F w|) atTop (𝓝 0)) :
    Tendsto (fun j => RH.ConnectWeil.crossAutocorr (f j) h u) atTop (𝓝 (RH.ConnectWeil.crossAutocorr F h u)) := by
  obtain ⟨M, hM⟩ := (hh.smooth.continuous.comp (continuous_add_const u)).bounded_above_of_compact_support
    ((window_hasCompactSupport hh).comp_homeomorph (Homeomorph.addRight u))
  exact tendsto_integral_mul hf hF (hh.smooth.continuous.comp (continuous_add_const u)).aestronglyMeasurable
    (fun w => by simpa using hM w) hL1

/-- The pole moment is continuous for `L¹` convergence of functions vanishing outside `[−a, a]`. -/
theorem tendsto_poleMoment {a : ℝ} {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hf : ∀ j, Integrable (f j))
    (hF : Integrable F) (hfs : ∀ j w, a < |w| → f j w = 0) (hFs : ∀ w, a < |w| → F w = 0)
    (hL1 : Tendsto (fun j => ∫ w, |f j w - F w|) atTop (𝓝 0)) :
    Tendsto (fun j => poleMoment (f j)) atTop (𝓝 (poleMoment F)) := by
  set φ : ℝ → ℝ := fun w => Real.exp (-(max (-a) (min a w)) / 2)
  have hφc : Continuous φ := by fun_prop
  have hφb : ∀ w, |φ w| ≤ Real.exp (a / 2) := fun w => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [le_max_left (-a) (min a w)])
  have e : ∀ g : ℝ → ℝ, (∀ w, a < |w| → g w = 0) → poleMoment g = ∫ w, g w * φ w := fun g hg => by
    unfold poleMoment
    congr 1
    funext w
    by_cases hw : a < |w|
    · simp [hg w hw]
    · push Not at hw
      have h1 : min a w = w := min_eq_right (abs_le.mp hw).2
      have h2 : max (-a) w = w := max_eq_right (abs_le.mp hw).1
      simp only [φ, h1, h2]
  rw [e F hFs]
  simp_rw [fun j => e (f j) (hfs j)]
  exact tendsto_integral_mul hf hF hφc.aestronglyMeasurable hφb hL1

/-- **`B_x(·, h)` is continuous for `L¹` convergence** of functions vanishing outside the window of level `x`, for a
fixed window `h`. On the null-window route: the pairing of a minimizing sequence with a window converges to the
pairing of its limit. -/
theorem tendsto_weilB {x y : ℝ} {f : ℕ → ℝ → ℝ} {F h : ℝ → ℝ} (hf : ∀ j, Integrable (f j))
    (hF : Integrable F) (hfs : ∀ j w, Real.log x / 2 < |w| → f j w = 0)
    (hFs : ∀ w, Real.log x / 2 < |w| → F w = 0) (hh : IsWindow y h)
    (hL1 : Tendsto (fun j => ∫ w, |f j w - F w|) atTop (𝓝 0)) :
    Tendsto (fun j => weilB x (f j) h) atTop (𝓝 (weilB x F h)) := by
  unfold weilB
  refine ((((tendsto_poleMoment hf hF hfs hFs hL1).const_mul 2).mul_const _).add
    ((tendsto_arch_pair hf hF hh hL1).const_mul _)).sub (tendsto_finsetSum _ fun n _ => ?_)
  simp_rw [fun g t => RH.Connections.NullWindow.crossAutocorr_swap g h t]
  exact ((tendsto_crossAutocorr hf hF hh _ hL1).add (tendsto_crossAutocorr hf hF hh _ hL1)).const_mul _

/-! ### Ground states from a convergent minimizing sequence -/

/-- **A convergent minimizing sequence gives a ground state.** Let `g j` be unit windows of level `x` with
`W_x(g j) → bottom x`, converging in `L¹` to an even `θ ∈ L²` vanishing outside the window with `∫ θ² = 1`. Then `θ` is a
ground state at level `x` with bottom `bottom x`. On the null-window route: the input `hgs` of
`riemannHypothesis_of_cut_overlap` and the overlap doors, from the convergence of a minimizing sequence. -/
theorem groundState_of_tendsto {x : ℝ} (g : ℕ → ℝ → ℝ) (hg : ∀ j, IsWindow x (g j))
    (hg1 : ∀ j, ∫ w, g j w ^ 2 = 1) (hW : Tendsto (fun j => weilForm x (g j)) atTop (𝓝 (bottom x)))
    (θ : ℝ → ℝ) (hθ2 : MemLp θ 2 volume) (hθe : ∀ w, θ (-w) = θ w)
    (hθs : ∀ w, Real.log x / 2 < |w| → θ w = 0) (hθ1 : ∫ w, θ w ^ 2 = 1)
    (hL1 : Tendsto (fun j => ∫ w, |g j w - θ w|) atTop (𝓝 0)) : IsGroundState x (bottom x) θ := by
  have hθi := integrable_of_memLp_support hθ2 hθs
  have hgi : ∀ j, Integrable (g j) := fun j => window_integrable (hg j)
  refine ⟨lowerAt_bottom x, hθ2, hθe, hθs, hθ1, fun h hh => ⟨integrableOn_arch_pair hθi hh, ?_⟩⟩
  set m := bottom x
  set F : ℕ → ℝ := fun j => RH.ConnectWeil.weilBilin x (g j) h - m * ∫ w, g j w * h w with hFdef
  have hF0 : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun j => F j ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun j => sq_nonneg _) (fun j => variational_sq (lowerAt_bottom x) (hg j) (hg1 j) hh) ?_
      have h1 : Tendsto (fun j => weilForm x (g j) - m) atTop (𝓝 0) := by simpa using hW.sub_const m
      simpa using h1.mul_const (weilForm x h - m * ∫ w, h w ^ 2)
    have h2 := hsq.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    exact (tendsto_zero_iff_abs_tendsto_zero F).mpr h2
  obtain ⟨M, hM⟩ := hh.smooth.continuous.bounded_above_of_compact_support (window_hasCompactSupport hh)
  have hFlim : Tendsto F atTop (𝓝 (weilB x θ h - m * ∫ w, θ w * h w)) := by
    have e : ∀ j, RH.ConnectWeil.weilBilin x (g j) h = weilB x (g j) h := fun j =>
      (RH.Connections.NullWindow.weilB_eq_weilBilin (hg j).even hh.even x).symm
    simp only [hFdef, e]
    exact (tendsto_weilB hgi hθi (fun j => (hg j).support) hθs hh hL1).sub
      ((tendsto_integral_mul hgi hθi hh.smooth.continuous.aestronglyMeasurable
        (fun w => by simpa using hM w) hL1).const_mul m)
  have := tendsto_nhds_unique hFlim hF0
  linarith

/-! ### Bounds along unit windows: `L¹` from `L²`, Lipschitz transforms, energy and tails -/

/-- `∫ |f| ≤ ε a + (∫ f²)/(2ε)` for `f` vanishing outside `[−a, a]`, `0 ≤ a`, `f²` integrable, `ε > 0`. -/
theorem integral_abs_le_of_support {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) {f : ℝ → ℝ}
    (hf2 : Integrable (fun w => f w ^ 2)) (hfs : ∀ w, a < |w| → f w = 0) :
    ∫ w, |f w| ≤ ε * a + (∫ w, f w ^ 2) / (2 * ε) := by
  have hind : Integrable ((Icc (-a) a).indicator fun _ => ε / 2) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hrhs : Integrable (fun w => (Icc (-a) a).indicator (fun _ => ε / 2) w + f w ^ 2 / (2 * ε)) :=
    hind.add (hf2.div_const _)
  have hle : ∫ w, |f w| ≤ ∫ w, ((Icc (-a) a).indicator (fun _ => ε / 2) w + f w ^ 2 / (2 * ε)) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun w => abs_nonneg _) hrhs
      (Eventually.of_forall fun w => ?_)
    dsimp only
    by_cases hw : a < |w|
    · rw [hfs w hw, abs_zero]
      exact add_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (by positivity)
    · push Not at hw
      have hmem : w ∈ Icc (-a) a := ⟨(abs_le.mp hw).1, (abs_le.mp hw).2⟩
      rw [indicator_of_mem hmem]
      have h1 : 0 ≤ (|f w| - ε) ^ 2 := sq_nonneg _
      rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_abs (f w)]
  rw [integral_add hind (hf2.div_const _), integral_indicator measurableSet_Icc, setIntegral_const,
    integral_div, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hle
  linarith

/-- `|ĝ(τ) − ĝ(σ)| ≤ |τ − σ| · a ∫ |g|` for integrable `g` vanishing outside `[−a, a]`. -/
theorem abs_cosTransform_sub_cosTransform_le {a : ℝ} {g : ℝ → ℝ} (hg : Integrable g)
    (hgs : ∀ w, a < |w| → g w = 0) (τ σ : ℝ) :
    |cosTransform g τ - cosTransform g σ| ≤ |τ - σ| * (a * ∫ w, |g w|) := by
  have hc : ∀ t : ℝ, Integrable (fun w => g w * Real.cos (t * w)) := fun t =>
    hg.mul_bdd (by fun_prop) (Eventually.of_forall fun w => by simpa using Real.abs_cos_le_one (t * w))
  unfold cosTransform
  rw [← integral_sub (hc τ) (hc σ)]
  calc |∫ w, (g w * Real.cos (τ * w) - g w * Real.cos (σ * w))|
      ≤ ∫ w, |g w * Real.cos (τ * w) - g w * Real.cos (σ * w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, |τ - σ| * a * |g w| := by
        refine integral_mono ((hc τ).sub (hc σ)).abs (hg.abs.const_mul _) fun w => ?_
        dsimp only
        by_cases hw : a < |w|
        · rw [hgs w hw]; simp
        · push Not at hw
          rw [← mul_sub, abs_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc |Real.cos (τ * w) - Real.cos (σ * w)| ≤ |τ * w - σ * w| := Real.abs_cos_sub_cos_le _ _
            _ = |τ - σ| * |w| := by rw [← sub_mul, abs_mul]
            _ ≤ |τ - σ| * a := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ = |τ - σ| * (a * ∫ w, |g w|) := by rw [integral_const_mul]; ring

/-- The prime part of a window's form is at most `Σ_{n ≤ x} Λ(n) n^{−1/2} ∫ g²`. -/
theorem primeComb_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    primeComb x g ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)) * ∫ w, g w ^ 2 := by
  unfold primeComb
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  have hc : 0 ≤ Λ n / Real.sqrt (n : ℝ) := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (RH.QiChain.abs_autocorr_le hg _)) hc

/-- The archimedean energy above its value at `0`: `E(g) = ∫₀^∞ ĝ² (k − k(0))`. -/
noncomputable def archEnergy (g : ℝ → ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * (archKernel τ - archKernel 0)

/-- `ĝ² (k − k(0))` is integrable on `(0, ∞)` for a window `g`. -/
theorem integrableOn_energy {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0)) (Ioi 0) := by
  simp_rw [mul_sub]
  exact (RH.Bet.integrableOn_sq_arch hg).sub
    ((RH.Thesis.CC.integrable_cosTransform_sq hg).integrableOn.mul_const _)

/-- On a unit window, `E(g) ≤ π (W_x(g) + 2 Σ_{n ≤ x} Λ(n) n^{−1/2} − k(0))`. On the null-window route: along a
minimizing sequence the energy is bounded. -/
theorem archEnergy_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hg1 : ∫ w, g w ^ 2 = 1) :
    archEnergy g ≤ Real.pi * (weilForm x g + 2 * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)) -
      archKernel 0) := by
  have hpl := RH.Thesis.Base.plancherel_window hg
  have hI : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi 0) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hg).integrableOn
  have hE : archEnergy g = (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) - Real.pi * archKernel 0 := by
    unfold archEnergy
    simp_rw [mul_sub]
    rw [integral_sub (RH.Bet.integrableOn_sq_arch hg) (hI.mul_const _), integral_mul_const, hpl, hg1, mul_one]
  have hp := primeComb_le hg
  rw [hg1, mul_one] at hp
  have hW : weilForm x g = 2 * poleMoment g ^ 2 + (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 *
      archKernel τ) - 2 * primeComb x g := rfl
  have hA : (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) =
      Real.pi * (weilForm x g - 2 * poleMoment g ^ 2 + 2 * primeComb x g) := by
    rw [hW]; field_simp; ring
  rw [hE, hA]
  have hpi := Real.pi_pos
  nlinarith [sq_nonneg (poleMoment g)]

/-- **The tail bound**: for a window `g` and `R ≥ 0` with `k(0) < k(R)`, `∫_R^∞ ĝ² ≤ E(g) / (k(R) − k(0))`. On the
null-window route: the transforms along a minimizing sequence have uniformly small tails. -/
theorem tail_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {R : ℝ} (hR0 : 0 ≤ R) (hR : archKernel 0 < archKernel R) :
    ∫ τ in Ioi R, cosTransform g τ ^ 2 ≤ archEnergy g / (archKernel R - archKernel 0) := by
  have hd : 0 < archKernel R - archKernel 0 := sub_pos.mpr hR
  have hsub : Ioi R ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hR0
  have hI : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi R) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hg).integrableOn
  rw [le_div_iff₀ hd, ← integral_mul_const]
  calc ∫ τ in Ioi R, cosTransform g τ ^ 2 * (archKernel R - archKernel 0)
      ≤ ∫ τ in Ioi R, cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) :=
        setIntegral_mono_on (hI.mul_const _) ((integrableOn_energy hg).mono_set hsub) measurableSet_Ioi
          fun τ hτ => mul_le_mul_of_nonneg_left (sub_le_sub_right
            (RH.OddThree.archKernel_mono' hR0 (le_of_lt hτ)) _) (sq_nonneg _)
    _ ≤ archEnergy g :=
        setIntegral_mono_set (integrableOn_energy hg)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ =>
            mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (RH.OddThree.archKernel_mono' le_rfl (le_of_lt hτ)))))
          (Eventually.of_forall hsub)

/-! ### Compactness of minimizing sequences -/

/-- For `f, h ∈ L²`: `dist (f, h)² = ∫ (f − h)²` in `L²`. -/
theorem sq_dist_toLp {f h : ℝ → ℝ} (hf : MemLp f 2 volume) (hh : MemLp h 2 volume) :
    dist (hf.toLp f) (hh.toLp h) ^ 2 = ∫ w, (f w - h w) ^ 2 := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hf.sub hh).coeFn_toLp] with w hw
  simp [hw, sq]

/-- For `f ∈ L²`: `‖f‖² = ∫ f²` in `L²`. -/
theorem sq_norm_toLp {f : ℝ → ℝ} (hf : MemLp f 2 volume) : ‖hf.toLp f‖ ^ 2 = ∫ w, f w ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with w hw
  simp [hw, sq]

/-- For `f ∈ L²` and `Θ ∈ L²`: `dist (f, Θ)² = ∫ (f − Θ)²`. -/
theorem sq_dist_toLp_Lp {f : ℝ → ℝ} (hf : MemLp f 2 volume) (Θ : Lp ℝ 2 (volume : Measure ℝ)) :
    dist (hf.toLp f) Θ ^ 2 = ∫ w, (f w - Θ w) ^ 2 := by
  have := sq_dist_toLp hf (Lp.memLp Θ)
  rwa [Lp.toLp_coeFn] at this

/-- A sequence of functions on `ℕ × ℕ` bounded by `B` has a subsequence converging at every point. -/
theorem exists_subseq_tendsto_grid {B : ℝ} (v : ℕ → ℕ × ℕ → ℝ) (hv : ∀ j p, |v j p| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ p, ∃ c, Tendsto (fun j => v (φ j) p) atTop (𝓝 c) := by
  have hs : IsCompact (Set.univ.pi fun _ : ℕ × ℕ => Icc (-B) B) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a, -, φ, hφ, h⟩ := hs.tendsto_subseq (x := v) fun j => by
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    exact fun p => abs_le.mp (hv j p)
  exact ⟨φ, hφ, fun p => ⟨a p, ((continuous_apply p).tendsto a).comp h⟩⟩

/-- **Uniform Cauchy on `[0, R]` from the grid.** Functions `G j`, uniformly `L`-Lipschitz, converging at every grid
point `i/(m+1)`: for every `ε > 0` and `R` there is `N` with `|G j τ − G k τ| ≤ ε` for `j, k ≥ N`, `τ ∈ [0, R]`. -/
theorem uniform_cauchy_of_grid {G : ℕ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ j τ σ, |G j τ - G j σ| ≤ L * |τ - σ|)
    (hgrid : ∀ p : ℕ × ℕ, ∃ c, Tendsto (fun j => G j ((p.1 : ℝ) / ((p.2 : ℝ) + 1))) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ N, ∀ j ≥ N, ∀ k ≥ N, ∀ τ ∈ Icc 0 R, |G j τ - G k τ| ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * L / ε)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hLm : 2 * (L * (1 / ((m : ℝ) + 1))) ≤ ε / 2 := by
    rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ hm1]
    have := (div_lt_iff₀ hε).mp (hm.trans (lt_add_one _))
    nlinarith
  have hc : ∀ i : ℕ, ∃ N, ∀ j ≥ N, ∀ k ≥ N,
      |G j ((i : ℝ) / ((m : ℝ) + 1)) - G k ((i : ℝ) / ((m : ℝ) + 1))| < ε / 2 := fun i => by
    obtain ⟨c, hc⟩ := hgrid (i, m)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (ε / 4) (by positivity)
    refine ⟨N, fun j hj k hk => ?_⟩
    have h1 := hN j hj; have h2 := hN k hk
    simp only [Real.dist_eq] at h1 h2
    have h3 := abs_sub_le (G j ((i : ℝ) / ((m : ℝ) + 1))) c (G k ((i : ℝ) / ((m : ℝ) + 1)))
    rw [abs_sub_comm c] at h3
    linarith
  choose Nf hNf using hc
  set K := ⌈R * ((m : ℝ) + 1)⌉₊
  refine ⟨(Finset.range (K + 1)).sup Nf, fun j hj k hk τ hτ => ?_⟩
  set i := ⌊τ * ((m : ℝ) + 1)⌋₊
  have hτ0 : 0 ≤ τ * ((m : ℝ) + 1) := mul_nonneg hτ.1 hm1.le
  have hiK : i ∈ Finset.range (K + 1) := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hτ.2 hm1.le)).trans (Nat.floor_le_ceil _)
  have hNi : Nf i ≤ (Finset.range (K + 1)).sup Nf := Finset.le_sup hiK
  have hdist : |τ - (i : ℝ) / ((m : ℝ) + 1)| ≤ 1 / ((m : ℝ) + 1) := by
    have h1 : (i : ℝ) ≤ τ * ((m : ℝ) + 1) := Nat.floor_le hτ0
    have h2 : τ * ((m : ℝ) + 1) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have e : τ - (i : ℝ) / ((m : ℝ) + 1) = (τ * ((m : ℝ) + 1) - i) / ((m : ℝ) + 1) := by
      field_simp
    rw [e, abs_of_nonneg (div_nonneg (by linarith) hm1.le)]
    exact div_le_div_of_nonneg_right (by linarith) hm1.le
  have e1 := hlip j τ ((i : ℝ) / ((m : ℝ) + 1))
  have e2 := hlip k τ ((i : ℝ) / ((m : ℝ) + 1))
  have e3 := hNf i j (hNi.trans hj) k (hNi.trans hk)
  have e4 : L * |τ - (i : ℝ) / ((m : ℝ) + 1)| ≤ L * (1 / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hdist hL
  have t1 := abs_sub_le (G j τ) (G j ((i : ℝ) / ((m : ℝ) + 1))) (G k τ)
  have t2 := abs_sub_le (G j ((i : ℝ) / ((m : ℝ) + 1))) (G k ((i : ℝ) / ((m : ℝ) + 1))) (G k τ)
  rw [abs_sub_comm (G k ((i : ℝ) / ((m : ℝ) + 1))) (G k τ)] at t2
  linarith

/-- `k` exceeds any bound: for every `T` there is `R > 0` with `T ≤ k(R)` (`RH.Bet.archKernel_ge_log`). -/
theorem exists_archKernel_ge (T : ℝ) : ∃ R : ℝ, 0 < R ∧ T ≤ archKernel R := by
  refine ⟨2 * Real.exp (2 * (T + 5.39)), by positivity, ?_⟩
  have h := RH.Bet.archKernel_ge_log (τ := 2 * Real.exp (2 * (T + 5.39))) (by positivity)
  rw [mul_div_cancel_left₀ _ (two_ne_zero), Real.log_exp] at h
  linarith

/-- The transform of a difference of integrable functions is the difference of the transforms. -/
theorem cosTransform_sub {g h : ℝ → ℝ} (hg : Integrable g) (hh : Integrable h) (τ : ℝ) :
    cosTransform (fun w => g w - h w) τ = cosTransform g τ - cosTransform h τ := by
  have hc : ∀ f : ℝ → ℝ, Integrable f → Integrable (fun w => f w * Real.cos (τ * w)) := fun f hf =>
    hf.mul_bdd (by fun_prop) (Eventually.of_forall fun w => by simpa using Real.abs_cos_le_one (τ * w))
  unfold cosTransform
  rw [← integral_sub (hc g hg) (hc h hh)]
  simp_rw [sub_mul]

/-- The difference of two windows of level `x` is a window of level `x`. -/
theorem window_sub {x : ℝ} {g h : ℝ → ℝ} (hg : IsWindow x g) (hh : IsWindow x h) :
    IsWindow x (fun w => g w - h w) := by
  have := window_add_smul hg hh (-1)
  simpa [neg_one_mul, ← sub_eq_add_neg] using this

/-- **Minimizing sequences are Cauchy in `L²` once their transforms are uniformly Cauchy on bounded ranges.**
For windows `g j` of level `x` with energies `E(g j) ≤ C` whose transforms are uniformly Cauchy on every `[0, R]`:
`∫ (g j − g k)² ≤ ε` for `j, k` large. -/
theorem l2_cauchy {x : ℝ} (g : ℕ → ℝ → ℝ) (hg : ∀ j, IsWindow x (g j)) {C : ℝ}
    (hC : ∀ j, archEnergy (g j) ≤ C)
    (hunif : ∀ δ > 0, ∀ R : ℝ, ∃ N, ∀ j ≥ N, ∀ k ≥ N, ∀ τ ∈ Icc 0 R,
      |cosTransform (g j) τ - cosTransform (g k) τ| ≤ δ) :
    ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, ∫ w, (g j w - g k w) ^ 2 ≤ ε := by
  intro ε hε
  set C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpi := Real.pi_pos
  obtain ⟨R, hR0, hRk⟩ := exists_archKernel_ge (archKernel 0 + 8 * C' / (Real.pi * ε))
  have hq : 0 < 8 * C' / (Real.pi * ε) := by positivity
  have hd : archKernel 0 < archKernel R := by linarith
  set d := archKernel R - archKernel 0
  have hdpos : 0 < d := sub_pos.mpr hd
  have hdge : 8 * C' / (Real.pi * ε) ≤ d := by simp only [d]; linarith
  set δ := min 1 (Real.pi * ε / (2 * (R + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨N, hN⟩ := hunif δ hδ R
  refine ⟨N, fun j hj k hk => ?_⟩
  have hgj := window_integrable (hg j)
  have hgk := window_integrable (hg k)
  have hw := window_sub (hg j) (hg k)
  have hpl := RH.Thesis.Base.plancherel_window hw
  have hcs : ∀ τ, cosTransform (fun w => g j w - g k w) τ = cosTransform (g j) τ - cosTransform (g k) τ :=
    cosTransform_sub hgj hgk
  simp_rw [hcs] at hpl
  have hIint : IntegrableOn (fun τ => (cosTransform (g j) τ - cosTransform (g k) τ) ^ 2) (Ioi 0) := by
    have := (RH.Thesis.CC.integrable_cosTransform_sq hw).integrableOn (s := Ioi (0 : ℝ))
    simpa only [hcs] using this
  rw [← Ioc_union_Ioi_eq_Ioi hR0.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hIint.mono_set Ioc_subset_Ioi_self) (hIint.mono_set (Ioi_subset_Ioi hR0.le))] at hpl
  -- the head
  have hhead : ∫ τ in Ioc 0 R, (cosTransform (g j) τ - cosTransform (g k) τ) ^ 2 ≤ Real.pi * ε / 2 := by
    calc ∫ τ in Ioc 0 R, (cosTransform (g j) τ - cosTransform (g k) τ) ^ 2 ≤ ∫ τ in Ioc 0 R, δ ^ 2 :=
          setIntegral_mono_on (hIint.mono_set Ioc_subset_Ioi_self)
            ((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun τ hτ => by
              have := hN j hj k hk τ ⟨hτ.1.le, hτ.2⟩
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = R * δ ^ 2 := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hR0.le, sub_zero, smul_eq_mul]
      _ ≤ R * (Real.pi * ε / (2 * (R + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hR0.le
          calc δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_left hδ.le (min_le_left _ _)
            _ ≤ _ := min_le_right _ _
      _ ≤ Real.pi * ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hpi hε]
  -- the tail
  have htail : ∫ τ in Ioi R, (cosTransform (g j) τ - cosTransform (g k) τ) ^ 2 ≤ Real.pi * ε / 2 := by
    have hIj : IntegrableOn (fun τ => cosTransform (g j) τ ^ 2) (Ioi R) :=
      (RH.Thesis.CC.integrable_cosTransform_sq (hg j)).integrableOn
    have hIk : IntegrableOn (fun τ => cosTransform (g k) τ ^ 2) (Ioi R) :=
      (RH.Thesis.CC.integrable_cosTransform_sq (hg k)).integrableOn
    have tj := (tail_le (hg j) hR0.le hd).trans (div_le_div_of_nonneg_right ((hC j).trans (le_max_left C 1)) hdpos.le)
    have tk := (tail_le (hg k) hR0.le hd).trans (div_le_div_of_nonneg_right ((hC k).trans (le_max_left C 1)) hdpos.le)
    calc ∫ τ in Ioi R, (cosTransform (g j) τ - cosTransform (g k) τ) ^ 2
        ≤ ∫ τ in Ioi R, (2 * cosTransform (g j) τ ^ 2 + 2 * cosTransform (g k) τ ^ 2) :=
          setIntegral_mono_on (hIint.mono_set (Ioi_subset_Ioi hR0.le))
            (show IntegrableOn (fun τ => 2 * cosTransform (g j) τ ^ 2 + 2 * cosTransform (g k) τ ^ 2) (Ioi R) volume from
              (hIj.const_mul 2).add (hIk.const_mul 2))
            measurableSet_Ioi fun τ _ => by nlinarith [sq_nonneg (cosTransform (g j) τ + cosTransform (g k) τ)]
      _ = 2 * (∫ τ in Ioi R, cosTransform (g j) τ ^ 2) + 2 * ∫ τ in Ioi R, cosTransform (g k) τ ^ 2 := by
          rw [integral_add (hIj.const_mul 2) (hIk.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 2 * (C' / d) + 2 * (C' / d) := by linarith
      _ = 4 * C' / d := by ring
      _ ≤ Real.pi * ε / 2 := by
          rw [div_le_div_iff₀ hdpos (by norm_num)]
          have := (div_le_iff₀ (by positivity : 0 < Real.pi * ε)).mp hdge
          nlinarith
  have : Real.pi * ∫ w, (g j w - g k w) ^ 2 ≤ Real.pi * ε := by rw [← hpl]; linarith
  exact le_of_mul_le_mul_left this hpi

/-! ### A minimizing sequence, the compactness it needs, and the door -/

/-- At every level `x > 1` there is a window with `∫ g² = 1`. -/
theorem exists_unit_window {x : ℝ} (hx : 1 < x) : ∃ g : ℝ → ℝ, IsWindow x g ∧ ∫ w, g w ^ 2 = 1 := by
  obtain ⟨g, hg, hpos⟩ := RH.ZQSwitch.OneWindow.exists_window_pole_pos hx
  set c := ∫ w, g w ^ 2 with hc
  have hc0 : 0 < c := by
    refine lt_of_le_of_ne (integral_nonneg fun w => sq_nonneg _) fun h0 => hpos.ne' ?_
    have hi : Integrable (fun w => g w ^ 2) := by simpa [sq] using window_integrable_mul hg hg
    have hz : (fun w => g w ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg _) hi).mp h0.symm
    unfold poleMoment
    rw [integral_eq_zero_of_ae]
    filter_upwards [hz] with w hw
    simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero] at hw
    simp [hw]
  refine ⟨fun w => (1 / Real.sqrt c) * g w, window_smul hg _, ?_⟩
  simp_rw [mul_pow]
  rw [integral_const_mul, ← hc, div_pow, Real.sq_sqrt hc0.le, one_pow, one_div_mul_cancel hc0.ne']

/-- At every level `x > 1` there is a minimizing sequence: unit windows `g j` with `W_x(g j) → bottom x`. -/
theorem exists_minimizing {x : ℝ} (hx : 1 < x) : ∃ g : ℕ → ℝ → ℝ, (∀ j, IsWindow x (g j)) ∧
    (∀ j, ∫ w, g j w ^ 2 = 1) ∧ Tendsto (fun j => weilForm x (g j)) atTop (𝓝 (bottom x)) := by
  obtain ⟨g₀, hg₀, hg₀1⟩ := exists_unit_window hx
  have hne : ({r : ℝ | ∃ g : ℝ → ℝ, IsWindow x g ∧ ∫ w, g w ^ 2 = 1 ∧ r = weilForm x g}).Nonempty :=
    ⟨_, g₀, hg₀, hg₀1, rfl⟩
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sInf hne (bddBelow_values x)
  choose g hg hg1 hgu using hmem
  have e : (fun j => weilForm x (g j)) = u := funext fun j => (hgu j).symm
  exact ⟨g, hg, hg1, by rw [e]; exact hu⟩

/-- **Compactness of minimizing sequences at level `x`**: every sequence of unit windows of level `x` with
`W_x(g j) → bottom x` has a subsequence converging in `L¹` to an even `θ ∈ L²` vanishing outside the window, with
`∫ θ² = 1`. On the null-window route: the input of `groundState_exists`; it holds at every level `x > 1`
(`minimizingCompact`). -/
def MinimizingCompact (x : ℝ) : Prop :=
  ∀ g : ℕ → ℝ → ℝ, (∀ j, IsWindow x (g j)) → (∀ j, ∫ w, g j w ^ 2 = 1) →
    Tendsto (fun j => weilForm x (g j)) atTop (𝓝 (bottom x)) →
    ∃ (φ : ℕ → ℕ) (θ : ℝ → ℝ), StrictMono φ ∧ MemLp θ 2 volume ∧ (∀ w, θ (-w) = θ w) ∧
      (∀ w, Real.log x / 2 < |w| → θ w = 0) ∧ ∫ w, θ w ^ 2 = 1 ∧
      Tendsto (fun j => ∫ w, |g (φ j) w - θ w|) atTop (𝓝 0)

/-- **Minimizing sequences are compact at every level `x > 1`.** A sequence of unit windows of level `x` with
`W_x(g j) → bottom x` has a subsequence converging in `L¹` to an even `θ ∈ L²` vanishing outside the window with
`∫ θ² = 1`: the energies are bounded (`archEnergy_le`), so the transforms have uniformly small tails (`tail_le`,
`RH.Bet.archKernel_ge_log`); they are uniformly bounded and Lipschitz (the window is bounded), so a subsequence converges
on a countable grid and is uniformly Cauchy on bounded ranges; by Plancherel it is Cauchy in `L²`; its limit, made even
and cut to the window, is `θ`. On the null-window route: the input of `groundState_exists`. -/
theorem minimizingCompact {x : ℝ} (hx : 1 < x) : MinimizingCompact x := by
  intro g hg hg1 hW
  set a := Real.log x / 2 with ha_def
  have ha : 0 < a := by have := Real.log_pos hx; positivity
  have hgi : ∀ j, Integrable (g j) := fun j => window_integrable (hg j)
  have hsq : ∀ j, Integrable (fun w => g j w ^ 2) := fun j => by
    simpa [sq] using window_integrable_mul (hg j) (hg j)
  -- uniform bounds on the transforms
  set B := a + 1 / 2 with hB_def
  have hB : 0 ≤ B := by positivity
  have hL1 : ∀ j, ∫ w, |g j w| ≤ B := fun j => by
    have := integral_abs_le_of_support ha.le one_pos (hsq j) (hg j).support
    rw [hg1 j] at this
    linarith
  have hbd : ∀ j τ, |cosTransform (g j) τ| ≤ B := fun j τ => (abs_cosTransform_le (hgi j) τ).trans (hL1 j)
  have hlip : ∀ j τ σ, |cosTransform (g j) τ - cosTransform (g j) σ| ≤ (a * B) * |τ - σ| := fun j τ σ => by
    calc _ ≤ |τ - σ| * (a * ∫ w, |g j w|) := abs_cosTransform_sub_cosTransform_le (hgi j) (hg j).support τ σ
      _ ≤ |τ - σ| * (a * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL1 j) ha.le) (abs_nonneg _)
      _ = (a * B) * |τ - σ| := mul_comm _ _
  -- a subsequence converging on the grid, uniformly Cauchy on bounded ranges
  obtain ⟨φ, hφ, hgrid⟩ := exists_subseq_tendsto_grid (B := B)
    (fun j (p : ℕ × ℕ) => cosTransform (g j) ((p.1 : ℝ) / ((p.2 : ℝ) + 1))) fun j p => hbd j _
  have hunif : ∀ δ > 0, ∀ R : ℝ, ∃ N, ∀ j ≥ N, ∀ k ≥ N, ∀ τ ∈ Icc 0 R,
      |cosTransform (g (φ j)) τ - cosTransform (g (φ k)) τ| ≤ δ := fun δ hδ R =>
    uniform_cauchy_of_grid (G := fun j => cosTransform (g (φ j))) (mul_nonneg ha.le hB)
      (fun j => hlip (φ j)) hgrid hδ R
  -- bounded energies, so Cauchy in L²
  obtain ⟨M, hM⟩ := hW.bddAbove_range
  have hC : ∀ j, archEnergy (g (φ j)) ≤
      Real.pi * (M + 2 * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)) - archKernel 0) := fun j =>
    (archEnergy_le (hg _) (hg1 _)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hM ⟨φ j, rfl⟩]) Real.pi_pos.le)
  have hcau := l2_cauchy (fun j => g (φ j)) (fun j => hg _) hC hunif
  -- the limit in L²
  have hmem : ∀ j, MemLp (g j) 2 volume := fun j =>
    (hg j).smooth.continuous.memLp_of_hasCompactSupport (window_hasCompactSupport (hg j))
  set F : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun j => (hmem (φ j)).toLp (g (φ j)) with hF_def
  have hFc : CauchySeq F := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := hcau (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [← sq_dist_toLp (hmem (φ m)) (hmem (φ n))] at h
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (h.trans_lt (by nlinarith [pow_pos hε 2]))
  obtain ⟨Θ, hΘ⟩ := cauchySeq_tendsto_of_complete hFc
  have hΘm : MemLp (fun w => Θ w) 2 volume := Lp.memLp Θ
  have hΘn : MemLp (fun w => Θ (-w)) 2 volume :=
    hΘm.comp_measurePreserving (Measure.measurePreserving_neg volume)
  -- the limit made even and cut to the window
  set θ : ℝ → ℝ := (Icc (-a) a).indicator fun w => (1 / 2) * (Θ w + Θ (-w)) with hθ_def
  have hθm : MemLp θ 2 volume := ((hΘm.add hΘn).const_mul (1 / 2)).indicator measurableSet_Icc
  have hmemIcc : ∀ w, (-w ∈ Icc (-a) a) ↔ (w ∈ Icc (-a) a) := fun w => by
    simp only [mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hθe : ∀ w, θ (-w) = θ w := fun w => by
    by_cases hw : w ∈ Icc (-a) a
    · rw [hθ_def, indicator_of_mem ((hmemIcc w).mpr hw), indicator_of_mem hw, neg_neg, add_comm]
    · rw [hθ_def, indicator_of_notMem (fun h => hw ((hmemIcc w).mp h)), indicator_of_notMem hw]
  have hout : ∀ w, w ∉ Icc (-a) a → a < |w| := fun w hw => by
    by_contra h
    push Not at h
    exact hw ⟨(abs_le.mp h).1, (abs_le.mp h).2⟩
  have hθs : ∀ w, a < |w| → θ w = 0 := fun w hw =>
    indicator_of_notMem (fun h => by have := abs_le.mpr ⟨h.1, h.2⟩; linarith) _
  -- L² convergence to θ
  have hdist0 : Tendsto (fun j => dist (F j) Θ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hΘ).pow 2
  have hle : ∀ j, ∫ w, (g (φ j) w - θ w) ^ 2 ≤ dist (F j) Θ ^ 2 := fun j => by
    rw [hF_def, sq_dist_toLp_Lp (hmem (φ j)) Θ]
    have hfe := (hg (φ j)).even
    have hfs := (hg (φ j)).support
    have hd : Integrable (fun w => (g (φ j) w - Θ w) ^ 2) := ((hmem (φ j)).sub hΘm).integrable_sq
    have hdn : Integrable (fun w => (g (φ j) (-w) - Θ (-w)) ^ 2) :=
      hd.comp_neg (f := fun w => (g (φ j) w - Θ w) ^ 2)
    have hneg : ∫ w, (g (φ j) (-w) - Θ (-w)) ^ 2 = ∫ w, (g (φ j) w - Θ w) ^ 2 :=
      integral_neg_eq_self (fun w => (g (φ j) w - Θ w) ^ 2) volume
    calc ∫ w, (g (φ j) w - θ w) ^ 2 ≤ ∫ w, ((g (φ j) w - Θ w) ^ 2 + (g (φ j) (-w) - Θ (-w)) ^ 2) / 2 := by
          refine integral_mono ((hmem (φ j)).sub hθm).integrable_sq ((hd.add hdn).div_const 2) fun w => ?_
          dsimp only
          by_cases hw : w ∈ Icc (-a) a
          · rw [hθ_def, indicator_of_mem hw, hfe w]
            nlinarith [sq_nonneg (Θ w - Θ (-w))]
          · rw [hθ_def, indicator_of_notMem hw, hfs w (hout w hw)]
            nlinarith [sq_nonneg (0 - Θ w), sq_nonneg (g (φ j) (-w) - Θ (-w))]
      _ = ∫ w, (g (φ j) w - Θ w) ^ 2 := by
          rw [integral_div, integral_add hd hdn, hneg]
          ring
  have hL2 : Tendsto (fun j => ∫ w, (g (φ j) w - θ w) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun j => integral_nonneg fun w => sq_nonneg _) hle hdist0
  -- ∫ θ² = 1
  have hFθ : Tendsto F atTop (𝓝 (hθm.toLp θ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h2 : Tendsto (fun j => dist (F j) (hθm.toLp θ) ^ 2) atTop (𝓝 0) := by
      simp only [hF_def, sq_dist_toLp (hmem (φ _)) hθm]
      exact hL2
    have h3 := h2.sqrt
    simp only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] at h3
    exact h3
  have hθ1 : ∫ w, θ w ^ 2 = 1 := by
    have hn : ∀ j, ‖F j‖ = 1 := fun j => by
      have h := sq_norm_toLp (hmem (φ j))
      rw [hg1] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
    have hlim := hFθ.norm
    simp only [hn] at hlim
    have h1 : ‖hθm.toLp θ‖ = 1 := (tendsto_nhds_unique hlim tendsto_const_nhds)
    rw [← sq_norm_toLp hθm, h1, one_pow]
  -- L¹ convergence
  have hL1c : Tendsto (fun j => ∫ w, |g (φ j) w - θ w|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    set ε := η / (4 * (a + 1)) with hε_def
    have hε : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL2 (ε * η) (by positivity)
    refine ⟨N, fun j hj => ?_⟩
    have hf2 : Integrable (fun w => (g (φ j) w - θ w) ^ 2) := ((hmem (φ j)).sub hθm).integrable_sq
    have hfs : ∀ w, a < |w| → g (φ j) w - θ w = 0 := fun w hw => by
      rw [(hg (φ j)).support w hw, hθs w hw, sub_zero]
    have hb := integral_abs_le_of_support ha.le hε hf2 hfs
    have hNj := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun w => sq_nonneg _)] at hNj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun w => abs_nonneg _)]
    have h1 : ε * a < η / 2 := by
      rw [hε_def, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : (∫ w, (g (φ j) w - θ w) ^ 2) / (2 * ε) < η / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  exact ⟨φ, θ, hφ, hθm, hθe, hθs, hθ1, hL1c⟩

/-- **Ground states exist** at every level `x > 1` where minimizing sequences are compact: some `θ` is a ground state
at level `x` with bottom `bottom x`. On the null-window route: the input `hgs` of `riemannHypothesis_of_cut_overlap`. -/
theorem groundState_exists {x : ℝ} (hx : 1 < x) (hC : MinimizingCompact x) :
    ∃ θ : ℝ → ℝ, IsGroundState x (bottom x) θ := by
  obtain ⟨g, hg, hg1, hW⟩ := exists_minimizing hx
  obtain ⟨φ, θ, hφ, hθ2, hθe, hθs, hθ1, hL1⟩ := hC g hg hg1 hW
  exact ⟨θ, groundState_of_tendsto (g ∘ φ) (fun j => hg _) (fun j => hg1 _) (hW.comp hφ.tendsto_atTop)
    θ hθ2 hθe hθs hθ1 hL1⟩

/-- **The cut-overlap door with ground states supplied**: levels `x k > 1` tending to infinity at which minimizing
sequences are compact, and a `δ > 0` that every ground state at the bottom of each level keeps as its overlap with the
cut kernel of `ξ`, `|∫ θ Φ_X| ≥ δ`, `X = (log x k)/2 − 1`, give Mathlib's RH. On the null-window route: the sealed
`riemannHypothesis_of_cut_overlap` with its ground states from `groundState_exists`. -/
theorem riemannHypothesis_of_compact_cut_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (hx1 : ∀ k, 1 < x k)
    (hC : ∀ k, MinimizingCompact (x k)) (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k θ, IsGroundState (x k) (bottom (x k)) θ → δ ≤ |∫ w, θ w * xiCut (Real.log (x k) / 2 - 1) w|) :
    _root_.RiemannHypothesis := by
  choose θ hθ using fun k => groundState_exists (hx1 k) (hC k)
  exact riemannHypothesis_of_cut_overlap x hx (fun k => bottom (x k)) θ hθ δ hδ fun k => hov k (θ k) (hθ k)

/-- **Ground states exist at every level `x > 1`**: some `θ` is a ground state at level `x` with bottom `bottom x`.
On the null-window route: the input `hgs` of `riemannHypothesis_of_cut_overlap`, at every level. -/
theorem groundState_exists_of_one_lt {x : ℝ} (hx : 1 < x) : ∃ θ : ℝ → ℝ, IsGroundState x (bottom x) θ :=
  groundState_exists hx (minimizingCompact hx)

/-- **The cut-overlap door with nothing but the overlap**: levels `x k > 1` tending to infinity and a `δ > 0` that every
ground state at the bottom of each level keeps as its overlap with the cut kernel of `ξ`, `|∫ θ Φ_X| ≥ δ`,
`X = (log x k)/2 − 1`, give Mathlib's RH. On the null-window route: `riemannHypothesis_of_compact_cut_overlap` with
compactness proved at every level. -/
theorem riemannHypothesis_of_ground_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (hx1 : ∀ k, 1 < x k)
    (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k θ, IsGroundState (x k) (bottom (x k)) θ → δ ≤ |∫ w, θ w * xiCut (Real.log (x k) / 2 - 1) w|) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_compact_cut_overlap x hx hx1 (fun k => minimizingCompact (hx1 k)) δ hδ hov

/-- **The live path's open statement from the overlap alone**: with levels and `δ` as in
`riemannHypothesis_of_ground_overlap`, for every `n ≥ 3` with photon-free positivity at level `n`, `0 ≤ W_n(g)` for
every window `g` of level `n + 1` with zero pole moment (the statement `RH.Stitch.TransferStep.widen_core_ge_three`).
On the route: the door into the root's one open statement, through the sealed `widen_core_iff_riemannHypothesis`. -/
theorem widen_core_ge_three_of_ground_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (hx1 : ∀ k, 1 < x k)
    (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k θ, IsGroundState (x k) (bottom (x k)) θ → δ ≤ |∫ w, θ w * xiCut (Real.log (x k) / 2 - 1) w|)
    (n : ℕ) (hn : 3 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g :=
  (RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.mpr
    (riemannHypothesis_of_ground_overlap x hx hx1 δ hδ hov)) n (by omega) h

end RH.GroundExists

#print axioms RH.GroundExists.groundState_of_tendsto
#print axioms RH.GroundExists.groundState_exists
#print axioms RH.GroundExists.riemannHypothesis_of_compact_cut_overlap
#print axioms RH.GroundExists.minimizingCompact
#print axioms RH.GroundExists.groundState_exists_of_one_lt
#print axioms RH.GroundExists.riemannHypothesis_of_ground_overlap
#print axioms RH.GroundExists.widen_core_ge_three_of_ground_overlap
