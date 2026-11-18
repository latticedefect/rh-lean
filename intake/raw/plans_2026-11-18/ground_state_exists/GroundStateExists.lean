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
`∫ θ² = 1`. On the null-window route: the one input of `groundState_exists`, not of RH's strength (the window is bounded
and the archimedean weight grows like `½ log τ`, `RH.Bet.archKernel_ge_log`); not proved here. -/
def MinimizingCompact (x : ℝ) : Prop :=
  ∀ g : ℕ → ℝ → ℝ, (∀ j, IsWindow x (g j)) → (∀ j, ∫ w, g j w ^ 2 = 1) →
    Tendsto (fun j => weilForm x (g j)) atTop (𝓝 (bottom x)) →
    ∃ (φ : ℕ → ℕ) (θ : ℝ → ℝ), StrictMono φ ∧ MemLp θ 2 volume ∧ (∀ w, θ (-w) = θ w) ∧
      (∀ w, Real.log x / 2 < |w| → θ w = 0) ∧ ∫ w, θ w ^ 2 = 1 ∧
      Tendsto (fun j => ∫ w, |g (φ j) w - θ w|) atTop (𝓝 0)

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

end RH.GroundExists

#print axioms RH.GroundExists.groundState_of_tendsto
#print axioms RH.GroundExists.groundState_exists
#print axioms RH.GroundExists.riemannHypothesis_of_compact_cut_overlap
