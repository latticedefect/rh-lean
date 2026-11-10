-- rh-lean's own test (2026-11-08; Tom: "look for non obvious away to get there", "Yes, start it"). Route 1, first steps:
-- the critical level and the weak Euler–Lagrange equation of a null window; with Tom's "Yes, existence" the existence of
-- a null vector at the critical level, in the `L²` closure of the windows (Part A: no spectral gap; Part B: attainment).
-- Built on the frozen `RH.Paths.FirstFailure.first_failure` and the sealed lemmas named at each use.
-- With Tom's "Yes, prove it" the weak Euler–Lagrange equation of that null vector; with "Yes, do both" the construction
-- per `n` and route 1's door, RH (through the sealed `riemannHypothesis_of_widen_core`) from the absence of critical null
-- vectors. Not proved here (named, the next steps): the bridges to the sealed `RH.ConnesVS.theorem_6_1` (real zeros of
-- the null vector's transform), the pinning budget, and the contradiction with an off-line zero.
-- Intake only: not built, not in the DAG.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_ConnectWeil
import Theorems.Thm_RH_Paths_FirstFailure_first_failure
import Theorems.Thm_RH_Thesis_CC_integrable_mul_cont
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_ArchEnclosure_continuous_archKernel
import Theorems.Thm_RH_Hammer_WidenHammer_weilForm_dilate
import Theorems.Thm_RH_Thesis_Golden_cosTransform_dilate
import Theorems.Thm_RH_FreeItems_cosTransform_decay
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_le_log_sharp
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Theorems.Thm_RH_Thesis_CC_plancherel_window
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Theorems.Thm_RH_Bet_archKernel_ge_log
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_abs_archKernel_sub_log_le

open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction

namespace RH.Connections.NullWindow

/-! ## The Weil form is a quadratic form on windows -/

/-- The polarised Weil form: `B_x(g, h) = 2 M₀(g) M₀(h) + (1/π) ∫₀^∞ ĝ ĥ k − Σ_{n ≤ x} Λ(n) n^{-1/2} (C_{g,h} + C_{h,g})(log n)`, with
`C_{g,h}(u) = ∫ g(w) h(w + u) dw` (`RH.ConnectWeil.crossAutocorr`). -/
noncomputable def weilB (x : ℝ) (g h : ℝ → ℝ) : ℝ :=
  2 * poleMoment g * poleMoment h
    + (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform g τ * cosTransform h τ * archKernel τ)
    - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) *
        (RH.ConnectWeil.crossAutocorr g h (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr h g (Real.log (n : ℝ)))

variable {y : ℝ} {g h : ℝ → ℝ}

lemma isWindow_add (hg : IsWindow y g) (hh : IsWindow y h) (c : ℝ) :
    IsWindow y (fun w => g w + c * h w) where
  smooth := hg.smooth.add (contDiff_const.mul hh.smooth)
  even := fun w => by simp only [hg.even w, hh.even w]
  support := fun w hw => by simp only [hg.support w hw, hh.support w hw, mul_zero, add_zero]

lemma poleMoment_add (hg : IsWindow y g) (hh : IsWindow y h) (c : ℝ) :
    poleMoment (fun w => g w + c * h w) = poleMoment g + c * poleMoment h := by
  unfold poleMoment
  have h1 := RH.Thesis.CC.integrable_mul_cont hg (f := fun w => Real.exp (-w / 2)) (by fun_prop)
  have h2 := RH.Thesis.CC.integrable_mul_cont hh (f := fun w => Real.exp (-w / 2)) (by fun_prop)
  rw [← integral_const_mul, ← integral_add h1 (h2.const_mul c)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only; ring

lemma cosTransform_add (hg : IsWindow y g) (hh : IsWindow y h) (c τ : ℝ) :
    cosTransform (fun w => g w + c * h w) τ = cosTransform g τ + c * cosTransform h τ := by
  unfold cosTransform
  have h1 := RH.Thesis.CC.integrable_mul_cont hg (f := fun w => Real.cos (τ * w)) (by fun_prop)
  have h2 := RH.Thesis.CC.integrable_mul_cont hh (f := fun w => Real.cos (τ * w)) (by fun_prop)
  rw [← integral_const_mul, ← integral_add h1 (h2.const_mul c)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only; ring

lemma integrable_shift_mul (hg : IsWindow y g) (hh : IsWindow y h) (u : ℝ) :
    Integrable (fun w => g w * h (w + u)) :=
  RH.Thesis.CC.integrable_mul_cont hg (hh.smooth.continuous.comp (continuous_id.add continuous_const))

lemma autocorr_add (hg : IsWindow y g) (hh : IsWindow y h) (c u : ℝ) :
    autocorr (fun w => g w + c * h w) u
      = autocorr g u + c * (RH.ConnectWeil.crossAutocorr g h u + RH.ConnectWeil.crossAutocorr h g u) + c ^ 2 * autocorr h u := by
  unfold autocorr RH.ConnectWeil.crossAutocorr
  have hgg := integrable_shift_mul hg hg u
  have hgh := integrable_shift_mul hg hh u
  have hhg := integrable_shift_mul hh hg u
  have hhh := integrable_shift_mul hh hh u
  have hpt : (fun w => (g w + c * h w) * (g (w + u) + c * h (w + u)))
      = fun w => g w * g (w + u) + c * (g w * h (w + u) + h w * g (w + u)) + c ^ 2 * (h w * h (w + u)) := by
    funext w; ring
  show ∫ w, (g w + c * h w) * (g (w + u) + c * h (w + u)) = _
  have hA : Integrable (fun w => g w * g (w + u) + c * (g w * h (w + u) + h w * g (w + u))) :=
    hgg.add ((hgh.add hhg).const_mul c)
  have e1 : (∫ w, g w * g (w + u) + c * (g w * h (w + u) + h w * g (w + u)) + c ^ 2 * (h w * h (w + u)))
      = (∫ w, g w * g (w + u) + c * (g w * h (w + u) + h w * g (w + u))) + ∫ w, c ^ 2 * (h w * h (w + u)) :=
    integral_add hA (hhh.const_mul _)
  have e2 : (∫ w, g w * g (w + u) + c * (g w * h (w + u) + h w * g (w + u)))
      = (∫ w, g w * g (w + u)) + ∫ w, c * (g w * h (w + u) + h w * g (w + u)) :=
    integral_add hgg ((hgh.add hhg).const_mul c)
  have e3 : (∫ w, g w * h (w + u) + h w * g (w + u)) = (∫ w, g w * h (w + u)) + ∫ w, h w * g (w + u) :=
    integral_add hgh hhg
  rw [hpt, e1, e2, integral_const_mul, integral_const_mul, e3]

lemma integrableOn_cross_arch (hg : IsWindow y g) (hh : IsWindow y h) :
    IntegrableOn (fun τ => cosTransform g τ * cosTransform h τ * archKernel τ) (Ioi 0) := by
  have hG := (RH.Bet.integrableOn_sq_arch hg).norm
  have hH := (RH.Bet.integrableOn_sq_arch hh).norm
  have hc : Continuous (cosTransform g) := by
    unfold cosTransform
    exact continuous_of_dominated (bound := fun w => |g w|)
      (fun τ => (RH.Thesis.CC.integrable_mul_cont hg (f := fun v => Real.cos (τ * v)) (by fun_prop)).aestronglyMeasurable)
      (fun τ => Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      ((RH.Thesis.CC.integrable_mul_cont hg (f := fun _ => (1 : ℝ)) continuous_const).abs.congr
        (Filter.Eventually.of_forall fun w => by simp))
      (Filter.Eventually.of_forall fun w => by fun_prop)
  have hc' : Continuous (cosTransform h) := by
    unfold cosTransform
    exact continuous_of_dominated (bound := fun w => |h w|)
      (fun τ => (RH.Thesis.CC.integrable_mul_cont hh (f := fun v => Real.cos (τ * v)) (by fun_prop)).aestronglyMeasurable)
      (fun τ => Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      ((RH.Thesis.CC.integrable_mul_cont hh (f := fun _ => (1 : ℝ)) continuous_const).abs.congr
        (Filter.Eventually.of_forall fun w => by simp))
      (Filter.Eventually.of_forall fun w => by fun_prop)
  have hk : Continuous archKernel := RH.ArchEnclosure.continuous_archKernel
  refine ((hG.add hH).div_const 2).mono' ?_ (Filter.Eventually.of_forall fun τ => ?_)
  · exact ((hc.mul hc').mul hk).aestronglyMeasurable.restrict
  · simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (cosTransform g τ)),
      abs_of_nonneg (sq_nonneg (cosTransform h τ))]
    have := two_mul_le_add_sq |cosTransform g τ| |cosTransform h τ|
    rw [sq_abs, sq_abs] at this
    have hkn := abs_nonneg (archKernel τ)
    nlinarith

/-- **The Weil form is quadratic on windows**: `W_x(g + c h) = W_x(g) + 2c B_x(g, h) + c² W_x(h)`. -/
theorem weilForm_add (x : ℝ) (hg : IsWindow y g) (hh : IsWindow y h) (c : ℝ) :
    weilForm x (fun w => g w + c * h w) = weilForm x g + 2 * c * weilB x g h + c ^ 2 * weilForm x h := by
  have hG := RH.Bet.integrableOn_sq_arch hg
  have hH := RH.Bet.integrableOn_sq_arch hh
  have hX := integrableOn_cross_arch hg hh
  have harch : (∫ τ in Ioi (0 : ℝ), cosTransform (fun w => g w + c * h w) τ ^ 2 * archKernel τ)
      = (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
        + 2 * c * (∫ τ in Ioi (0 : ℝ), cosTransform g τ * cosTransform h τ * archKernel τ)
        + c ^ 2 * (∫ τ in Ioi (0 : ℝ), cosTransform h τ ^ 2 * archKernel τ) := by
    have hpt : ∀ τ, cosTransform (fun w => g w + c * h w) τ ^ 2 * archKernel τ
        = cosTransform g τ ^ 2 * archKernel τ + 2 * c * (cosTransform g τ * cosTransform h τ * archKernel τ)
          + c ^ 2 * (cosTransform h τ ^ 2 * archKernel τ) := by
      intro τ; rw [cosTransform_add hg hh]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun τ _ => hpt τ)]
    have e1 : (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
          + 2 * c * (cosTransform g τ * cosTransform h τ * archKernel τ)
          + c ^ 2 * (cosTransform h τ ^ 2 * archKernel τ))
        = (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
            + 2 * c * (cosTransform g τ * cosTransform h τ * archKernel τ))
          + ∫ τ in Ioi (0 : ℝ), c ^ 2 * (cosTransform h τ ^ 2 * archKernel τ) :=
      integral_add (hG.add (hX.const_mul _)) (hH.const_mul _)
    have e2 : (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
            + 2 * c * (cosTransform g τ * cosTransform h τ * archKernel τ))
        = (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
          + ∫ τ in Ioi (0 : ℝ), 2 * c * (cosTransform g τ * cosTransform h τ * archKernel τ) :=
      integral_add hG (hX.const_mul _)
    rw [e1, e2, integral_const_mul, integral_const_mul]
  have hprime : primeComb x (fun w => g w + c * h w)
      = primeComb x g + c * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) *
          (RH.ConnectWeil.crossAutocorr g h (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr h g (Real.log (n : ℝ))) + c ^ 2 * primeComb x h := by
    unfold primeComb
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [autocorr_add hg hh]
    ring
  unfold weilForm weilB
  rw [poleMoment_add hg hh, harch, hprime]
  ring

/-! ## The critical level (from `first_failure`) -/

/-- Positivity of the fixed form `W_n` on photon-free windows of level `y`. -/
def PosAt (n y : ℝ) : Prop := ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 → 0 ≤ weilForm n g

lemma isWindow_mono {y y' : ℝ} (hy : 1 < y) (hyy : y ≤ y') {g : ℝ → ℝ} (hg : IsWindow y g) : IsWindow y' g where
  smooth := hg.smooth
  even := hg.even
  support := fun w hw => hg.support w (lt_of_le_of_lt
    (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hyy) (by norm_num)) hw)

lemma posAt_mono {n y y' : ℝ} (hy : 1 < y) (hyy : y ≤ y') (h : PosAt n y') : PosAt n y :=
  fun g hg hM => h g (isWindow_mono hy hyy hg) hM

/-- **The critical level at a failing `n`.** If `W_n ≥ 0` on photon-free windows of level `n` and fails on one of level
`n + 1`, there is a threshold `y* ∈ [n, n + 1]` with `W_n ≥ 0` on photon-free windows of every level `y ∈ [n, y*)` and
failing at every level `y > y*`. -/
theorem critical_level_of {n : ℕ} (hn : 2 ≤ n) (hPF : PosAt n n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g)
    (hgM : poleMoment g = 0) (hneg : weilForm n g < 0) :
    ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y < ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  set S : Set ℝ := {y | y ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) ∧ PosAt n y} with hS
  have hnS : (n : ℝ) ∈ S := ⟨⟨le_rfl, by linarith⟩, hPF⟩
  have hbdd : BddAbove S := ⟨(n : ℝ) + 1, fun y hy => hy.1.2⟩
  have hnotTop : ¬ PosAt n ((n : ℝ) + 1) := fun h => absurd (h g hg hgM) (not_le.mpr hneg)
  refine ⟨sSup S, le_csSup hbdd hnS, csSup_le ⟨_, hnS⟩ (fun y hy => hy.1.2), ?_, ?_⟩
  · intro y hy hlt
    obtain ⟨y₁, hy₁, hlt₁⟩ := (lt_csSup_iff hbdd ⟨_, hnS⟩).mp hlt
    exact posAt_mono (by linarith) hlt₁.le hy₁.2
  · intro y hy hpos
    by_cases hyT : y ≤ (n : ℝ) + 1
    · have hyn : (n : ℝ) ≤ y := le_trans (le_csSup hbdd hnS) hy.le
      exact absurd (le_csSup hbdd ⟨⟨hyn, hyT⟩, hpos⟩) (not_le.mpr hy)
    · exact hnotTop (posAt_mono (by linarith) (le_of_lt (not_le.mp hyT)) hpos)

/-- **The critical level.** If RH fails there is an integer level `n ≥ 2` and a threshold `y* ∈ [n, n + 1]` such that the
fixed form `W_n` is nonnegative on photon-free windows of every level `y ∈ [n, y*)` and fails at every level `y > y*`.
(Between `n` and `n + 1` the form does not change: only the support of the windows grows.) -/
theorem critical_level (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ n : ℕ, 2 ≤ n ∧ PosAt n n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y < ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) := by
  obtain ⟨n, hn, hPF, -, g, hg, hgM, hneg⟩ := RH.Paths.FirstFailure.first_failure hRH
  exact ⟨n, hn, hPF, critical_level_of hn hPF hg hgM hneg⟩

/-! ## A null window satisfies the weak Euler–Lagrange equation -/

/-- **Weak Euler–Lagrange.** If `W_x ≥ 0` on photon-free windows of level `y` and a photon-free window `g*` of level `y` has
`W_x(g*) = 0`, then `B_x(g*, h) = 0` for every photon-free window `h` of level `y`. -/
theorem euler_lagrange (x : ℝ) {gs : ℝ → ℝ} (hgs : IsWindow y gs) (hgsM : poleMoment gs = 0)
    (hpos : ∀ g, IsWindow y g → poleMoment g = 0 → 0 ≤ weilForm x g) (hnull : weilForm x gs = 0)
    {h : ℝ → ℝ} (hh : IsWindow y h) (hhM : poleMoment h = 0) : weilB x gs h = 0 := by
  set B := weilB x gs h
  set Q := weilForm x h
  have hQ : 0 ≤ Q := hpos h hh hhM
  have hc : ∀ c : ℝ, 0 ≤ 2 * c * B + c ^ 2 * Q := by
    intro c
    have := hpos _ (isWindow_add hgs hh c) (by rw [poleMoment_add hgs hh, hgsM, hhM]; ring)
    rw [weilForm_add x hgs hh c, hnull] at this
    linarith
  have h1 := hc (-B / (Q + 1))
  have hQ1 : 0 < Q + 1 := by linarith
  have key : 0 ≤ B ^ 2 * (-(Q + 2)) / (Q + 1) ^ 2 := by
    have e : 2 * (-B / (Q + 1)) * B + (-B / (Q + 1)) ^ 2 * Q = B ^ 2 * (-(Q + 2)) / (Q + 1) ^ 2 := by
      field_simp; ring
    linarith
  have hB2 : B ^ 2 * (-(Q + 2)) ≥ 0 := by
    have := (div_nonneg_iff.mp key)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · have : (0 : ℝ) < (Q + 1) ^ 2 := by positivity
      linarith
  have : B ^ 2 ≤ 0 := by nlinarith
  nlinarith [sq_nonneg B]

/-- **Route 1's skeleton, as far as it is proved.** If RH fails: a critical level `y*` in some `[n, n + 1]` with the
fixed form `W_n` nonnegative below and failing above; and at any level where `W_n ≥ 0`, every null photon-free window is
`B_n`-orthogonal to all photon-free windows there. -/
theorem route1_skeleton (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y < ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) ∧
      (∀ y, PosAt n y → ∀ gs, IsWindow y gs → poleMoment gs = 0 → weilForm n gs = 0 →
        ∀ h, IsWindow y h → poleMoment h = 0 → weilB n gs h = 0) := by
  obtain ⟨n, hn, -, ystar, h1, h2, h3, h4⟩ := critical_level hRH
  exact ⟨n, hn, ystar, h1, h2, h3, h4, fun y hpos gs hgs hgsM hnull h hh hhM =>
    euler_lagrange (n : ℝ) hgs hgsM hpos hnull hh hhM⟩

/-! ## Part A, step 1: dilation, a photon-carrying window, bounds -/

/-- Dilation `g ↦ g(·/λ)`. -/
noncomputable def dil (lam : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun w => g (w / lam)

/-- Dilating a window of level `y > 1` by `0 < λ ≤ 1` gives a window of level `y^λ`. -/
lemma dil_window (hy : 1 < y) {lam : ℝ} (hl0 : 0 < lam) (hg : IsWindow y g) : IsWindow (y ^ lam) (dil lam g) where
  smooth := hg.smooth.comp (contDiff_id.div_const lam)
  even := fun w => by simp only [dil, neg_div, hg.even]
  support := fun w hw => by
    apply hg.support
    rw [Real.log_rpow (by linarith)] at hw
    rw [abs_div, abs_of_pos hl0, lt_div_iff₀ hl0]
    linarith

lemma window_bound (hg : IsWindow y g) : ∃ M, 0 ≤ M ∧ ∀ w, |g w| ≤ M := by
  obtain ⟨C, hC⟩ := (RH.Thesis.CC.window_hasCompactSupport hg).exists_bound_of_continuous hg.smooth.continuous
  exact ⟨max C 0, le_max_right _ _, fun w => (hC w).trans (le_max_left _ _)⟩

lemma integrable_abs_window (hg : IsWindow y g) : Integrable (fun w => |g w|) := by
  have := (RH.Thesis.CC.integrable_mul_cont hg (f := fun _ => (1 : ℝ)) continuous_const).abs
  simpa using this

lemma continuous_autocorr (hg : IsWindow y g) : Continuous (fun u => autocorr g u) := by
  obtain ⟨M, hM0, hM⟩ := window_bound hg
  unfold autocorr
  refine continuous_of_dominated (bound := fun w => |g w| * M)
    (fun u => (integrable_shift_mul hg hg u).aestronglyMeasurable)
    (fun u => Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))
    ((integrable_abs_window hg).mul_const M)
    (Filter.Eventually.of_forall fun w => by
      have := hg.smooth.continuous; fun_prop)

lemma continuous_cross (hg : IsWindow y g) (hh : IsWindow y h) : Continuous (fun u => RH.ConnectWeil.crossAutocorr g h u) := by
  obtain ⟨M, hM0, hM⟩ := window_bound hh
  unfold RH.ConnectWeil.crossAutocorr
  refine continuous_of_dominated (bound := fun w => |g w| * M)
    (fun u => (integrable_shift_mul hg hh u).aestronglyMeasurable)
    (fun u => Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))
    ((integrable_abs_window hg).mul_const M)
    (Filter.Eventually.of_forall fun w => by
      have := hh.smooth.continuous; fun_prop)

/-- `|k(τ)| ≤ |k(0)| + |k(3)| + 6 + 2√τ` on `τ ≥ 0`. -/
theorem abs_archKernel_le {τ : ℝ} (hτ : 0 ≤ τ) :
    |archKernel τ| ≤ (|archKernel 0| + |archKernel 3| + 6) + 2 * Real.sqrt τ := by
  have hlow : archKernel 0 ≤ archKernel τ := RH.Thesis.Golden.archKernel_mono le_rfl hτ
  have hsq : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hup : archKernel τ ≤ |archKernel 3| + 6 + 2 * Real.sqrt τ := by
    by_cases h3 : τ ≤ 3
    · have := RH.Thesis.Golden.archKernel_mono hτ h3
      have := le_abs_self (archKernel 3)
      linarith
    · have h3' : 3 ≤ τ := by linarith
      have hk := RH.Plans.DigammaFix.ArchLogSharp.archKernel_le_log_sharp h3'
      have hτpos : 0 < τ := by linarith
      have hlog1 : Real.log (τ / (2 * Real.pi)) ≤ Real.log τ := by
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_three]
      have hlog2 : Real.log τ ≤ τ ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hτ (by norm_num)
      rw [← Real.sqrt_eq_rpow] at hlog2
      have h17 : 17 / τ ≤ 6 := by rw [div_le_iff₀ hτpos]; linarith
      have := abs_nonneg (archKernel 3)
      linarith
  rw [abs_le]
  constructor
  · have := neg_abs_le (archKernel 0)
    have := abs_nonneg (archKernel 3)
    linarith
  · have := abs_nonneg (archKernel 0)
    linarith

/-- The decay of a window's transform, `|ĝ(r)| ≤ C (1 + |r|)^{-3}` (sealed `RH.FreeItems.cosTransform_decay`), in the form
`ĝ(r)² ≤ C² (1 + r²)⁻¹ (1 + |r|)^{-1}`-type use: `|ĝ(r)| (1 + |r|)^3 ≤ C`. -/
lemma cosTransform_decay' (hg : IsWindow y g) :
    Continuous (cosTransform g) ∧ ∃ C, 0 ≤ C ∧ ∀ r, |cosTransform g r| * (1 + |r|) ^ 3 ≤ C :=
  RH.FreeItems.cosTransform_decay hg.smooth (RH.Thesis.CC.window_hasCompactSupport hg)

/-! ## Part A, step 2: continuity of the Weil form under dilation at `λ = 1` -/

open Filter Topology

/-- `|ĝ(u)| ≤ C/(1+u)³`, `u ≥ 0`, gives `ĝ(u)² (a + b(1+u)) ≤ C²(a + b)(1 + u²)⁻¹` for `a, b ≥ 0`. -/
lemma sq_decay_bound {G : ℝ → ℝ} {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : ∀ r, |G r| * (1 + |r|) ^ 3 ≤ C) {u : ℝ} (hu : 0 ≤ u) :
    G u ^ 2 * (a + b * (1 + u)) ≤ C ^ 2 * (a + b) * (1 + u ^ 2)⁻¹ := by
  have h1 : 0 < 1 + u := by linarith
  have hg := hG u
  rw [abs_of_nonneg hu] at hg
  have hgu : |G u| ≤ C / (1 + u) ^ 3 := by rw [le_div_iff₀ (by positivity)]; exact hg
  have hsq : G u ^ 2 ≤ C ^ 2 / ((1 + u) ^ 3) ^ 2 := by
    rw [← sq_abs]
    calc |G u| ^ 2 ≤ (C / (1 + u) ^ 3) ^ 2 := by gcongr
      _ = C ^ 2 / ((1 + u) ^ 3) ^ 2 := by rw [div_pow]
  have hpow : 1 + u ^ 2 ≤ (1 + u) ^ 5 := by nlinarith [sq_nonneg u, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5]
  have hab : a + b * (1 + u) ≤ (a + b) * (1 + u) := by nlinarith
  have hprod : G u ^ 2 * (a + b * (1 + u)) ≤ C ^ 2 / ((1 + u) ^ 3) ^ 2 * ((a + b) * (1 + u)) :=
    mul_le_mul hsq hab (by positivity) (by positivity)
  have he : C ^ 2 / ((1 + u) ^ 3) ^ 2 * ((a + b) * (1 + u)) = C ^ 2 * (a + b) / (1 + u) ^ 5 := by
    field_simp
  have hlast : C ^ 2 * (a + b) / (1 + u) ^ 5 ≤ C ^ 2 * (a + b) * (1 + u ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  linarith

lemma continuousAt_moment (hg : IsWindow y g) :
    ContinuousAt (fun lam => RH.Thesis.Fib.moment lam g) 1 := by
  unfold RH.Thesis.Fib.moment
  have hgc := hg.smooth.continuous
  refine continuousAt_of_dominated (bound := fun w => |g w| * Real.exp |w|) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun lam => (by fun_prop : Continuous fun w : ℝ =>
      g w * Real.exp (-(lam * w) / 2)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)] with lam hl
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have h1 : |lam * w| ≤ 2 * |w| := by rw [abs_mul]; nlinarith [abs_nonneg w, abs_lt.mpr ⟨hl.1, hl.2⟩]
    have := neg_abs_le (lam * w)
    linarith
  · have := (RH.Thesis.CC.integrable_mul_cont hg (f := fun w => Real.exp |w|) (by fun_prop)).abs
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [abs_mul, Real.abs_exp]
  · exact Filter.Eventually.of_forall fun w => by fun_prop

lemma continuousAt_archDil (hg : IsWindow y g) :
    ContinuousAt (fun lam => ∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel (u / lam)) 1 := by
  obtain ⟨hgc, C, hC0, hC⟩ := cosTransform_decay' hg
  set K₁ := |archKernel 0| + |archKernel 3| + 6 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hk := RH.ArchEnclosure.continuous_archKernel
  refine continuousAt_of_dominated
    (bound := fun u => C ^ 2 * ((|archKernel 0| + K₁) + 2) * (1 + u ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)] with lam hl
    have hl0 : lam ≠ 0 := by linarith [hl.1]
    exact ((hgc.pow 2).mul (hk.comp (continuous_id.div_const lam))).aestronglyMeasurable.restrict
  · filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)] with lam hl
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu0 : 0 ≤ u := le_of_lt hu
    have hl0 : 0 < lam := by linarith [hl.1]
    have hq0 : 0 ≤ u / lam := div_nonneg hu0 hl0.le
    have hq2 : u / lam ≤ 2 * u := by rw [div_le_iff₀ hl0]; nlinarith [hl.1]
    have hlo := RH.Thesis.Golden.archKernel_mono le_rfl hq0
    have hhi := RH.Thesis.Golden.archKernel_mono hq0 hq2
    have h2u := abs_archKernel_le (τ := 2 * u) (by linarith)
    have hsq2 : Real.sqrt (2 * u) ≤ 1 + u := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg u]
    have hkb : |archKernel (u / lam)| ≤ (|archKernel 0| + K₁) + 2 * (1 + u) := by
      rw [abs_le]; constructor
      · have := neg_abs_le (archKernel 0); nlinarith [abs_nonneg (archKernel 0)]
      · have := le_abs_self (archKernel (2 * u)); nlinarith [abs_nonneg (archKernel 0)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc cosTransform g u ^ 2 * |archKernel (u / lam)|
        ≤ cosTransform g u ^ 2 * ((|archKernel 0| + K₁) + 2 * (1 + u)) := by gcongr
      _ ≤ C ^ 2 * ((|archKernel 0| + K₁) + 2) * (1 + u ^ 2)⁻¹ :=
        sq_decay_bound hC0 (by positivity) (by norm_num) hC hu0
  · exact (integrable_inv_one_add_sq.const_mul _).integrableOn
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun u _ => ?_
    exact continuousAt_const.mul (hk.continuousAt.comp
      (continuousAt_const.div continuousAt_id one_ne_zero))

lemma continuousAt_combAt (hg : IsWindow y g) (x : ℝ) :
    ContinuousAt (fun lam => RH.Thesis.Fib.combAt lam x g) 1 := by
  unfold RH.Thesis.Fib.combAt
  have hA := continuous_autocorr hg
  exact tendsto_finsetSum _ (fun n _ =>
    continuousAt_const.mul (hA.continuousAt.comp (continuousAt_const.div continuousAt_id one_ne_zero)))

/-- **`W_x(g(·/λ)) → W_x(g)` as `λ → 1`** (sealed `RH.Hammer.WidenHammer.weilForm_dilate`). -/
theorem tendsto_weilForm_dil (hg : IsWindow y g) (x : ℝ) :
    Tendsto (fun lam => weilForm x (dil lam g)) (𝓝 1) (𝓝 (weilForm x g)) := by
  set F : ℝ → ℝ := fun lam => 2 * (lam * RH.Thesis.Fib.moment lam g) ^ 2 +
      1 / Real.pi * (lam * ∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel (u / lam)) -
      2 * (lam * RH.Thesis.Fib.combAt lam x g) with hF
  have hFc : ContinuousAt F 1 := by
    have h1 := continuousAt_moment hg
    have h2 := continuousAt_archDil hg
    have h3 := continuousAt_combAt hg x
    exact ((continuousAt_const.mul ((continuousAt_id.mul h1).pow 2)).add
      (continuousAt_const.mul (continuousAt_id.mul h2))).sub (continuousAt_const.mul (continuousAt_id.mul h3))
  have hF1 : F 1 = weilForm x g := by
    have := RH.Hammer.WidenHammer.weilForm_dilate x g (lam := 1) one_pos
    simp only [div_one] at this
    simp only [hF, div_one]
    exact this.symm
  have hev : ∀ᶠ lam in 𝓝 (1 : ℝ), weilForm x (dil lam g) = F lam := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hl
    exact RH.Hammer.WidenHammer.weilForm_dilate x g hl
  rw [← hF1]
  exact (hFc.tendsto).congr' (hev.mono fun _ h => h.symm)

/-- `M₀(g(·/λ)) = |λ| M_λ(g)`, `λ ≠ 0`. -/
lemma poleMoment_dil (g : ℝ → ℝ) {lam : ℝ} (hl : lam ≠ 0) :
    poleMoment (dil lam g) = |lam| * RH.Thesis.Fib.moment lam g := by
  unfold poleMoment dil RH.Thesis.Fib.moment
  have := MeasureTheory.Measure.integral_comp_div (fun v => g v * Real.exp (-(lam * v) / 2)) lam
  rw [smul_eq_mul] at this
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [mul_div_cancel₀ w hl]

lemma tendsto_poleMoment_dil (hg : IsWindow y g) :
    Tendsto (fun lam => poleMoment (dil lam g)) (𝓝 1) (𝓝 (poleMoment g)) := by
  have h : Tendsto (fun lam => |lam| * RH.Thesis.Fib.moment lam g) (𝓝 1)
      (𝓝 (|(1 : ℝ)| * RH.Thesis.Fib.moment 1 g)) :=
    (continuous_abs.continuousAt.mul (continuousAt_moment hg)).tendsto
  have he : |(1 : ℝ)| * RH.Thesis.Fib.moment 1 g = poleMoment g := by
    simp only [abs_one, one_mul, RH.Thesis.Fib.moment, poleMoment]
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
  exact (poleMoment_dil g (ne_of_gt hlam)).symm

/-- `|G(u)| ≤ C/(1+u)³`, `u ≥ 0`, gives `|G(u)| (a + b(1+u)) ≤ C(a + b)(1 + u²)⁻¹` for `a, b ≥ 0`. -/
lemma abs_decay_bound {G : ℝ → ℝ} {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : ∀ r, |G r| * (1 + |r|) ^ 3 ≤ C) {u : ℝ} (hu : 0 ≤ u) :
    |G u| * (a + b * (1 + u)) ≤ C * (a + b) * (1 + u ^ 2)⁻¹ := by
  have h1 : 0 < 1 + u := by linarith
  have hg := hG u
  rw [abs_of_nonneg hu] at hg
  have hgu : |G u| ≤ C / (1 + u) ^ 3 := by rw [le_div_iff₀ (by positivity)]; exact hg
  have hab : a + b * (1 + u) ≤ (a + b) * (1 + u) := by nlinarith
  have hpow : 1 + u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
  have hprod : |G u| * (a + b * (1 + u)) ≤ C / (1 + u) ^ 3 * ((a + b) * (1 + u)) :=
    mul_le_mul hgu hab (by positivity) (by positivity)
  have he : C / (1 + u) ^ 3 * ((a + b) * (1 + u)) = C * (a + b) / (1 + u) ^ 2 := by field_simp
  have hlast : C * (a + b) / (1 + u) ^ 2 ≤ C * (a + b) * (1 + u ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  linarith

lemma continuousAt_cross_dil_left (hg : IsWindow y g) (hh : IsWindow y h) (u : ℝ) :
    ContinuousAt (fun lam => RH.ConnectWeil.crossAutocorr (dil lam g) h u) 1 := by
  obtain ⟨M, hM0, hM⟩ := window_bound hg
  unfold RH.ConnectWeil.crossAutocorr dil
  have hgc := hg.smooth.continuous
  have hhc := hh.smooth.continuous
  refine continuousAt_of_dominated (bound := fun w => M * |h (w + u)|) ?_ ?_ ?_ ?_
  · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hl
    have hl0 : lam ≠ 0 := ne_of_gt hl
    exact ((hgc.comp (continuous_id.div_const lam)).mul (hhc.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun lam => Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  · have := (RH.Thesis.CC.integrable_mul_cont hh (f := fun _ => (1 : ℝ)) continuous_const).abs.comp_add_right u
    refine (this.const_mul M).congr (Filter.Eventually.of_forall fun w => ?_)
    simp
  · exact Filter.Eventually.of_forall fun w =>
      (hgc.continuousAt.comp (continuousAt_const.div continuousAt_id one_ne_zero)).mul continuousAt_const

lemma continuousAt_cross_dil_right (hg : IsWindow y g) (hh : IsWindow y h) (u : ℝ) :
    ContinuousAt (fun lam => RH.ConnectWeil.crossAutocorr h (dil lam g) u) 1 := by
  obtain ⟨M, hM0, hM⟩ := window_bound hg
  unfold RH.ConnectWeil.crossAutocorr dil
  have hgc := hg.smooth.continuous
  have hhc := hh.smooth.continuous
  refine continuousAt_of_dominated (bound := fun w => |h w| * M) ?_ ?_ ?_ ?_
  · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hl
    have hl0 : lam ≠ 0 := ne_of_gt hl
    exact (hhc.mul (hgc.comp ((continuous_id.add continuous_const).div_const lam))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun lam => Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  · exact (integrable_abs_window hh).mul_const M
  · exact Filter.Eventually.of_forall fun w =>
      continuousAt_const.mul (hgc.continuousAt.comp (continuousAt_const.div continuousAt_id one_ne_zero))

lemma continuousAt_archCross_dil (hg : IsWindow y g) (hh : IsWindow y h) :
    ContinuousAt (fun lam => ∫ u in Ioi (0 : ℝ), cosTransform (dil lam g) u * cosTransform h u * archKernel u) 1 := by
  obtain ⟨hgc, Cg, hCg0, hCg⟩ := cosTransform_decay' hg
  obtain ⟨hhc, Ch, hCh0, hCh⟩ := cosTransform_decay' hh
  have hk := RH.ArchEnclosure.continuous_archKernel
  set K₁ := |archKernel 0| + |archKernel 3| + 6 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hgb : ∀ r, |cosTransform g r| ≤ Cg := fun r => by
    have := hCg r
    have h1 : 1 ≤ (1 + |r|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg r])
    nlinarith [abs_nonneg (cosTransform g r)]
  have hdil : ∀ lam, 0 < lam → ∀ u, cosTransform (dil lam g) u = lam * cosTransform g (lam * u) :=
    fun lam hl u => RH.Thesis.Golden.cosTransform_dilate g hl u
  refine continuousAt_of_dominated (bound := fun u => 2 * Cg * (Ch * (K₁ + 2) * (1 + u ^ 2)⁻¹)) ?_ ?_ ?_ ?_
  · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hl
    have : (fun u => cosTransform (dil lam g) u * cosTransform h u * archKernel u)
        = fun u => lam * cosTransform g (lam * u) * cosTransform h u * archKernel u := by
      funext u; rw [hdil lam hl u]
    rw [this]
    exact ((((continuous_const.mul (hgc.comp (continuous_const.mul continuous_id))).mul hhc).mul hk)).aestronglyMeasurable.restrict
  · filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)] with lam hl
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu0 : 0 ≤ u := le_of_lt hu
    rw [hdil lam hl.1 u, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hl.1]
    have hku := abs_archKernel_le hu0
    have hsq : Real.sqrt u ≤ 1 + u := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg u]
    have hk2 : |archKernel u| ≤ K₁ + 2 * (1 + u) := by linarith
    have hhd := abs_decay_bound (G := cosTransform h) hCh0 hK₁0 (by norm_num : (0 : ℝ) ≤ 2) hCh hu0
    have hhk : |cosTransform h u| * |archKernel u| ≤ Ch * (K₁ + 2) * (1 + u ^ 2)⁻¹ :=
      (mul_le_mul_of_nonneg_left hk2 (abs_nonneg _)).trans hhd
    have hg1 := hgb (lam * u)
    calc lam * |cosTransform g (lam * u)| * |cosTransform h u| * |archKernel u|
        = lam * |cosTransform g (lam * u)| * (|cosTransform h u| * |archKernel u|) := by ring
      _ ≤ 2 * Cg * (Ch * (K₁ + 2) * (1 + u ^ 2)⁻¹) := by
          apply mul_le_mul _ hhk (by positivity) (by positivity)
          nlinarith [abs_nonneg (cosTransform g (lam * u)), hl.2]
  · exact (integrable_inv_one_add_sq.const_mul _ |>.const_mul _).integrableOn
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun u _ => ?_
    have hev : (fun lam => cosTransform (dil lam g) u * cosTransform h u * archKernel u)
        =ᶠ[𝓝 1] fun lam => lam * cosTransform g (lam * u) * cosTransform h u * archKernel u := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with lam hl
      rw [hdil lam hl u]
    refine ContinuousAt.congr ?_ hev.symm
    exact ((continuousAt_id.mul (hgc.continuousAt.comp (continuousAt_id.mul continuousAt_const))).mul
      continuousAt_const).mul continuousAt_const

/-- `B_x(g(·/λ), h) → B_x(g, h)` as `λ → 1`. -/
theorem tendsto_weilB_dil (hg : IsWindow y g) (hh : IsWindow y h) (x : ℝ) :
    Tendsto (fun lam => weilB x (dil lam g) h) (𝓝 1) (𝓝 (weilB x g h)) := by
  unfold weilB
  have h1 := tendsto_poleMoment_dil hg
  have h2 := continuousAt_archCross_dil hg hh
  have hd1 : dil 1 g = g := by funext w; simp [dil]
  have h3 : ContinuousAt (fun lam => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) *
      (RH.ConnectWeil.crossAutocorr (dil lam g) h (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr h (dil lam g) (Real.log (n : ℝ)))) 1 :=
    tendsto_finsetSum _ (fun n _ => continuousAt_const.mul
      ((continuousAt_cross_dil_left hg hh _).add (continuousAt_cross_dil_right hg hh _)))
  have h2' := h2.tendsto
  have h3' := h3.tendsto
  simp only [hd1] at h2' h3'
  exact ((h1.const_mul 2).mul_const _).add (h2'.const_mul _) |>.sub h3'

/-! ## Part A, step 3: a photon-carrying window, and positivity at the critical level -/

/-- A window of level 2 with nonzero pole moment: a symmetric bump. -/
theorem exists_photon_window : ∃ φ : ℝ → ℝ, IsWindow 2 φ ∧ poleMoment φ ≠ 0 := by
  have hr : (0 : ℝ) < Real.log 2 / 4 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  let b : ContDiffBump (0 : ℝ) := ⟨Real.log 2 / 8, Real.log 2 / 4, by linarith, by linarith⟩
  refine ⟨fun w => b w + b (-w), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact b.contDiff.add (b.contDiff.comp contDiff_neg)
  · intro w; simp only [neg_neg]; ring
  · intro w hw
    have h1 : b.rOut ≤ dist w 0 := by
      show Real.log 2 / 4 ≤ dist w 0
      rw [Real.dist_eq, sub_zero]; linarith
    have h2 : b.rOut ≤ dist (-w) 0 := by
      show Real.log 2 / 4 ≤ dist (-w) 0
      rw [Real.dist_eq, sub_zero, abs_neg]; linarith
    simp only [b.zero_of_le_dist h1, b.zero_of_le_dist h2, add_zero]
  · apply ne_of_gt
    unfold poleMoment
    have hcs : HasCompactSupport (fun w => (b w + b (-w)) * Real.exp (-w / 2)) := by
      refine HasCompactSupport.mul_right ?_
      exact (b.hasCompactSupport).add (b.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ))
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_ hcs ?_ ?_
    · exact ((b.continuous).add (b.continuous.comp continuous_neg)).mul (by fun_prop)
    · intro w; exact mul_nonneg (add_nonneg b.nonneg b.nonneg) (Real.exp_pos _).le
    · have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
      simp [h0]

/-- **Positivity at the critical level itself.** If `W_n ≥ 0` on photon-free windows of every level in `[n, y*)` and at
level `n`, then also at level `y*`: dilate a level-`y*` window to level `y*^λ < y*`, correct its pole moment with a fixed
photon-carrying window, and let `λ → 1`. -/
theorem posAt_critical {n : ℕ} (hn : 2 ≤ n) {ystar : ℝ} (hle : (n : ℝ) ≤ ystar) (hPF : PosAt n n)
    (hbelow : ∀ y, (n : ℝ) ≤ y → y < ystar → PosAt n y) : PosAt n ystar := by
  intro g hg hgM
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [← heq] at hg; exact hPF g hg hgM
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hy1 : 1 < ystar := by linarith
  obtain ⟨φ, hφ2, hφM⟩ := exists_photon_window
  set l0 := Real.log n / Real.log ystar with hl0
  have hlogy : 0 < Real.log ystar := Real.log_pos hy1
  have hl0lt : l0 < 1 := by
    rw [hl0, div_lt_one hlogy]; exact Real.log_lt_log (by linarith) hlt
  have hl0pos : 0 < l0 := by
    rw [hl0]; exact div_pos (Real.log_pos (by linarith)) hlogy
  set c : ℝ → ℝ := fun lam => poleMoment (dil lam g) / poleMoment φ with hc
  set R : ℝ → ℝ := fun lam => weilForm n (dil lam g) + 2 * (-c lam) * weilB n (dil lam g) φ
      + (-c lam) ^ 2 * weilForm n φ with hR
  -- the limit of the right side is `W_n(g)`
  have hcl : Tendsto c (𝓝 1) (𝓝 0) := by
    have := (tendsto_poleMoment_dil hg).div_const (poleMoment φ)
    rw [hgM, zero_div] at this; exact this
  have hRl : Tendsto R (𝓝 1) (𝓝 (weilForm n g)) := by
    have hφy : IsWindow ystar φ := isWindow_mono (by norm_num) (by linarith) hφ2
    have h1 := tendsto_weilForm_dil hg (n : ℝ)
    have h2 := tendsto_weilB_dil hg hφy (n : ℝ)
    have := (h1.add ((hcl.neg.const_mul 2).mul h2)).add ((hcl.neg.pow 2).mul_const (weilForm n φ))
    simp only [neg_zero, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at this
    exact this
  -- eventually (from the left) the right side is a Weil form of a photon-free window of a level in `(n, y*)`
  have hev : ∀ᶠ lam in 𝓝[<] (1 : ℝ), 0 ≤ R lam := by
    filter_upwards [Ioo_mem_nhdsLT hl0lt] with lam hl
    have hlpos : 0 < lam := lt_trans hl0pos hl.1
    have hyl : (n : ℝ) < ystar ^ lam := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < n), ← Real.exp_log (by positivity : (0 : ℝ) < ystar ^ lam),
        Real.log_rpow (by linarith)]
      apply Real.exp_lt_exp.mpr
      have := hl.1
      rw [hl0, div_lt_iff₀ hlogy] at this
      linarith
    have hyl2 : ystar ^ lam < ystar := by
      have := Real.rpow_lt_rpow_of_exponent_lt hy1 hl.2
      rwa [Real.rpow_one] at this
    have hdw : IsWindow (ystar ^ lam) (dil lam g) := dil_window hy1 hlpos hg
    have hφw : IsWindow (ystar ^ lam) φ := isWindow_mono (by norm_num) (by linarith) hφ2
    have hpos := hbelow (ystar ^ lam) hyl.le hyl2 _ (isWindow_add hdw hφw (-c lam))
      (by rw [poleMoment_add hdw hφw, hc]; field_simp; ring)
    rw [weilForm_add (n : ℝ) hdw hφw (-c lam)] at hpos
    exact hpos
  exact ge_of_tendsto (hRl.mono_left nhdsWithin_le_nhds) hev

/-- **The critical level, closed.** If RH fails there are `n ≥ 2` and `y* ∈ [n, n + 1]` with `W_n ≥ 0` on photon-free windows
of every level in `[n, y*]` (the critical level included) and failing at every level `> y*`. -/
theorem critical_level_closed (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y ≤ ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) := by
  obtain ⟨n, hn, hPF, ystar, h1, h2, h3, h4⟩ := critical_level hRH
  refine ⟨n, hn, ystar, h1, h2, fun y hy hy' => ?_, h4⟩
  rcases eq_or_lt_of_le hy' with heq | hlt
  · rw [heq]; exact posAt_critical hn h1 hPF h3
  · exact h3 y hy hlt


/-! ## Part A, step 4: uniform estimates under dilation -/

section InfZero

variable {f φ : ℝ → ℝ}

/-- The archimedean energy above the constant `k(0)`: `E(g) = (1/π)∫₀^∞ ĝ² k − k(0) ∫ g²` (`= (1/π)∫₀^∞ ĝ² (k − k(0))`). -/
noncomputable def excessEnergy (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) - archKernel 0 * ∫ w, g w ^ 2

lemma integrableOn_sq (hg : IsWindow y g) : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi 0) := by
  obtain ⟨hgc, C, hC0, hC⟩ := cosTransform_decay' hg
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (C ^ 2)).integrableOn
    (hgc.pow 2).aestronglyMeasurable.restrict ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun u hu => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := sq_decay_bound (a := 1) (b := 0) hC0 zero_le_one le_rfl hC (le_of_lt hu)
  simpa using this

lemma integral_sq_spectral (hg : IsWindow y g) :
    (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2) = ∫ w, g w ^ 2 := by
  rw [RH.Thesis.CC.plancherel_window hg]
  have := Real.pi_pos
  field_simp

lemma abs_autocorr_window_le (hg : IsWindow y g) (u : ℝ) : |autocorr g u| ≤ ∫ w, g w ^ 2 := by
  rw [RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hg u, ← integral_sq_spectral hg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrableOn_sq hg) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun τ _ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)

lemma combWeight_nonneg (x : ℝ) : 0 ≤ RH.Thesis.Fib.combWeight x :=
  Finset.sum_nonneg fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

lemma abs_primeComb_window_le (hg : IsWindow y g) (x : ℝ) :
    |primeComb x g| ≤ RH.Thesis.Fib.combWeight x * ∫ w, g w ^ 2 := by
  unfold primeComb RH.Thesis.Fib.combWeight
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have hΛ : 0 ≤ Λ m / Real.sqrt (m : ℝ) := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg hΛ]
  exact mul_le_mul_of_nonneg_left (abs_autocorr_window_le hg _) hΛ

lemma excessEnergy_nonneg (hg : IsWindow y g) : 0 ≤ excessEnergy g := by
  have hmono : (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel 0)
      ≤ ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
    refine setIntegral_mono_on ((integrableOn_sq hg).mul_const _) (RH.Bet.integrableOn_sq_arch hg)
      measurableSet_Ioi fun τ hτ => ?_
    exact mul_le_mul_of_nonneg_left (RH.Thesis.Golden.archKernel_mono le_rfl (le_of_lt hτ)) (sq_nonneg _)
  rw [integral_mul_const] at hmono
  unfold excessEnergy
  rw [← integral_sq_spectral hg]
  have hpi : 0 < 1 / Real.pi := by positivity
  have := mul_le_mul_of_nonneg_left hmono hpi.le
  linarith

/-- On photon-free windows, `W_x(g) ≥ (k(0) − 2 S(x)) ∫ g²`, `S(x) = Σ_{n ≤ x} Λ(n)/√n`. -/
lemma weilForm_lower (hg : IsWindow y g) (hgM : poleMoment g = 0) (x : ℝ) :
    (archKernel 0 - 2 * RH.Thesis.Fib.combWeight x) * (∫ w, g w ^ 2) ≤ weilForm x g := by
  have hE := excessEnergy_nonneg hg
  have hC := (abs_le.mp (abs_primeComb_window_le hg x)).2
  unfold excessEnergy at hE
  unfold weilForm
  rw [hgM]
  nlinarith

/-- On photon-free windows, `E(g) ≤ W_x(g) + (2 S(x) − k(0)) ∫ g²`. -/
lemma excessEnergy_le (hg : IsWindow y g) (hgM : poleMoment g = 0) (x : ℝ) :
    excessEnergy g ≤ weilForm x g + (2 * RH.Thesis.Fib.combWeight x - archKernel 0) * ∫ w, g w ^ 2 := by
  have hC := (abs_le.mp (abs_primeComb_window_le hg x)).2
  unfold excessEnergy
  unfold weilForm
  rw [hgM]
  nlinarith

/-- `|cos(τv) − cos(τu)| ≤ T|v − u| + 2 (k(τ) − k(0))/(k(T) − k(0))` for `τ ≥ 0`, when `k(T) > k(0)`. -/
lemma abs_cos_sub_le_gap {T : ℝ} (hT : 0 < T) (hD : archKernel 0 < archKernel T) {τ : ℝ} (hτ : 0 ≤ τ)
    (u v : ℝ) :
    |Real.cos (τ * v) - Real.cos (τ * u)|
      ≤ T * |v - u| + 2 * ((archKernel τ - archKernel 0) / (archKernel T - archKernel 0)) := by
  have hD' : 0 < archKernel T - archKernel 0 := by linarith
  have hk0 : 0 ≤ archKernel τ - archKernel 0 := by linarith [RH.Thesis.Golden.archKernel_mono le_rfl hτ]
  by_cases hτT : τ ≤ T
  · have h1 := Real.abs_cos_sub_cos_le (τ * v) (τ * u)
    have h2 : |τ * v - τ * u| ≤ T * |v - u| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hτ]; exact mul_le_mul_of_nonneg_right hτT (abs_nonneg _)
    have h3 : 0 ≤ 2 * ((archKernel τ - archKernel 0) / (archKernel T - archKernel 0)) := by positivity
    linarith
  · have hkT : archKernel T ≤ archKernel τ := RH.Thesis.Golden.archKernel_mono hT.le (le_of_lt (not_le.mp hτT))
    have h1 : 1 ≤ (archKernel τ - archKernel 0) / (archKernel T - archKernel 0) := by
      rw [le_div_iff₀ hD']; linarith
    have h2 : |Real.cos (τ * v) - Real.cos (τ * u)| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.neg_one_le_cos (τ * v), Real.cos_le_one (τ * v),
        Real.neg_one_le_cos (τ * u), Real.cos_le_one (τ * u)]
    have h3 : 0 ≤ T * |v - u| := by positivity
    linarith

/-- **The autocorrelation is Lipschitz up to the energy**: `|A_g(v) − A_g(u)| ≤ T|v − u| ∫ g² + 2 E(g)/(k(T) − k(0))`. -/
lemma abs_autocorr_sub_le_gap (hg : IsWindow y g) {T : ℝ} (hT : 0 < T) (hD : archKernel 0 < archKernel T)
    (u v : ℝ) :
    |autocorr g v - autocorr g u|
      ≤ T * |v - u| * (∫ w, g w ^ 2) + 2 / (archKernel T - archKernel 0) * excessEnergy g := by
  have hD' : 0 < archKernel T - archKernel 0 := by linarith
  have hsq := integrableOn_sq hg
  have hsk := RH.Bet.integrableOn_sq_arch hg
  obtain ⟨hgc, -⟩ := cosTransform_decay' hg
  have hcosI : ∀ s, IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * s)) (Ioi 0) := fun s =>
    hsq.mono' ((hgc.pow 2).mul (by fun_prop : Continuous fun τ : ℝ => Real.cos (τ * s))).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun τ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _))
  have hG : IntegrableOn (fun τ => (T * |v - u| - 2 / (archKernel T - archKernel 0) * archKernel 0) *
      cosTransform g τ ^ 2 + 2 / (archKernel T - archKernel 0) * (cosTransform g τ ^ 2 * archKernel τ)) (Ioi 0) :=
    (hsq.const_mul _).add (hsk.const_mul _)
  have hbound : ∀ τ ∈ Ioi (0 : ℝ),
      ‖cosTransform g τ ^ 2 * Real.cos (τ * v) - cosTransform g τ ^ 2 * Real.cos (τ * u)‖
      ≤ (T * |v - u| - 2 / (archKernel T - archKernel 0) * archKernel 0) * cosTransform g τ ^ 2
        + 2 / (archKernel T - archKernel 0) * (cosTransform g τ ^ 2 * archKernel τ) := by
    intro τ hτ
    have hc := abs_cos_sub_le_gap hT hD (le_of_lt hτ) u v
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h2 := mul_le_mul_of_nonneg_left hc (sq_nonneg (cosTransform g τ))
    calc _ ≤ _ := h2
      _ = _ := by ring
  have hint := norm_integral_le_of_norm_le hG
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hbound))
  rw [integral_sub (hcosI v) (hcosI u), integral_add (hsq.const_mul _) (hsk.const_mul _),
    integral_const_mul, integral_const_mul, Real.norm_eq_abs] at hint
  rw [RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hg v, RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hg u,
    ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  unfold excessEnergy
  rw [← integral_sq_spectral hg]
  have hpi : 0 < 1 / Real.pi := by positivity
  have := mul_le_mul_of_nonneg_left hint hpi.le
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **Kernel modulus under dilation**: `k(σ/λ) − k(σ) ≤ ε` for all `σ ≥ 0`, once `λ < 1` is close to `1`
(the sealed `|k(τ) − log(τ/2π)| ≤ 17/τ` for `τ ≥ 3`, uniform continuity of `k` below). -/
lemma kernel_modulus {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam in 𝓝[<] (1 : ℝ), ∀ σ, 0 ≤ σ → archKernel (σ / lam) - archKernel σ ≤ ε := by
  set T₀ : ℝ := max 3 (68 / ε) with hT₀
  have hT₀3 : 3 ≤ T₀ := le_max_left _ _
  have hT₀e : 68 / ε ≤ T₀ := le_max_right _ _
  have hT₀pos : 0 < T₀ := by linarith
  have huc : UniformContinuousOn archKernel (Icc 0 (2 * T₀)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous RH.ArchEnclosure.continuous_archKernel.continuousOn
  obtain ⟨δ, hδ, hδk⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h2 : Real.exp (-(ε / 2)) < 1 := (Real.exp_lt_exp.mpr (by linarith : -(ε / 2) < 0)).trans_eq Real.exp_zero
  have h3 : T₀ / (T₀ + δ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  filter_upwards [Ioo_mem_nhdsLT h1, Ioo_mem_nhdsLT h2, Ioo_mem_nhdsLT h3] with lam hl1 hl2 hl3 σ hσ
  have hl0 : 0 < lam := by linarith [hl1.1]
  have hσl : σ ≤ σ / lam := by rw [le_div_iff₀ hl0]; nlinarith [hl1.2]
  by_cases hσT : σ ≤ T₀
  · have hσ2 : σ / lam ≤ 2 * T₀ := by rw [div_le_iff₀ hl0]; nlinarith [hl1.1]
    have hdist : dist (σ / lam) σ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      have h := hl3.1
      rw [div_lt_iff₀ (by linarith)] at h
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hl0]
      nlinarith
    have := hδk (σ / lam) ⟨by positivity, hσ2⟩ σ ⟨hσ, by linarith⟩ hdist
    rw [Real.dist_eq] at this
    linarith [le_abs_self (archKernel (σ / lam) - archKernel σ)]
  · have hσT' : T₀ < σ := not_le.mp hσT
    have hσ3 : 3 ≤ σ := by linarith
    have hσ3' : 3 ≤ σ / lam := le_trans hσ3 hσl
    have hA := RH.Plans.DigammaFix.ArchLogSharp.abs_archKernel_sub_log_le hσ3'
    have hB := RH.Plans.DigammaFix.ArchLogSharp.abs_archKernel_sub_log_le hσ3
    have hσpos : 0 < σ := by linarith
    have hlog : Real.log (σ / lam / (2 * Real.pi)) = Real.log (σ / (2 * Real.pi)) - Real.log lam := by
      rw [div_div, mul_comm lam, ← div_div, Real.log_div (by positivity) (ne_of_gt hl0)]
    have hloglam : -Real.log lam ≤ ε / 2 := by
      have := Real.log_lt_log (Real.exp_pos _) hl2.1
      rw [Real.log_exp] at this; linarith
    have h17a : 17 / (σ / lam) ≤ 17 / σ := div_le_div_of_nonneg_left (by norm_num) hσpos hσl
    have h17b : 17 / σ ≤ ε / 4 := by
      rw [div_le_iff₀ hσpos]
      have h68 : 68 / ε < σ := lt_of_le_of_lt hT₀e hσT'
      rw [div_lt_iff₀ hε] at h68; linarith
    rw [abs_le] at hA hB
    rw [hlog] at hA
    linarith [hA.2, hB.1]

/-- **Drift of the pole moment under dilation**: for a photon-free window of level `y`,
`|M₀(g(·/λ))| ≤ e^{log y/4} (1 − λ)(log y/2) ∫|g|` (when `(1 − λ) log y/2 ≤ 1`). -/
lemma abs_poleMoment_dil_le (hg : IsWindow y g) (hgM : poleMoment g = 0) {lam : ℝ} (hl0 : 0 < lam)
    (hl1 : lam ≤ 1) (hsmall : (1 - lam) * (Real.log y / 2) ≤ 1) :
    |poleMoment (dil lam g)|
      ≤ Real.exp (Real.log y / 4) * ((1 - lam) * (Real.log y / 2)) * ∫ w, |g w| := by
  rw [poleMoment_dil g (ne_of_gt hl0), abs_mul, abs_abs, abs_of_pos hl0]
  have h1 := RH.Thesis.CC.integrable_mul_cont hg (f := fun w => Real.exp (-(lam * w) / 2)) (by fun_prop)
  have h2 := RH.Thesis.CC.integrable_mul_cont hg (f := fun w => Real.exp (-w / 2)) (by fun_prop)
  have hm : RH.Thesis.Fib.moment lam g = ∫ w, g w * (Real.exp (-(lam * w) / 2) - Real.exp (-w / 2)) := by
    unfold RH.Thesis.Fib.moment
    have e : poleMoment g = ∫ w, g w * Real.exp (-w / 2) := rfl
    rw [hgM] at e
    rw [← sub_zero (∫ w, g w * Real.exp (-(lam * w) / 2)), e, ← integral_sub h1 h2]
    congr 1; funext w; ring
  have hpt : ∀ w, ‖g w * (Real.exp (-(lam * w) / 2) - Real.exp (-w / 2))‖
      ≤ Real.exp (Real.log y / 4) * ((1 - lam) * (Real.log y / 2)) * |g w| := by
    intro w
    rw [Real.norm_eq_abs]
    by_cases hw : |w| ≤ Real.log y / 2
    · rw [abs_mul, mul_comm _ |g w|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have he : Real.exp (-(lam * w) / 2) - Real.exp (-w / 2)
          = Real.exp (-w / 2) * (Real.exp ((1 - lam) * w / 2) - 1) := by
        rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
      rw [he, abs_mul, Real.abs_exp]
      have hw' := mul_le_mul_of_nonneg_left hw (by linarith : (0 : ℝ) ≤ 1 - lam)
      have habs : |(1 - lam) * w / 2| = (1 - lam) * |w| / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam), abs_two]
      have ht : |(1 - lam) * w / 2| ≤ 1 := by rw [habs]; linarith
      have ht2 : 2 * |(1 - lam) * w / 2| ≤ (1 - lam) * (Real.log y / 2) := by rw [habs]; linarith
      have hexp1 := Real.abs_exp_sub_one_le ht
      have hexp2 : Real.exp (-w / 2) ≤ Real.exp (Real.log y / 4) :=
        Real.exp_le_exp.mpr (by have := neg_abs_le w; linarith)
      exact mul_le_mul hexp2 (hexp1.trans ht2) (abs_nonneg _) (Real.exp_pos _).le
    · rw [hg.support w (not_le.mp hw)]; simp
  rw [hm]
  calc lam * |∫ w, g w * (Real.exp (-(lam * w) / 2) - Real.exp (-w / 2))|
      ≤ 1 * ∫ w, Real.exp (Real.log y / 4) * ((1 - lam) * (Real.log y / 2)) * |g w| := by
        refine mul_le_mul hl1 ?_ (abs_nonneg _) zero_le_one
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le ((integrable_abs_window hg).const_mul _)
          (Filter.Eventually.of_forall hpt)
    _ = _ := by rw [one_mul, integral_const_mul]

lemma abs_cosTransform_window_le (hg : IsWindow y g) (τ : ℝ) : |cosTransform g τ| ≤ ∫ w, |g w| := by
  unfold cosTransform
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_abs_window hg) (Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

lemma integrableOn_cos_arch (hg : IsWindow y g) :
    IntegrableOn (fun τ => cosTransform g τ * archKernel τ) (Ioi 0) := by
  obtain ⟨hgc, C, hC0, hC⟩ := cosTransform_decay' hg
  set K₁ := |archKernel 0| + |archKernel 3| + 6 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (C * (K₁ + 2))).integrableOn
    (hgc.mul RH.ArchEnclosure.continuous_archKernel).aestronglyMeasurable.restrict ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun u hu => ?_
  have hu0 : 0 ≤ u := le_of_lt hu
  rw [Real.norm_eq_abs, abs_mul]
  have hku := abs_archKernel_le hu0
  have hsq : Real.sqrt u ≤ 1 + u := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg u]
  have hk2 : |archKernel u| ≤ K₁ + 2 * (1 + u) := by linarith
  exact (mul_le_mul_of_nonneg_left hk2 (abs_nonneg _)).trans (abs_decay_bound hC0 hK₁0 (by norm_num) hC hu0)

lemma abs_cross_le_left (hf : IsWindow y f) {M : ℝ} (hM : ∀ w, |φ w| ≤ M) (u : ℝ) :
    |RH.ConnectWeil.crossAutocorr f φ u| ≤ M * ∫ w, |f w| := by
  unfold RH.ConnectWeil.crossAutocorr
  have : ‖∫ w, f w * φ (w + u)‖ ≤ ∫ w, M * |f w| :=
    norm_integral_le_of_norm_le ((integrable_abs_window hf).const_mul M)
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM (w + u)) (abs_nonneg _))
  rwa [integral_const_mul, Real.norm_eq_abs] at this

lemma abs_cross_le_right (hf : IsWindow y f) {M : ℝ} (hM : ∀ w, |φ w| ≤ M) (u : ℝ) :
    |RH.ConnectWeil.crossAutocorr φ f u| ≤ M * ∫ w, |f w| := by
  unfold RH.ConnectWeil.crossAutocorr
  have hshift : (∫ w, |f (w + u)|) = ∫ w, |f w| := integral_add_right_eq_self (fun w => |f w|) u
  have : ‖∫ w, φ w * f (w + u)‖ ≤ ∫ w, M * |f (w + u)| :=
    norm_integral_le_of_norm_le (((integrable_abs_window hf).comp_add_right u).const_mul M)
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM w) (abs_nonneg _))
  rwa [integral_const_mul, hshift, Real.norm_eq_abs] at this

/-- `|B_x(f, φ)| ≤ 2|M₀ f||M₀ φ| + ∫|f| ((1/π)∫₀^∞|φ̂ k| + 2 S(x) sup|φ|)`. -/
lemma abs_weilB_le (hf : IsWindow y f) (hφ : IsWindow y φ) (x : ℝ) {M : ℝ} (hM : ∀ w, |φ w| ≤ M) :
    |weilB x f φ| ≤ 2 * |poleMoment f| * |poleMoment φ| + (∫ w, |f w|) *
      ((1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), |cosTransform φ τ * archKernel τ|)
        + 2 * RH.Thesis.Fib.combWeight x * M) := by
  have harch : |∫ τ in Ioi (0 : ℝ), cosTransform f τ * cosTransform φ τ * archKernel τ|
      ≤ (∫ w, |f w|) * ∫ τ in Ioi (0 : ℝ), |cosTransform φ τ * archKernel τ| := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrableOn_cos_arch hφ).norm.const_mul _) ?_
    refine Filter.Eventually.of_forall fun τ => ?_
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_cosTransform_window_le hf τ) (abs_nonneg _)
  have hcomb : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) *
      (RH.ConnectWeil.crossAutocorr f φ (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr φ f (Real.log (n : ℝ)))|
      ≤ RH.Thesis.Fib.combWeight x * (2 * M * ∫ w, |f w|) := by
    unfold RH.Thesis.Fib.combWeight
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    have hΛ : 0 ≤ Λ m / Real.sqrt (m : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    rw [abs_mul, abs_of_nonneg hΛ]
    refine mul_le_mul_of_nonneg_left ?_ hΛ
    have h1 := abs_cross_le_left hf hM (Real.log m)
    have h2 := abs_cross_le_right hf hM (Real.log m)
    have h3 := abs_add_le (RH.ConnectWeil.crossAutocorr f φ (Real.log m)) (RH.ConnectWeil.crossAutocorr φ f (Real.log m))
    linarith
  unfold weilB
  have hpi : 0 < 1 / Real.pi := by positivity
  have hA : |2 * poleMoment f * poleMoment φ| = 2 * |poleMoment f| * |poleMoment φ| := by
    rw [abs_mul, abs_mul, abs_two]
  have hB : |1 / Real.pi * ∫ τ in Ioi (0 : ℝ), cosTransform f τ * cosTransform φ τ * archKernel τ|
      ≤ 1 / Real.pi * ((∫ w, |f w|) * ∫ τ in Ioi (0 : ℝ), |cosTransform φ τ * archKernel τ|) := by
    rw [abs_mul, abs_of_pos hpi]; exact mul_le_mul_of_nonneg_left harch hpi.le
  set A := 2 * poleMoment f * poleMoment φ
  set Bq := 1 / Real.pi * ∫ τ in Ioi (0 : ℝ), cosTransform f τ * cosTransform φ τ * archKernel τ
  set Cq := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) *
      (RH.ConnectWeil.crossAutocorr f φ (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr φ f (Real.log (n : ℝ)))
  have key : |A + Bq - Cq| ≤ |A| + |Bq| + |Cq| :=
    abs_le.mpr ⟨by linarith [neg_abs_le A, neg_abs_le Bq, le_abs_self Cq],
      by linarith [le_abs_self A, le_abs_self Bq, neg_abs_le Cq]⟩
  rw [hA] at key
  nlinarith

lemma integral_sq_add_window (hf : IsWindow y f) (hφ : IsWindow y φ) (c : ℝ) :
    ∫ w, (f w + c * φ w) ^ 2 = (∫ w, f w ^ 2) + 2 * c * (∫ w, f w * φ w) + c ^ 2 * ∫ w, φ w ^ 2 := by
  have hff : Integrable (fun w => f w ^ 2) :=
    (RH.Thesis.CC.integrable_mul_cont hf hf.smooth.continuous).congr
      (Filter.Eventually.of_forall fun w => by simp only; ring)
  have hfφ := RH.Thesis.CC.integrable_mul_cont hf hφ.smooth.continuous
  have hφφ : Integrable (fun w => φ w ^ 2) :=
    (RH.Thesis.CC.integrable_mul_cont hφ hφ.smooth.continuous).congr
      (Filter.Eventually.of_forall fun w => by simp only; ring)
  have e : (fun w => (f w + c * φ w) ^ 2)
      = fun w => (f w ^ 2 + (2 * c) * (f w * φ w)) + c ^ 2 * φ w ^ 2 := by
    funext w; ring
  have e1 : (∫ w, (f w ^ 2 + (2 * c) * (f w * φ w)) + c ^ 2 * φ w ^ 2)
      = (∫ w, f w ^ 2 + (2 * c) * (f w * φ w)) + ∫ w, c ^ 2 * φ w ^ 2 :=
    integral_add (hff.add (hfφ.const_mul _)) (hφφ.const_mul _)
  have e2 : (∫ w, f w ^ 2 + (2 * c) * (f w * φ w)) = (∫ w, f w ^ 2) + ∫ w, (2 * c) * (f w * φ w) :=
    integral_add hff (hfφ.const_mul _)
  rw [e, e1, e2, integral_const_mul, integral_const_mul]

lemma isWindow_smul (hg : IsWindow y g) (c : ℝ) : IsWindow y (fun w => c * g w) where
  smooth := contDiff_const.mul hg.smooth
  even := fun w => by simp only [hg.even w]
  support := fun w hw => by simp only [hg.support w hw, mul_zero]

lemma poleMoment_smul (g : ℝ → ℝ) (c : ℝ) : poleMoment (fun w => c * g w) = c * poleMoment g := by
  unfold poleMoment; rw [← integral_const_mul]; congr 1; funext w; ring

lemma integral_sq_smul (g : ℝ → ℝ) (c : ℝ) : ∫ w, (c * g w) ^ 2 = c ^ 2 * ∫ w, g w ^ 2 := by
  rw [← integral_const_mul]; congr 1; funext w; ring

lemma weilForm_smul (x : ℝ) (g : ℝ → ℝ) (c : ℝ) :
    weilForm x (fun w => c * g w) = c ^ 2 * weilForm x g := by
  have hC : ∀ τ, cosTransform (fun w => c * g w) τ = c * cosTransform g τ := fun τ => by
    unfold cosTransform; rw [← integral_const_mul]; congr 1; funext w; ring
  have hA : ∀ u, autocorr (fun w => c * g w) u = c ^ 2 * autocorr g u := fun u => by
    unfold autocorr; rw [← integral_const_mul]; congr 1; funext w; ring
  have harch : (∫ τ in Ioi (0 : ℝ), cosTransform (fun w => c * g w) τ ^ 2 * archKernel τ)
      = c ^ 2 * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
    rw [← integral_const_mul]; congr 1; funext τ; rw [hC]; ring
  have hS : primeComb x (fun w => c * g w) = c ^ 2 * primeComb x g := by
    unfold primeComb
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [hA]; ring
  unfold weilForm
  rw [poleMoment_smul, harch, hS]
  ring

lemma integral_sq_dil (g : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) :
    ∫ w, dil lam g w ^ 2 = lam * ∫ w, g w ^ 2 := by
  unfold dil
  have := MeasureTheory.Measure.integral_comp_div (fun v => g v ^ 2) lam
  rw [smul_eq_mul, abs_of_pos hl] at this
  exact this

lemma integral_abs_window_le (hg : IsWindow y g) (hy : 1 < y) :
    ∫ w, |g w| ≤ ((∫ w, g w ^ 2) + Real.log y) / 2 := by
  have hL0 : 0 ≤ Real.log y / 2 := by have := Real.log_pos hy; positivity
  have hsq : Integrable (fun w => g w ^ 2) :=
    (RH.Thesis.CC.integrable_mul_cont hg hg.smooth.continuous).congr
      (Filter.Eventually.of_forall fun w => by simp only; ring)
  have hind : Integrable (Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2)) (fun _ => (1 : ℝ))) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hpt : ∀ w, |g w|
      ≤ (g w ^ 2 + Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2)) (fun _ => (1 : ℝ)) w) / 2 := by
    intro w
    by_cases hw : |w| ≤ Real.log y / 2
    · have hmem : w ∈ Icc (-(Real.log y / 2)) (Real.log y / 2) := abs_le.mp hw
      simp only [Set.indicator_of_mem hmem]
      nlinarith [sq_nonneg (|g w| - 1), sq_abs (g w)]
    · have hnot : w ∉ Icc (-(Real.log y / 2)) (Real.log y / 2) := fun h => hw (abs_le.mpr h)
      rw [hg.support w (not_le.mp hw), Set.indicator_of_notMem hnot]
      simp
  have := integral_mono (f := fun w => |g w|)
    (g := fun w => (g w ^ 2 + Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2)) (fun _ => (1 : ℝ)) w) / 2)
    (integrable_abs_window hg) ((hsq.add hind).div_const 2) hpt
  have e : (∫ w, g w ^ 2 + Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2)) (fun _ => (1 : ℝ)) w)
      = (∫ w, g w ^ 2) + ∫ w, Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2)) (fun _ => (1 : ℝ)) w :=
    integral_add hsq hind
  rw [integral_div, e, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one] at this
  linarith

/-- `k(T) ≥ k(0) + R` for some `T > 0` (sealed `archKernel_ge_log`). -/
lemma exists_kernel_gap (R : ℝ) : ∃ T, 0 < T ∧ archKernel 0 + R ≤ archKernel T := by
  refine ⟨2 * Real.exp (2 * (|R| + |archKernel 0| + 5.39)), by positivity, ?_⟩
  have h := RH.Bet.archKernel_ge_log (τ := 2 * Real.exp (2 * (|R| + |archKernel 0| + 5.39))) (by positivity)
  rw [mul_div_cancel_left₀ _ (two_ne_zero), Real.log_exp] at h
  linarith [le_abs_self R, le_abs_self (archKernel 0)]

/-- **The comb under dilation**: `|C_λ − C| ≤ S(x) (T log x (1/λ − 1) ∫ g² + 2E(g)/(k(T) − k(0)))`. -/
lemma abs_combAt_sub_le (hg : IsWindow y g) {x : ℝ} (hx : 0 ≤ x) {T : ℝ} (hT : 0 < T)
    (hD : archKernel 0 < archKernel T) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) :
    |RH.Thesis.Fib.combAt lam x g - primeComb x g| ≤ RH.Thesis.Fib.combWeight x *
      (T * (Real.log x * (1 / lam - 1)) * (∫ w, g w ^ 2)
        + 2 / (archKernel T - archKernel 0) * excessEnergy g) := by
  unfold RH.Thesis.Fib.combAt primeComb RH.Thesis.Fib.combWeight
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt m / Real.sqrt (m : ℝ) :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  rw [← mul_sub, abs_mul, abs_of_nonneg hΛ]
  refine mul_le_mul_of_nonneg_left ?_ hΛ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hmx : (m : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm).2) (Nat.floor_le hx)
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlogmx : Real.log m ≤ Real.log x := Real.log_le_log (by linarith) hmx
  have hl' : 0 ≤ 1 / lam - 1 := by rw [sub_nonneg, le_div_iff₀ hl0]; linarith
  have h := abs_autocorr_sub_le_gap hg hT hD (Real.log m) (Real.log m / lam)
  have hdiff : |Real.log m / lam - Real.log m| ≤ Real.log x * (1 / lam - 1) := by
    rw [show Real.log m / lam - Real.log m = Real.log m * (1 / lam - 1) by ring,
      abs_of_nonneg (mul_nonneg hlogm hl')]
    exact mul_le_mul_of_nonneg_right hlogmx hl'
  have hs : 0 ≤ ∫ w, g w ^ 2 := integral_nonneg fun w => sq_nonneg _
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hT.le) hs
  linarith

/-- **The archimedean term under dilation**: `(1/π)∫ ĝ² k(·/λ) ≤ (1/π)∫ ĝ² k + ε ∫ g²` under the kernel modulus. -/
lemma arch_dil_le (hg : IsWindow y g) {ε lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1)
    (hk : ∀ σ, 0 ≤ σ → archKernel (σ / lam) - archKernel σ ≤ ε) :
    (1 / Real.pi) * (∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel (u / lam))
      ≤ (1 / Real.pi) * (∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel u) + ε * ∫ w, g w ^ 2 := by
  have hsq := integrableOn_sq hg
  have hsk := RH.Bet.integrableOn_sq_arch hg
  obtain ⟨hgc, -⟩ := cosTransform_decay' hg
  have hkc := RH.ArchEnclosure.continuous_archKernel
  have hdiff : IntegrableOn (fun u => cosTransform g u ^ 2 * (archKernel (u / lam) - archKernel u)) (Ioi 0) := by
    refine (hsq.const_mul ε).mono' ?_ ?_
    · exact ((hgc.pow 2).mul ((hkc.comp (continuous_id.div_const lam)).sub hkc)).aestronglyMeasurable.restrict
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun u hu => ?_
      have hu0 : 0 ≤ u := le_of_lt hu
      have hlo : archKernel u ≤ archKernel (u / lam) :=
        RH.Thesis.Golden.archKernel_mono hu0 (by rw [le_div_iff₀ hl0]; nlinarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by linarith), mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hk u hu0) (sq_nonneg _)
  have hsplit : (∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel (u / lam))
      = (∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel u)
        + ∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 * (archKernel (u / lam) - archKernel u) := by
    rw [← integral_add hsk hdiff]; congr 1; funext u; ring
  have hle : (∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 * (archKernel (u / lam) - archKernel u))
      ≤ ε * ∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hdiff (hsq.const_mul ε) measurableSet_Ioi fun u hu => ?_
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hk u (le_of_lt hu)) (sq_nonneg _)
  rw [hsplit, ← integral_sq_spectral hg]
  have hpi : 0 < 1 / Real.pi := by positivity
  have := mul_le_mul_of_nonneg_left hle hpi.le
  linarith



/-! ## Part A, step 5: no spectral gap at the critical level -/

/-- A failure of positivity gives a normalised failure: `∫ g² = 1`, `M₀(g) = 0`, `W_x(g) < 0`. -/
lemma exists_normalised_bad {x y : ℝ} (h : ¬ PosAt x y) :
    ∃ g : ℝ → ℝ, IsWindow y g ∧ poleMoment g = 0 ∧ ∫ w, g w ^ 2 = 1 ∧ weilForm x g < 0 := by
  simp only [PosAt, not_forall, not_le] at h
  obtain ⟨g₀, hg₀, hg₀M, hg₀neg⟩ := h
  have hs0 : 0 ≤ ∫ w, g₀ w ^ 2 := integral_nonneg fun w => sq_nonneg _
  have hspos : 0 < ∫ w, g₀ w ^ 2 := by
    rcases eq_or_lt_of_le hs0 with h | h
    · have := weilForm_lower hg₀ hg₀M x
      rw [← h, mul_zero] at this
      linarith
    · exact h
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = 1 / Real.sqrt (∫ w, g₀ w ^ 2) := ⟨_, rfl⟩
  have hc₁pos : 0 < c₁ := by rw [hc₁]; exact div_pos one_pos (Real.sqrt_pos.mpr hspos)
  refine ⟨fun w => c₁ * g₀ w, isWindow_smul hg₀ _, by rw [poleMoment_smul, hg₀M, mul_zero], ?_, ?_⟩
  · rw [integral_sq_smul, hc₁, div_pow, one_pow, Real.sq_sqrt hs0, one_div, inv_mul_cancel₀ hspos.ne']
  · rw [weilForm_smul]; exact mul_neg_of_pos_of_neg (pow_pos hc₁pos 2) hg₀neg

/-- **The dilated Weil form**, photon-free `g`:
`W_x(g(·/λ)) ≤ 2 M₀(g(·/λ))² + λ W_x(g) + λ((ε + 2S(x) T log x (1/λ − 1)) ∫ g² + 2S(x) · 2E(g)/(k(T) − k(0)))`. -/
lemma dil_weilForm_le {x : ℝ} (hx : 0 ≤ x) (hg : IsWindow y g) (hgM : poleMoment g = 0) {T : ℝ} (hT : 0 < T)
    (hkT : archKernel 0 < archKernel T) {lam ε : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1)
    (hk : ∀ σ, 0 ≤ σ → archKernel (σ / lam) - archKernel σ ≤ ε) :
    weilForm x (dil lam g) ≤ 2 * poleMoment (dil lam g) ^ 2 + lam * weilForm x g
      + lam * ((ε + 2 * RH.Thesis.Fib.combWeight x * (T * (Real.log x * (1 / lam - 1)))) * (∫ w, g w ^ 2)
        + 2 * RH.Thesis.Fib.combWeight x * (2 / (archKernel T - archKernel 0) * excessEnergy g)) := by
  have hWf : weilForm x (dil lam g) = 2 * poleMoment (dil lam g) ^ 2 + lam * ((1 / Real.pi) *
      (∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel (u / lam)) - 2 * RH.Thesis.Fib.combAt lam x g) := by
    rw [poleMoment_dil g (ne_of_gt hl0), abs_of_pos hl0]
    show weilForm x (fun w => g (w / lam)) = _
    rw [RH.Hammer.WidenHammer.weilForm_dilate _ g hl0]; ring
  have hWg : weilForm x g = (1 / Real.pi) * (∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel u)
      - 2 * primeComb x g := by
    unfold weilForm; rw [hgM]; ring
  have harch := arch_dil_le hg hl0 hl1 hk
  have hcomb := (abs_le.mp (abs_combAt_sub_le hg hx hT hkT hl0 hl1)).1
  have hin : (1 / Real.pi) * (∫ u in Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel (u / lam))
        - 2 * RH.Thesis.Fib.combAt lam x g
      ≤ weilForm x g + ((ε + 2 * RH.Thesis.Fib.combWeight x * (T * (Real.log x * (1 / lam - 1)))) * (∫ w, g w ^ 2)
        + 2 * RH.Thesis.Fib.combWeight x * (2 / (archKernel T - archKernel 0) * excessEnergy g)) := by
    rw [hWg]; linarith
  have := mul_le_mul_of_nonneg_left hin hl0.le
  rw [hWf]; linarith

/-- **Transfer of a gap through the photon correction.** If `W_x ≥ c₀ ∫ h²` on photon-free windows of level `y`, then for
any window `f` of level `y` (with `|M₀ f| ≤ 1`, `∫|f| ≤ J`) and a photon-carrying `φ`, `c₀ ∫ f² ≤ W_x(f) + |M₀ f| Z'`,
`Z'` depending only on `φ`, `J`, `c₀`, `x`. -/
lemma gap_transfer {x c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : ∀ h : ℝ → ℝ, IsWindow y h → poleMoment h = 0 → c₀ * ∫ w, h w ^ 2 ≤ weilForm x h)
    (hf : IsWindow y f) (hφ : IsWindow y φ) (hφM : poleMoment φ ≠ 0) {M J : ℝ} (hM : ∀ w, |φ w| ≤ M)
    (hM0 : 0 ≤ M) (hJf : ∫ w, |f w| ≤ J) (hp1 : |poleMoment f| ≤ 1) :
    c₀ * ∫ w, f w ^ 2 ≤ weilForm x f + |poleMoment f| *
      (2 * (1 / |poleMoment φ|) * (2 * |poleMoment φ| + J * ((1 / Real.pi) *
          (∫ τ in Ioi (0 : ℝ), |cosTransform φ τ * archKernel τ|) + 2 * RH.Thesis.Fib.combWeight x * M))
        + (1 / |poleMoment φ|) ^ 2 * |weilForm x φ| + 2 * c₀ * (1 / |poleMoment φ|) * M * J) := by
  have hJ : 0 ≤ J := le_trans (integral_nonneg fun w => abs_nonneg _) hJf
  have hPφ : 0 < |poleMoment φ| := abs_pos.mpr hφM
  obtain ⟨ρ, hρdef⟩ : ∃ r, r = 1 / |poleMoment φ| := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  rw [← hρdef]
  obtain ⟨Zφ, hZφdef⟩ : ∃ Z, Z = 1 / Real.pi * (∫ τ in Ioi (0 : ℝ), |cosTransform φ τ * archKernel τ|)
      + 2 * RH.Thesis.Fib.combWeight x * M := ⟨_, rfl⟩
  have hZφ : 0 ≤ Zφ := by
    rw [hZφdef]
    have := setIntegral_nonneg (μ := volume) measurableSet_Ioi
      (fun τ (_ : τ ∈ Ioi (0 : ℝ)) => abs_nonneg (cosTransform φ τ * archKernel τ))
    have := combWeight_nonneg x
    positivity
  rw [← hZφdef]
  obtain ⟨c, hcdef⟩ : ∃ c, c = poleMoment f / poleMoment φ := ⟨_, rfl⟩
  have hhM : poleMoment (fun w => f w + (-c) * φ w) = 0 := by
    rw [poleMoment_add hf hφ, hcdef, neg_mul, div_mul_cancel₀ _ hφM]; ring
  have hyp := hgap _ (isWindow_add hf hφ (-c)) hhM
  rw [weilForm_add x hf hφ (-c), integral_sq_add_window hf hφ (-c)] at hyp
  have hI : |∫ w, f w * φ w| ≤ M * J := by
    have := abs_cross_le_left hf hM 0
    simp only [RH.ConnectWeil.crossAutocorr, add_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hJf hM0)
  have hB : |weilB x f φ| ≤ 2 * |poleMoment φ| + J * Zφ := by
    have := abs_weilB_le hf hφ x hM
    rw [← hZφdef] at this
    have t1 : 2 * |poleMoment f| * |poleMoment φ| ≤ 2 * |poleMoment φ| := by
      have := mul_le_mul_of_nonneg_right hp1 hPφ.le; linarith
    have t2 : (∫ w, |f w|) * Zφ ≤ J * Zφ := mul_le_mul_of_nonneg_right hJf hZφ
    linarith
  have hcabs : |c| = |poleMoment f| * ρ := by rw [hcdef, abs_div, hρdef, div_eq_mul_one_div]
  have hc2 : c ^ 2 = (|poleMoment f| * ρ) ^ 2 := by rw [← hcabs, sq_abs]
  have hp0 : 0 ≤ |poleMoment f| := abs_nonneg _
  have hφ2nn : 0 ≤ ∫ w, φ w ^ 2 := integral_nonneg fun w => sq_nonneg _
  have hpρ : 0 ≤ |poleMoment f| * ρ := mul_nonneg hp0 hρ.le
  have t1 : -c * weilB x f φ ≤ |c| * |weilB x f φ| := by
    have := neg_abs_le (c * weilB x f φ); rw [abs_mul] at this; linarith
  have t2 : (-c) ^ 2 * weilForm x φ ≤ c ^ 2 * |weilForm x φ| := by
    rw [neg_sq]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
  have t3 : -(2 * c₀ * (|c| * |∫ w, f w * φ w|)) ≤ c₀ * (2 * -c * ∫ w, f w * φ w) := by
    have := le_abs_self (c * ∫ w, f w * φ w); rw [abs_mul] at this
    have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * c₀)
    linarith
  have t4 : 0 ≤ c₀ * ((-c) ^ 2 * ∫ w, φ w ^ 2) := by positivity
  have b1 : 2 * |c| * |weilB x f φ| ≤ 2 * (|poleMoment f| * ρ) * (2 * |poleMoment φ| + J * Zφ) := by
    rw [hcabs]; exact mul_le_mul_of_nonneg_left hB (by linarith)
  have b2 : c ^ 2 * |weilForm x φ| ≤ |poleMoment f| * (ρ ^ 2 * |weilForm x φ|) := by
    rw [hc2]
    have hp2 : |poleMoment f| ^ 2 ≤ |poleMoment f| := by
      have := mul_le_mul_of_nonneg_left hp1 hp0; nlinarith
    have h0 : 0 ≤ ρ ^ 2 * |weilForm x φ| := by positivity
    have := mul_le_mul_of_nonneg_right hp2 h0
    calc (|poleMoment f| * ρ) ^ 2 * |weilForm x φ| = |poleMoment f| ^ 2 * (ρ ^ 2 * |weilForm x φ|) := by ring
      _ ≤ _ := this
  have b3 : 2 * c₀ * (|c| * |∫ w, f w * φ w|) ≤ 2 * c₀ * (|poleMoment f| * ρ) * (M * J) := by
    rw [hcabs]
    have h := mul_le_mul_of_nonneg_left hI (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * c₀) hpρ)
    linarith
  linarith

lemma tail_small {C K c₀ D : ℝ} (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hD : 64 * C * |K| / c₀ + 1 ≤ D) :
    C * (2 / D * |K|) ≤ c₀ / 32 := by
  have hX : 0 ≤ 64 * C * |K| / c₀ := by positivity
  have hDpos : 0 < D := by linarith
  rw [show C * (2 / D * |K|) = 2 * C * |K| / D by ring, div_le_iff₀ hDpos]
  have h64 : 64 * C * |K| / c₀ * c₀ = 64 * C * |K| := div_mul_cancel₀ _ hc₀.ne'
  have := mul_le_mul_of_nonneg_left hD hc₀.le
  nlinarith

lemma lip_small {a c₀ lam : ℝ} (ha : 0 ≤ a) (hc₀ : 0 < c₀) (hl0 : 0 < lam) (h : a / (a + c₀ / 32) < lam) :
    a * (1 / lam - 1) ≤ c₀ / 32 := by
  rw [div_lt_iff₀ (by positivity)] at h
  calc a * (1 / lam - 1) = a / lam - a := by rw [mul_sub, mul_one_div, mul_one]
    _ ≤ c₀ / 32 := by rw [sub_le_iff_le_add, div_le_iff₀ hl0]; linarith

lemma one_sub_mul_le_of {M e lam : ℝ} (hM : 0 ≤ M) (hl1 : lam < 1) (h : 1 - e / (M + 1) < lam) :
    (1 - lam) * M ≤ e := by
  have hpos : 0 < M + 1 := by linarith
  have : 1 - lam < e / (M + 1) := by linarith
  rw [lt_div_iff₀ hpos] at this
  linarith

/-- **The infimum at the critical level is zero.** If `W_n ≥ 0` fails on photon-free windows at every level above `y*`
(`n ≥ 2`, `n ≤ y*`), then for every `c₀ > 0` some photon-free window `h` of level `y*` has `W_n(h) < c₀ ∫ h²`. A gap `c₀`
would pass up the dilation `g ↦ g(·/λ)` from level `y*^{1/λ}` to `y*`, uniformly over normalised photon-free windows with
`W_n < 0` (their energy is at most `2S(n) − k(0)`), after a pole-moment correction by a fixed photon-carrying window. On
route 1 this is the first half of the existence of a null window at the critical level. -/
theorem inf_zero_critical {n : ℕ} (hn : 2 ≤ n) {ystar : ℝ} (hle : (n : ℝ) ≤ ystar)
    (hfail : ∀ y, ystar < y → ¬ PosAt n y) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ h : ℝ → ℝ, IsWindow ystar h ∧ poleMoment h = 0 ∧ weilForm n h < c₀ * ∫ w, h w ^ 2 := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hy1 : 1 < ystar := by linarith
  have hy₁1 : 1 < ystar + 1 := by linarith
  have hlogy₁ : 0 < Real.log (ystar + 1) := Real.log_pos hy₁1
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  -- the photon-carrying window and the constants
  obtain ⟨φ, hφ2, hφM⟩ := exists_photon_window
  have hφ : IsWindow ystar φ := isWindow_mono (by norm_num) (by linarith) hφ2
  obtain ⟨Mφ, hMφ0, hMφ⟩ := window_bound hφ
  have hPφ : 0 < |poleMoment φ| := abs_pos.mpr hφM
  obtain ⟨Cn, hCndef⟩ : ∃ C, C = RH.Thesis.Fib.combWeight n := ⟨_, rfl⟩
  have hCn : 0 ≤ Cn := by rw [hCndef]; exact combWeight_nonneg _
  obtain ⟨K, hKdef⟩ : ∃ K, K = 2 * Cn - archKernel 0 := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J, J = (1 + Real.log ystar) / 2 := ⟨_, rfl⟩
  have hJ : 0 ≤ J := by rw [hJdef]; have := Real.log_pos hy1; positivity
  obtain ⟨J₁, hJ₁def⟩ : ∃ J, J = (1 + Real.log (ystar + 1)) / 2 := ⟨_, rfl⟩
  have hJ₁ : 0 ≤ J₁ := by rw [hJ₁def]; positivity
  obtain ⟨Z', hZ'def⟩ : ∃ Z, Z = 2 * (1 / |poleMoment φ|) * (2 * |poleMoment φ| + J * ((1 / Real.pi) *
          (∫ τ in Ioi (0 : ℝ), |cosTransform φ τ * archKernel τ|) + 2 * RH.Thesis.Fib.combWeight n * Mφ))
        + (1 / |poleMoment φ|) ^ 2 * |weilForm n φ| + 2 * c₀ * (1 / |poleMoment φ|) * Mφ * J := ⟨_, rfl⟩
  have hZ' : 0 ≤ Z' := by
    rw [hZ'def]
    have := setIntegral_nonneg (μ := volume) measurableSet_Ioi
      (fun τ (_ : τ ∈ Ioi (0 : ℝ)) => abs_nonneg (cosTransform φ τ * archKernel τ))
    have := combWeight_nonneg (n : ℝ)
    positivity
  obtain ⟨η, hηdef⟩ : ∃ e, e = min 1 (c₀ / (4 * (2 + Z'))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := by rw [hηdef]; exact min_le_left _ _
  have hηZ : η * (2 + Z') ≤ c₀ / 4 := by
    have h := min_le_right 1 (c₀ / (4 * (2 + Z')))
    rw [← hηdef] at h
    calc η * (2 + Z') ≤ c₀ / (4 * (2 + Z')) * (2 + Z') := mul_le_mul_of_nonneg_right h (by linarith)
      _ = c₀ / 4 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by linarith)]
  obtain ⟨T, hT, hTk⟩ := exists_kernel_gap (64 * Cn * |K| / c₀ + 1)
  have hX : 0 ≤ 64 * Cn * |K| / c₀ := by positivity
  have hkT : archKernel 0 < archKernel T := by linarith
  have hDpos : 0 < archKernel T - archKernel 0 := by linarith
  have hcombTail : Cn * (2 / (archKernel T - archKernel 0) * |K|) ≤ c₀ / 32 :=
    tail_small hCn hc₀ (by linarith)
  obtain ⟨Mm, hMmdef⟩ : ∃ M, M = Real.exp (Real.log (ystar + 1) / 4) * (Real.log (ystar + 1) / 2) * J₁ :=
    ⟨_, rfl⟩
  have hMm : 0 ≤ Mm := by rw [hMmdef]; positivity
  obtain ⟨a, hadef⟩ : ∃ a, a = Cn * T * Real.log n := ⟨_, rfl⟩
  have ha : 0 ≤ a := by rw [hadef]; positivity
  -- choose `λ < 1` close to `1`
  have c1 : (1 / 2 : ℝ) < 1 := by norm_num
  have c2 : a / (a + c₀ / 32) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have c3 : 1 - 1 / (Real.log (ystar + 1) / 2 + 1) < 1 := by
    have : 0 < 1 / (Real.log (ystar + 1) / 2 + 1) := by positivity
    linarith
  have c4 : 1 - η / (Mm + 1) < 1 := by
    have : 0 < η / (Mm + 1) := by positivity
    linarith
  have c5 : Real.log ystar / Real.log (ystar + 1) < 1 := by
    rw [div_lt_one hlogy₁]; exact Real.log_lt_log (by linarith) (by linarith)
  have e1 : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (1 / 2 : ℝ) 1 := Ioo_mem_nhdsLT c1
  have e2 : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (a / (a + c₀ / 32)) 1 := Ioo_mem_nhdsLT c2
  have e3 : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (1 - 1 / (Real.log (ystar + 1) / 2 + 1)) 1 := Ioo_mem_nhdsLT c3
  have e4 : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (1 - η / (Mm + 1)) 1 := Ioo_mem_nhdsLT c4
  have e5 : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (Real.log ystar / Real.log (ystar + 1)) 1 := Ioo_mem_nhdsLT c5
  obtain ⟨lam, hk, h1, h2, h3, h4, h5⟩ :=
    ((kernel_modulus (ε := c₀ / 8) (by positivity)).and (e1.and (e2.and (e3.and (e4.and e5))))).exists
  have hl0 : 0 < lam := by linarith [h1.1]
  have hl1 : lam < 1 := h1.2
  -- the level `y*^{1/λ}` above `y*`
  have hypos : 0 < ystar ^ (1 / lam) := Real.rpow_pos_of_pos (by linarith) _
  have hyy : ystar < ystar ^ (1 / lam) := by
    have := Real.rpow_lt_rpow_of_exponent_lt hy1 (one_lt_one_div hl0 hl1)
    rwa [Real.rpow_one] at this
  have hyle : ystar ^ (1 / lam) ≤ ystar + 1 := by
    rw [← Real.log_le_log_iff hypos (by linarith), Real.log_rpow (by linarith),
      show 1 / lam * Real.log ystar = Real.log ystar / lam by ring, div_le_iff₀ hl0]
    have := h5.1
    rw [div_lt_iff₀ hlogy₁] at this
    linarith
  have hylam : (ystar ^ (1 / lam)) ^ lam = ystar := by
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel (ne_of_gt hl0), Real.rpow_one]
  have hy' : 1 < ystar ^ (1 / lam) := by linarith
  -- a normalised bad window there, and its dilation to level `y*`
  obtain ⟨g, hg, hgM, hgs, hgneg⟩ := exists_normalised_bad (hfail _ hyy)
  have hg₁ : IsWindow (ystar + 1) g := isWindow_mono hy' hyle hg
  have hE : excessEnergy g ≤ K := by
    have := excessEnergy_le hg hgM (n : ℝ)
    rw [hgs, mul_one, ← hCndef] at this
    rw [hKdef]; linarith only [this, hgneg]
  have hJg : ∫ w, |g w| ≤ J₁ := by
    have := integral_abs_window_le hg₁ hy₁1
    rw [hgs, ← hJ₁def] at this
    exact this
  have hfw : IsWindow ystar (dil lam g) := by
    have := dil_window hy' hl0 hg
    rwa [hylam] at this
  have hfs : ∫ w, dil lam g w ^ 2 = lam := by rw [integral_sq_dil g hl0, hgs, mul_one]
  have hJf : ∫ w, |dil lam g w| ≤ J := by
    have := integral_abs_window_le hfw hy1
    rw [hfs] at this
    rw [hJdef]; linarith only [this, hl1]
  have hPf : |poleMoment (dil lam g)| ≤ η := by
    have hb := abs_poleMoment_dil_le hg₁ hgM hl0 hl1.le (by simpa using one_sub_mul_le_of (by positivity) hl1 h3.1)
    have hpos : 0 ≤ Real.exp (Real.log (ystar + 1) / 4) * ((1 - lam) * (Real.log (ystar + 1) / 2)) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) (by positivity))
    have hb2 := mul_le_mul_of_nonneg_left hJg hpos
    have hb3 := one_sub_mul_le_of hMm hl1 h4.1
    have e : Real.exp (Real.log (ystar + 1) / 4) * ((1 - lam) * (Real.log (ystar + 1) / 2)) * J₁ = (1 - lam) * Mm := by
      rw [hMmdef]; ring
    linarith only [hb, hb2, hb3, e]
  -- the gap, transferred, against the dilated form
  have hgt := gap_transfer hc₀ hcon hfw hφ hφM hMφ hMφ0 hJf (hPf.trans hη1)
  rw [hfs, ← hZ'def] at hgt
  have hdw := dil_weilForm_le (Nat.cast_nonneg n) hg hgM hT hkT hl0 hl1.le hk
  rw [hgs, mul_one, ← hCndef] at hdw
  have hlip : Cn * (T * (Real.log n * (1 / lam - 1))) ≤ c₀ / 32 := by
    have := lip_small ha hc₀ hl0 h2.1
    rw [hadef] at this
    linarith only [this]
  have hEt : Cn * (2 / (archKernel T - archKernel 0) * excessEnergy g) ≤ c₀ / 32 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE.trans (le_abs_self K))
      (div_pos two_pos hDpos).le) hCn) hcombTail
  have hrest : c₀ / 8 + 2 * Cn * (T * (Real.log n * (1 / lam - 1)))
      + 2 * Cn * (2 / (archKernel T - archKernel 0) * excessEnergy g) ≤ c₀ / 4 := by linarith only [hlip, hEt]
  have hrest' := mul_le_mul_of_nonneg_left hrest hl0.le
  have hlc : lam * (c₀ / 4) ≤ c₀ / 4 := by
    have := mul_le_mul_of_nonneg_right hl1.le (by positivity : (0 : ℝ) ≤ c₀ / 4); linarith only [this]
  have hP2 : 2 * poleMoment (dil lam g) ^ 2 ≤ 2 * |poleMoment (dil lam g)| := by
    rw [← sq_abs]
    have := mul_le_mul_of_nonneg_left (hPf.trans hη1) (abs_nonneg (poleMoment (dil lam g)))
    have e : |poleMoment (dil lam g)| ^ 2 = |poleMoment (dil lam g)| * |poleMoment (dil lam g)| := sq _
    linarith only [this, e]
  have hpZ : |poleMoment (dil lam g)| * (2 + Z') ≤ c₀ / 4 :=
    le_trans (mul_le_mul_of_nonneg_right hPf (by linarith only [hZ'])) hηZ
  have hlamW : lam * weilForm n g < 0 := mul_neg_of_pos_of_neg hl0 hgneg
  have hhalf : c₀ / 2 < c₀ * lam := by
    have := mul_lt_mul_of_pos_left h1.1 hc₀; linarith only [this]
  linarith only [hgt, hdw, hrest', hlc, hP2, hpZ, hlamW, hhalf]

end InfZero

/-- **The critical level has no spectral gap.** If RH fails there are `n ≥ 2` and `y* ∈ [n, n + 1]` with `W_n ≥ 0` on
photon-free windows of every level in `[n, y*]`, failing at every level `> y*`, and with `inf W_n(h)/∫ h² = 0` over
photon-free windows of level `y*`. -/
theorem critical_level_no_gap (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y ≤ ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) ∧
      ∀ c₀ : ℝ, 0 < c₀ → ∃ h : ℝ → ℝ, IsWindow ystar h ∧ poleMoment h = 0 ∧
        weilForm n h < c₀ * ∫ w, h w ^ 2 := by
  obtain ⟨n, hn, ystar, h1, h2, h3, h4⟩ := critical_level_closed hRH
  exact ⟨n, hn, ystar, h1, h2, h3, h4, fun c₀ hc₀ => inf_zero_critical hn h1 h4 hc₀⟩


/-! ## Part B, tools: Cauchy–Schwarz and the norm in `L²` -/

section L2Tools

variable {μ : Measure ℝ}

lemma integral_sq_eq_norm_sq {f : ℝ → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, sq]

lemma integrable_mul_of_memLp {f h : ℝ → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    Integrable (fun x => f x * h x) μ := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hh.toLp h)).congr ?_
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
  simp [h1, h2, mul_comm]

/-- Cauchy–Schwarz: `|∫ f h| ≤ √(∫ f²) √(∫ h²)` for `f, h ∈ L²(μ)`. -/
lemma abs_integral_mul_le_sqrt {f h : ℝ → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    |∫ x, f x * h x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, h x ^ 2 ∂μ) := by
  have hin : inner ℝ (hf.toLp f) (hh.toLp h) = ∫ x, f x * h x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
    simp [h1, h2, mul_comm]
  have hF : ‖hf.toLp f‖ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
    rw [← integral_sq_eq_norm_sq hf, Real.sqrt_sq (norm_nonneg _)]
  have hH : ‖hh.toLp h‖ = Real.sqrt (∫ x, h x ^ 2 ∂μ) := by
    rw [← integral_sq_eq_norm_sq hh, Real.sqrt_sq (norm_nonneg _)]
  rw [← hin, ← hF, ← hH]
  exact abs_real_inner_le_norm _ _

end L2Tools

/-! ## Part B, step 1: a minimising sequence, compactness of its transforms, Cauchy in `L²` and in energy -/

section NullVector

/-- **A minimising sequence at the critical level**: normalised photon-free windows `g_k` of level `y*` with
`0 ≤ W_n(g_k) < 1/(k + 1)`. -/
lemma exists_minimising {n : ℕ} (hn : 2 ≤ n) {ystar : ℝ} (hle : (n : ℝ) ≤ ystar) (hpos : PosAt n ystar)
    (hfail : ∀ y, ystar < y → ¬ PosAt n y) :
    ∃ g : ℕ → ℝ → ℝ, ∀ k, IsWindow ystar (g k) ∧ poleMoment (g k) = 0 ∧ ∫ w, g k w ^ 2 = 1 ∧
      0 ≤ weilForm n (g k) ∧ weilForm n (g k) < 1 / ((k : ℝ) + 1) := by
  have h : ∀ k : ℕ, ∃ g : ℝ → ℝ, IsWindow ystar g ∧ poleMoment g = 0 ∧ ∫ w, g w ^ 2 = 1 ∧
      0 ≤ weilForm n g ∧ weilForm n g < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨h, hh, hhM, hlt⟩ := inf_zero_critical hn hle hfail (c₀ := 1 / ((k : ℝ) + 1)) (by positivity)
    have hs0 : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg fun w => sq_nonneg _
    have hspos : 0 < ∫ w, h w ^ 2 := by
      rcases eq_or_lt_of_le hs0 with he | he
      · have := hpos h hh hhM
        rw [← he, mul_zero] at hlt
        linarith
      · exact he
    obtain ⟨c₁, hc₁⟩ : ∃ c, c = 1 / Real.sqrt (∫ w, h w ^ 2) := ⟨_, rfl⟩
    have hc₁sq : c₁ ^ 2 = 1 / ∫ w, h w ^ 2 := by rw [hc₁, div_pow, one_pow, Real.sq_sqrt hs0]
    refine ⟨fun w => c₁ * h w, isWindow_smul hh _, by rw [poleMoment_smul, hhM, mul_zero], ?_, ?_, ?_⟩
    · rw [integral_sq_smul, hc₁sq, one_div, inv_mul_cancel₀ hspos.ne']
    · rw [weilForm_smul]; exact mul_nonneg (sq_nonneg _) (hpos h hh hhM)
    · rw [weilForm_smul, hc₁sq, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hspos]
      exact hlt
  choose g hg using h
  exact ⟨g, hg⟩

/-- The transform of a window is Lipschitz: `|ĝ(τ) − ĝ(τ')| ≤ (log y/2) ∫|g| |τ − τ'|`. -/
lemma abs_cosTransform_sub_le (hg : IsWindow y g) (τ τ' : ℝ) :
    |cosTransform g τ - cosTransform g τ'| ≤ (Real.log y / 2) * (∫ w, |g w|) * |τ - τ'| := by
  unfold cosTransform
  have h1 := RH.Thesis.CC.integrable_mul_cont hg (f := fun w => Real.cos (τ * w)) (by fun_prop)
  have h2 := RH.Thesis.CC.integrable_mul_cont hg (f := fun w => Real.cos (τ' * w)) (by fun_prop)
  rw [← integral_sub h1 h2, ← Real.norm_eq_abs]
  have hb : ∀ w, ‖g w * Real.cos (τ * w) - g w * Real.cos (τ' * w)‖
      ≤ (Real.log y / 2) * |τ - τ'| * |g w| := by
    intro w
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_comm]
    by_cases hw : |w| ≤ Real.log y / 2
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |Real.cos (τ * w) - Real.cos (τ' * w)| ≤ |τ * w - τ' * w| := Real.abs_cos_sub_cos_le _ _
        _ = |w| * |τ - τ'| := by rw [← sub_mul, abs_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    · rw [hg.support w (not_le.mp hw)]; simp
  calc _ ≤ ∫ w, (Real.log y / 2) * |τ - τ'| * |g w| :=
        norm_integral_le_of_norm_le ((integrable_abs_window hg).const_mul _) (Filter.Eventually.of_forall hb)
    _ = _ := by rw [integral_const_mul]; ring

/-- **Compactness on the rationals**: a uniformly bounded sequence of functions has a subsequence converging at every
rational (Tychonoff on `ℚ → ℝ`, first countable). -/
lemma exists_subseq_rat {F : ℕ → ℝ → ℝ} {B : ℝ} (hB : ∀ k τ, |F k τ| ≤ B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ q : ℚ, ∃ a, Tendsto (fun j => F (ψ j) q) atTop (𝓝 a) := by
  have hs : IsCompact (Set.univ.pi (fun _ : ℚ => Icc (-B) B)) := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ k, (fun q : ℚ => F k q) ∈ Set.univ.pi (fun _ : ℚ => Icc (-B) B) :=
    fun k => Set.mem_univ_pi.mpr fun q => abs_le.mp (hB k q)
  obtain ⟨a, -, ψ, hψ, hlim⟩ := hs.tendsto_subseq hmem
  exact ⟨ψ, hψ, fun q => ⟨a q, (tendsto_pi_nhds.mp hlim) q⟩⟩

/-- **Equi-Lipschitz plus convergence at the rationals gives uniform Cauchy on compacts.** -/
lemma uniform_cauchy_of_rat {F : ℕ → ℝ → ℝ} {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hLip : ∀ k τ τ', |F k τ - F k τ'| ≤ Lc * |τ - τ'|)
    (hq : ∀ q : ℚ, ∃ a, Tendsto (fun j => F j q) atTop (𝓝 a)) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∀ τ ∈ Icc 0 T, |F i τ - F j τ| ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * Lc / ε)
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hcauchy : ∀ m ∈ Finset.range (⌈T⌉₊ * (N + 1) + 1), ∀ᶠ J in atTop, ∀ i ≥ J, ∀ j ≥ J,
      |F i (((m : ℚ) / ((N : ℚ) + 1) : ℚ) : ℝ) - F j (((m : ℚ) / ((N : ℚ) + 1) : ℚ) : ℝ)| < ε / 3 := by
    intro m _
    obtain ⟨a, ha⟩ := hq ((m : ℚ) / ((N : ℚ) + 1))
    have hc := ha.cauchySeq
    rw [Metric.cauchySeq_iff] at hc
    obtain ⟨J, hJ⟩ := hc (ε / 3) (by positivity)
    filter_upwards [eventually_ge_atTop J] with J' hJ' i hi j hj
    have := hJ i (le_trans hJ' hi) j (le_trans hJ' hj)
    rwa [Real.dist_eq] at this
  obtain ⟨J, hJ⟩ := ((Filter.eventually_all_finset _).mpr hcauchy).exists
  refine ⟨J, fun i hi j hj τ hτ => ?_⟩
  have hτ0 : 0 ≤ τ * (N + 1) := mul_nonneg hτ.1 hN1.le
  have h1 : ((⌊τ * (N + 1)⌋₊ : ℕ) : ℝ) ≤ τ * (N + 1) := Nat.floor_le hτ0
  have h2 : τ * (N + 1) < ((⌊τ * (N + 1)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmM : ⌊τ * (N + 1)⌋₊ ∈ Finset.range (⌈T⌉₊ * (N + 1) + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have h3 : τ * (N + 1) ≤ (⌈T⌉₊ : ℝ) * (N + 1) :=
      mul_le_mul_of_nonneg_right (hτ.2.trans (Nat.le_ceil T)) hN1.le
    have : ((⌊τ * (N + 1)⌋₊ : ℕ) : ℝ) ≤ ((⌈T⌉₊ * (N + 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hq' := hJ _ hmM i hi j hj
  have hqcast : ((((⌊τ * (N + 1)⌋₊ : ℕ) : ℚ) / ((N : ℚ) + 1) : ℚ) : ℝ)
      = ((⌊τ * (N + 1)⌋₊ : ℕ) : ℝ) / ((N : ℝ) + 1) := by push_cast; ring
  rw [hqcast] at hq'
  set q : ℝ := ((⌊τ * (N + 1)⌋₊ : ℕ) : ℝ) / ((N : ℝ) + 1) with hqdef
  have h3 : q ≤ τ := by rw [hqdef, div_le_iff₀ hN1]; linarith
  have h4 : τ < q + 1 / (N + 1) := by
    rw [hqdef, ← add_div, lt_div_iff₀ hN1]; linarith
  have hdist : |τ - q| ≤ 1 / (N + 1) := by rw [abs_of_nonneg (by linarith)]; linarith
  have hLε : Lc * (1 / (N + 1)) ≤ ε / 3 := by
    rw [mul_one_div, div_le_iff₀ hN1]
    have := hN
    rw [div_lt_iff₀ hε] at this
    linarith
  have hi' := hLip i τ q
  have hj' := hLip j q τ
  rw [abs_sub_comm q τ] at hj'
  have hd := mul_le_mul_of_nonneg_left hdist hLc
  rw [abs_le] at hi' hj' ⊢
  rw [abs_lt] at hq'
  constructor <;> linarith [hi'.1, hi'.2, hj'.1, hj'.2, hq'.1, hq'.2]

/-- `∫₀^∞ ĝ² (k − k(0)) = π E(g)`. -/
lemma integral_sq_arch_sub (hg : IsWindow y g) :
    ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) = Real.pi * excessEnergy g := by
  have e : (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * (archKernel τ - archKernel 0))
      = (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
        - ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel 0 := by
    rw [← integral_sub (RH.Bet.integrableOn_sq_arch hg) ((integrableOn_sq hg).mul_const _)]
    congr 1; funext τ; ring
  rw [e, integral_mul_const]
  unfold excessEnergy
  rw [← integral_sq_spectral hg]
  have := Real.pi_pos
  field_simp

/-- **Cauchy in `L²`.** Normalised windows of a fixed level with bounded energy whose transforms are uniformly Cauchy on
compacts are Cauchy in `L²` (Plancherel on the differences; the tails are controlled by the energy). -/
lemma l2_cauchy {f : ℕ → ℝ → ℝ} (hf : ∀ i, IsWindow y (f i)) {K₁ : ℝ}
    (hE : ∀ i, excessEnergy (f i) ≤ K₁)
    (hunif : ∀ T, 0 ≤ T → ∀ ε, 0 < ε → ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∀ τ ∈ Icc 0 T,
      |cosTransform (f i) τ - cosTransform (f j) τ| ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∫ w, (f i w - f j w) ^ 2 ≤ ε := by
  obtain ⟨T, hT, hTk⟩ := exists_kernel_gap (8 * |K₁| / ε + 1)
  have hX : 0 ≤ 8 * |K₁| / ε := by positivity
  have hkT : archKernel 0 < archKernel T := by linarith
  set D := archKernel T - archKernel 0 with hDdef
  have hD : 8 * |K₁| / ε + 1 ≤ D := by rw [hDdef]; linarith
  have hDpos : 0 < D := by linarith
  have hpi := Real.pi_pos
  obtain ⟨δ, hδdef⟩ : ∃ d, d = min 1 (ε * Real.pi / (2 * (T + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact min_le_left _ _
  have hδε : δ ≤ ε * Real.pi / (2 * (T + 1)) := by rw [hδdef]; exact min_le_right _ _
  obtain ⟨J, hJ⟩ := hunif T hT.le δ hδ0
  refine ⟨J, fun i hi j hj => ?_⟩
  have hh := isWindow_add (hf i) (hf j) (-1)
  have hsq := integral_sq_spectral hh
  have hfi := integral_sq_arch_sub (hf i)
  have hfj := integral_sq_arch_sub (hf j)
  have hbound : ∀ τ ∈ Ioi (0 : ℝ), cosTransform (fun w => f i w + (-1) * f j w) τ ^ 2
      ≤ Set.indicator (Icc 0 T) (fun _ => δ ^ 2) τ
        + 2 / D * (cosTransform (f i) τ ^ 2 * (archKernel τ - archKernel 0)
          + cosTransform (f j) τ ^ 2 * (archKernel τ - archKernel 0)) := by
    intro τ hτ
    rw [cosTransform_add (hf i) (hf j)]
    have hk0 : 0 ≤ archKernel τ - archKernel 0 := by
      linarith [RH.Thesis.Golden.archKernel_mono le_rfl (le_of_lt hτ)]
    have hnn : 0 ≤ 2 / D * (cosTransform (f i) τ ^ 2 * (archKernel τ - archKernel 0)
          + cosTransform (f j) τ ^ 2 * (archKernel τ - archKernel 0)) := by
      have := div_pos two_pos hDpos; positivity
    by_cases hτT : τ ≤ T
    · rw [Set.indicator_of_mem (show τ ∈ Icc 0 T from ⟨le_of_lt hτ, hτT⟩)]
      have h := hJ i hi j hj τ ⟨le_of_lt hτ, hτT⟩
      have : (cosTransform (f i) τ + -1 * cosTransform (f j) τ) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        have e : cosTransform (f i) τ + -1 * cosTransform (f j) τ = cosTransform (f i) τ - cosTransform (f j) τ := by
          ring
        rw [e]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      linarith
    · rw [Set.indicator_of_notMem (fun h => hτT h.2), zero_add]
      have hkT' : archKernel T ≤ archKernel τ := RH.Thesis.Golden.archKernel_mono hT.le (le_of_lt (not_le.mp hτT))
      have h1 : 1 ≤ (archKernel τ - archKernel 0) / D := by rw [le_div_iff₀ hDpos]; linarith
      have h2 : (cosTransform (f i) τ + -1 * cosTransform (f j) τ) ^ 2
          ≤ 2 * (cosTransform (f i) τ ^ 2 + cosTransform (f j) τ ^ 2) := by
        nlinarith [sq_nonneg (cosTransform (f i) τ + cosTransform (f j) τ)]
      have h3 : 2 * (cosTransform (f i) τ ^ 2 + cosTransform (f j) τ ^ 2)
          ≤ 2 * (cosTransform (f i) τ ^ 2 + cosTransform (f j) τ ^ 2) * ((archKernel τ - archKernel 0) / D) := by
        have : 0 ≤ 2 * (cosTransform (f i) τ ^ 2 + cosTransform (f j) τ ^ 2) := by positivity
        nlinarith
      calc _ ≤ _ := h2
        _ ≤ _ := h3
        _ = _ := by field_simp
  have hindI : Integrable (Set.indicator (Icc 0 T) (fun _ : ℝ => δ ^ 2)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hAi : IntegrableOn (fun τ => cosTransform (f i) τ ^ 2 * (archKernel τ - archKernel 0)) (Ioi 0) :=
    ((RH.Bet.integrableOn_sq_arch (hf i)).sub ((integrableOn_sq (hf i)).mul_const (archKernel 0))).congr_fun
      (fun τ _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hAj : IntegrableOn (fun τ => cosTransform (f j) τ ^ 2 * (archKernel τ - archKernel 0)) (Ioi 0) :=
    ((RH.Bet.integrableOn_sq_arch (hf j)).sub ((integrableOn_sq (hf j)).mul_const (archKernel 0))).congr_fun
      (fun τ _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hmono : (∫ τ in Ioi (0 : ℝ), cosTransform (fun w => f i w + (-1) * f j w) τ ^ 2)
      ≤ ∫ τ in Ioi (0 : ℝ), (Set.indicator (Icc 0 T) (fun _ => δ ^ 2) τ
        + 2 / D * (cosTransform (f i) τ ^ 2 * (archKernel τ - archKernel 0)
          + cosTransform (f j) τ ^ 2 * (archKernel τ - archKernel 0))) :=
    setIntegral_mono_on (integrableOn_sq hh) (hindI.integrableOn.add ((hAi.add hAj).const_mul (2 / D)))
      measurableSet_Ioi hbound
  have e1 : (∫ τ in Ioi (0 : ℝ), Set.indicator (Icc 0 T) (fun _ => δ ^ 2) τ
        + 2 / D * (cosTransform (f i) τ ^ 2 * (archKernel τ - archKernel 0)
          + cosTransform (f j) τ ^ 2 * (archKernel τ - archKernel 0)))
      = (∫ τ in Ioi (0 : ℝ), Set.indicator (Icc 0 T) (fun _ => δ ^ 2) τ)
        + 2 / D * ((∫ τ in Ioi (0 : ℝ), cosTransform (f i) τ ^ 2 * (archKernel τ - archKernel 0))
          + ∫ τ in Ioi (0 : ℝ), cosTransform (f j) τ ^ 2 * (archKernel τ - archKernel 0)) := by
    have e1a : (∫ τ in Ioi (0 : ℝ), Set.indicator (Icc 0 T) (fun _ => δ ^ 2) τ
          + 2 / D * (cosTransform (f i) τ ^ 2 * (archKernel τ - archKernel 0)
            + cosTransform (f j) τ ^ 2 * (archKernel τ - archKernel 0)))
        = (∫ τ in Ioi (0 : ℝ), Set.indicator (Icc 0 T) (fun _ => δ ^ 2) τ)
          + ∫ τ in Ioi (0 : ℝ), 2 / D * (cosTransform (f i) τ ^ 2 * (archKernel τ - archKernel 0)
            + cosTransform (f j) τ ^ 2 * (archKernel τ - archKernel 0)) :=
      integral_add hindI.integrableOn ((hAi.add hAj).const_mul _)
    have e1b : (∫ τ in Ioi (0 : ℝ), cosTransform (f i) τ ^ 2 * (archKernel τ - archKernel 0)
            + cosTransform (f j) τ ^ 2 * (archKernel τ - archKernel 0))
        = (∫ τ in Ioi (0 : ℝ), cosTransform (f i) τ ^ 2 * (archKernel τ - archKernel 0))
          + ∫ τ in Ioi (0 : ℝ), cosTransform (f j) τ ^ 2 * (archKernel τ - archKernel 0) :=
      integral_add hAi hAj
    rw [e1a, integral_const_mul, e1b]
  have hind : (∫ τ in Ioi (0 : ℝ), Set.indicator (Icc 0 T) (fun _ => δ ^ 2) τ) ≤ δ ^ 2 * T := by
    calc (∫ τ in Ioi (0 : ℝ), Set.indicator (Icc 0 T) (fun _ => δ ^ 2) τ)
        ≤ ∫ τ, Set.indicator (Icc 0 T) (fun _ => δ ^ 2) τ :=
          setIntegral_le_integral hindI (Filter.Eventually.of_forall fun τ =>
            Set.indicator_nonneg (fun _ _ => sq_nonneg δ) τ)
      _ = δ ^ 2 * T := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hT.le, smul_eq_mul]; ring
  rw [e1, hfi, hfj] at hmono
  have hgoal : ∫ w, (f i w - f j w) ^ 2 = ∫ w, (f i w + (-1) * f j w) ^ 2 := by
    congr 1; funext w; ring
  rw [hgoal, ← hsq]
  have hEi := hE i
  have hEj := hE j
  have hδ2 : δ ^ 2 * T ≤ ε * Real.pi / 2 := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : δ * (T + 1) ≤ ε * Real.pi / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (T + 1))] at hδε; nlinarith
    nlinarith
  have htail : 2 / D * (Real.pi * excessEnergy (f i) + Real.pi * excessEnergy (f j)) ≤ ε * Real.pi / 2 := by
    have hK : excessEnergy (f i) + excessEnergy (f j) ≤ 2 * |K₁| := by linarith [le_abs_self K₁]
    have h8 : 8 * |K₁| / ε * ε = 8 * |K₁| := div_mul_cancel₀ _ hε.ne'
    have hDε : 8 * |K₁| ≤ D * ε := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]
    nlinarith [excessEnergy_nonneg (hf i), excessEnergy_nonneg (hf j)]
  have hfinal : (∫ τ in Ioi (0 : ℝ), cosTransform (fun w => f i w + (-1) * f j w) τ ^ 2) ≤ ε * Real.pi := by
    linarith
  calc 1 / Real.pi * (∫ τ in Ioi (0 : ℝ), cosTransform (fun w => f i w + (-1) * f j w) τ ^ 2)
      ≤ 1 / Real.pi * (ε * Real.pi) := mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = ε := by field_simp

/-- **The parallelogram law at a positive level**: for photon-free windows of a level where `W_x ≥ 0`,
`E(a − b) ≤ 2W_x(a) + 2W_x(b) + (2S(x) − k(0)) ∫ (a − b)²`. -/
lemma energy_diff_le {x : ℝ} (hpos : PosAt x y) {a b : ℝ → ℝ} (ha : IsWindow y a) (hb : IsWindow y b)
    (haM : poleMoment a = 0) (hbM : poleMoment b = 0) :
    excessEnergy (fun w => a w + (-1) * b w)
      ≤ 2 * weilForm x a + 2 * weilForm x b
        + (2 * RH.Thesis.Fib.combWeight x - archKernel 0) * ∫ w, (a w + (-1) * b w) ^ 2 := by
  have hp := hpos _ (isWindow_add ha hb 1) (by rw [poleMoment_add ha hb, haM, hbM]; ring)
  have hm : poleMoment (fun w => a w + (-1) * b w) = 0 := by rw [poleMoment_add ha hb, haM, hbM]; ring
  have e1 := weilForm_add x ha hb 1
  have e2 := weilForm_add x ha hb (-1)
  have hE := excessEnergy_le (isWindow_add ha hb (-1)) hm x
  rw [e1] at hp
  rw [e2] at hE
  linarith

end NullVector


/-! ## Part B, step 2: the `L²` limit and the convergence of its pairings -/

section NullLimit

lemma memLp_window (hg : IsWindow y g) : MemLp g 2 volume :=
  hg.smooth.continuous.memLp_of_hasCompactSupport (RH.Thesis.CC.window_hasCompactSupport hg)

/-- **The `L²` limit.** A sequence of windows of level `y` that is Cauchy in `L²` converges in `L²` to an even function
vanishing outside `[−log y/2, log y/2]`. -/
lemma exists_l2_limit {f : ℕ → ℝ → ℝ} (hf : ∀ i, IsWindow y (f i))
    (hc : ∀ ε, 0 < ε → ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∫ w, (f i w - f j w) ^ 2 ≤ ε) :
    ∃ gs : ℝ → ℝ, MemLp gs 2 volume ∧ (∀ w, gs (-w) = gs w) ∧ (∀ w, Real.log y / 2 < |w| → gs w = 0) ∧
      Tendsto (fun i => ∫ w, (f i w - gs w) ^ 2) atTop (𝓝 0) := by
  have hnorm : ∀ i j, ‖(memLp_window (hf i)).toLp (f i) - (memLp_window (hf j)).toLp (f j)‖ ^ 2
      = ∫ w, (f i w - f j w) ^ 2 := by
    intro i j
    rw [← MemLp.toLp_sub (memLp_window (hf i)) (memLp_window (hf j)), integral_sq_eq_norm_sq]
    simp only [Pi.sub_apply]
  have hcauchy : CauchySeq (fun i => (memLp_window (hf i)).toLp (f i)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨J, hJ⟩ := hc (ε ^ 2 / 2) (by positivity)
    refine ⟨J, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have h3 : ‖(memLp_window (hf i)).toLp (f i) - (memLp_window (hf j)).toLp (f j)‖ ^ 2 < ε ^ 2 := by
      rw [hnorm]; have := hJ i hi j hj; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h3
  obtain ⟨Gs, hGs⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hG'mem : MemLp (⇑Gs) 2 volume := Lp.memLp Gs
  have hdist : ∀ i, ‖(memLp_window (hf i)).toLp (f i) - Gs‖ ^ 2 = ∫ w, (f i w - Gs w) ^ 2 := by
    intro i
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((memLp_window (hf i)).toLp (f i)) Gs, (memLp_window (hf i)).coeFn_toLp]
      with w h1 h2
    simp only [h1, Pi.sub_apply, h2]
    simp [sq]
  have hlimG : Tendsto (fun i => ∫ w, (f i w - Gs w) ^ 2) atTop (𝓝 0) := by
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hGs).pow 2
    rw [zero_pow two_ne_zero] at h2
    exact h2.congr hdist
  have hneg : MemLp (fun w => Gs (-w)) 2 volume :=
    hG'mem.comp_measurePreserving (Measure.measurePreserving_neg volume)
  refine ⟨Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2)) (fun w => 1 / 2 * (Gs w + Gs (-w))),
    ((hG'mem.add hneg).const_mul (1 / 2)).indicator measurableSet_Icc, ?_, ?_, ?_⟩
  · intro w
    by_cases hw : w ∈ Icc (-(Real.log y / 2)) (Real.log y / 2)
    · have hw' : -w ∈ Icc (-(Real.log y / 2)) (Real.log y / 2) := ⟨by linarith [hw.2], by linarith [hw.1]⟩
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw', neg_neg, add_comm]
    · have hw' : -w ∉ Icc (-(Real.log y / 2)) (Real.log y / 2) := fun h =>
        hw ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  · intro w hw
    exact Set.indicator_of_notMem (show w ∉ Icc (-(Real.log y / 2)) (Real.log y / 2) from
      fun h => (not_le.mpr hw) (abs_le.mpr h)) _
  · have hmemi : ∀ i, MemLp (fun w => f i w - Gs w) 2 volume := fun i => (memLp_window (hf i)).sub hG'mem
    have hmemr : ∀ i, MemLp (fun w => f i (-w) - Gs (-w)) 2 volume := fun i =>
      (hmemi i).comp_measurePreserving (Measure.measurePreserving_neg volume)
    have hmems : ∀ i, MemLp (fun w => f i w - Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2))
        (fun w => 1 / 2 * (Gs w + Gs (-w))) w) 2 volume := fun i =>
      (memLp_window (hf i)).sub (((hG'mem.add hneg).const_mul (1 / 2)).indicator measurableSet_Icc)
    have hpt : ∀ i w, (f i w - Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2))
        (fun w => 1 / 2 * (Gs w + Gs (-w))) w) ^ 2
        ≤ ((f i w - Gs w) ^ 2 + (f i (-w) - Gs (-w)) ^ 2) / 2 := by
      intro i w
      by_cases hw : w ∈ Icc (-(Real.log y / 2)) (Real.log y / 2)
      · rw [Set.indicator_of_mem hw, (hf i).even w]
        nlinarith [sq_nonneg ((f i w - Gs w) - (f i w - Gs (-w)))]
      · have hw' : Real.log y / 2 < |w| := by
          rw [Set.mem_Icc, ← abs_le] at hw; exact not_le.mp hw
        rw [Set.indicator_of_notMem hw, (hf i).support w hw', sub_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    have hle : ∀ i, ∫ w, (f i w - Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2))
        (fun w => 1 / 2 * (Gs w + Gs (-w))) w) ^ 2 ≤ ∫ w, (f i w - Gs w) ^ 2 := by
      intro i
      have hint := ((hmemi i).integrable_sq.add (hmemr i).integrable_sq).div_const 2
      have := integral_mono (g := fun w => ((f i w - Gs w) ^ 2 + (f i (-w) - Gs (-w)) ^ 2) / 2)
        (hmems i).integrable_sq hint (hpt i)
      have e : (∫ w, ((f i w - Gs w) ^ 2 + (f i (-w) - Gs (-w)) ^ 2) / 2) = ∫ w, (f i w - Gs w) ^ 2 := by
        rw [integral_div]
        have e2 : (∫ w, (f i w - Gs w) ^ 2 + (f i (-w) - Gs (-w)) ^ 2)
            = (∫ w, (f i w - Gs w) ^ 2) + ∫ w, (f i (-w) - Gs (-w)) ^ 2 :=
          integral_add (hmemi i).integrable_sq (hmemr i).integrable_sq
        rw [e2, integral_neg_eq_self (fun w => (f i w - Gs w) ^ 2)]
        ring
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimG
      (fun i => integral_nonneg fun w => sq_nonneg _) hle

/-- Pairings converge along `L²` convergence: `∫ f_i φ → ∫ g φ`. -/
lemma tendsto_integral_mul_of_l2 {f : ℕ → ℝ → ℝ} {gs φ : ℝ → ℝ} (hf : ∀ i, MemLp (f i) 2 volume)
    (hgs : MemLp gs 2 volume) (hφ : MemLp φ 2 volume)
    (hlim : Tendsto (fun i => ∫ w, (f i w - gs w) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ w, f i w * φ w) atTop (𝓝 (∫ w, gs w * φ w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun i => Real.sqrt (∫ w, (f i w - gs w) ^ 2) * Real.sqrt (∫ w, φ w ^ 2)) atTop (𝓝 0) := by
    have := (hlim.sqrt).mul_const (Real.sqrt (∫ w, φ w ^ 2))
    rwa [Real.sqrt_zero, zero_mul] at this
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hs
  have e : (∫ w, f i w * φ w) - ∫ w, gs w * φ w = ∫ w, (f i w - gs w) * φ w := by
    rw [← integral_sub (integrable_mul_of_memLp (hf i) hφ) (integrable_mul_of_memLp hgs hφ)]
    congr 1; funext w; ring
  rw [Real.norm_eq_abs, e]
  exact abs_integral_mul_le_sqrt ((hf i).sub hgs) hφ

/-- Autocorrelations converge along `L²` convergence with bounded norms. -/
lemma tendsto_autocorr_of_l2 {f : ℕ → ℝ → ℝ} {gs : ℝ → ℝ} (hf : ∀ i, MemLp (f i) 2 volume)
    (hgs : MemLp gs 2 volume) {C : ℝ} (hC : ∀ i, ∫ w, f i w ^ 2 ≤ C)
    (hlim : Tendsto (fun i => ∫ w, (f i w - gs w) ^ 2) atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun i => autocorr (f i) u) atTop (𝓝 (autocorr gs u)) := by
  have htr : ∀ {h : ℝ → ℝ}, MemLp h 2 volume → MemLp (fun w => h (w + u)) 2 volume := fun hh =>
    hh.comp_measurePreserving (measurePreserving_add_right volume u)
  have hsh : ∀ h : ℝ → ℝ, (∫ w, h (w + u) ^ 2) = ∫ w, h w ^ 2 := fun h =>
    integral_add_right_eq_self (fun w => h w ^ 2) u
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun i => Real.sqrt (∫ w, (f i w - gs w) ^ 2) * (Real.sqrt C + Real.sqrt (∫ w, gs w ^ 2)))
      atTop (𝓝 0) := by
    have := (hlim.sqrt).mul_const (Real.sqrt C + Real.sqrt (∫ w, gs w ^ 2))
    rwa [Real.sqrt_zero, zero_mul] at this
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hs
  have hd : MemLp (fun w => f i w - gs w) 2 volume := (hf i).sub hgs
  have i1 : Integrable (fun w => (f i w - gs w) * f i (w + u)) := integrable_mul_of_memLp hd (htr (hf i))
  have i2 : Integrable (fun w => gs w * (f i (w + u) - gs (w + u))) := integrable_mul_of_memLp hgs (htr hd)
  have i3 : Integrable (fun w => f i w * f i (w + u)) := integrable_mul_of_memLp (hf i) (htr (hf i))
  have i4 : Integrable (fun w => gs w * gs (w + u)) := integrable_mul_of_memLp hgs (htr hgs)
  have e1 : (∫ w, (f i w - gs w) * f i (w + u) + gs w * (f i (w + u) - gs (w + u)))
      = (∫ w, (f i w - gs w) * f i (w + u)) + ∫ w, gs w * (f i (w + u) - gs (w + u)) := integral_add i1 i2
  have e2 : (∫ w, f i w * f i (w + u) - gs w * gs (w + u))
      = (∫ w, f i w * f i (w + u)) - ∫ w, gs w * gs (w + u) := integral_sub i3 i4
  have e : autocorr (f i) u - autocorr gs u
      = (∫ w, (f i w - gs w) * f i (w + u)) + ∫ w, gs w * (f i (w + u) - gs (w + u)) := by
    unfold autocorr
    rw [← e1, ← e2]
    congr 1; funext w; ring
  rw [Real.norm_eq_abs, e]
  have h1 : |∫ w, (f i w - gs w) * f i (w + u)|
      ≤ Real.sqrt (∫ w, (f i w - gs w) ^ 2) * Real.sqrt (∫ w, f i (w + u) ^ 2) :=
    abs_integral_mul_le_sqrt hd (htr (hf i))
  have h2 : |∫ w, gs w * (f i (w + u) - gs (w + u))|
      ≤ Real.sqrt (∫ w, gs w ^ 2) * Real.sqrt (∫ w, (f i (w + u) - gs (w + u)) ^ 2) :=
    abs_integral_mul_le_sqrt hgs (htr hd)
  have s1 : (∫ w, f i (w + u) ^ 2) = ∫ w, f i w ^ 2 := integral_add_right_eq_self (fun w => f i w ^ 2) u
  have s2 : (∫ w, (f i (w + u) - gs (w + u)) ^ 2) = ∫ w, (f i w - gs w) ^ 2 :=
    integral_add_right_eq_self (fun w => (f i w - gs w) ^ 2) u
  rw [s1] at h1
  rw [s2] at h2
  have h3 : Real.sqrt (∫ w, f i w ^ 2) ≤ Real.sqrt C := Real.sqrt_le_sqrt (hC i)
  have h4 := abs_add_le (∫ w, (f i w - gs w) * f i (w + u)) (∫ w, gs w * (f i (w + u) - gs (w + u)))
  have h5 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (∫ w, (f i w - gs w) ^ 2))
  nlinarith [Real.sqrt_nonneg (∫ w, gs w ^ 2), Real.sqrt_nonneg (∫ w, (f i w - gs w) ^ 2)]

/-- A bounded measurable function supported on `[−L, L]` lies in `L²`. -/
lemma memLp_indicator_bdd {L M : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hM : ∀ w, |w| ≤ L → |φ w| ≤ M) :
    MemLp (Set.indicator (Icc (-L) L) φ) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Icc]
  refine MemLp.of_bound hφ.aestronglyMeasurable M ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun w hw => by rw [Real.norm_eq_abs]; exact hM w (abs_le.mpr hw)

/-- For `f` vanishing outside `[−L, L]`: `∫ f φ = ∫ f · 1_{[−L,L]} φ`. -/
lemma integral_mul_indicator_eq {L : ℝ} {f : ℝ → ℝ} (hsupp : ∀ w, L < |w| → f w = 0) (φ : ℝ → ℝ) :
    ∫ w, f w * φ w = ∫ w, f w * Set.indicator (Icc (-L) L) φ w := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ Icc (-L) L
  · simp only [Set.indicator_of_mem hw]
  · have hw' : L < |w| := by rw [Set.mem_Icc, ← abs_le] at hw; exact not_le.mp hw
    simp only [hsupp w hw', zero_mul]

end NullLimit


/-! ## Part B, step 3: Fatou and the archimedean term of the limit -/

section NullAssembly

/-- **Fatou**, real form: nonnegative integrable `F_i → G` pointwise with `∫ F_i ≤ C` eventually gives `G` integrable with
`∫ G ≤ C`. -/
lemma fatou_real {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hF0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ F i x)
    (hFm : ∀ i, Measurable (F i)) (hFi : ∀ i, Integrable (F i) μ)
    (hlim : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (G x))) {C : ℝ}
    (hC : ∀ᶠ i in atTop, ∫ x, F i x ∂μ ≤ C) : Integrable G μ ∧ ∫ x, G x ∂μ ≤ C := by
  have hGm : Measurable G := measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr hlim)
  have hG0 : ∀ᵐ x ∂μ, 0 ≤ G x := by
    have : ∀ᵐ x ∂μ, ∀ i, 0 ≤ F i x := ae_all_iff.mpr hF0
    filter_upwards [this] with x hx
    exact ge_of_tendsto' (hlim x) hx
  have hC0 : 0 ≤ C := by
    obtain ⟨i, hi⟩ := hC.exists
    exact le_trans (integral_nonneg_of_ae (hF0 i)) hi
  have hlin : ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal C := by
    have h1 : ∀ x, ENNReal.ofReal (G x) = liminf (fun i => ENNReal.ofReal (F i x)) atTop := fun x =>
      (((ENNReal.continuous_ofReal.tendsto _).comp (hlim x)).liminf_eq).symm
    calc ∫⁻ x, ENNReal.ofReal (G x) ∂μ = ∫⁻ x, liminf (fun i => ENNReal.ofReal (F i x)) atTop ∂μ :=
          lintegral_congr h1
      _ ≤ liminf (fun i => ∫⁻ x, ENNReal.ofReal (F i x) ∂μ) atTop :=
          lintegral_liminf_le (fun i => (hFm i).ennreal_ofReal)
      _ = liminf (fun i => ENNReal.ofReal (∫ x, F i x ∂μ)) atTop := by
          congr 1; funext i; exact (ofReal_integral_eq_lintegral_ofReal (hFi i) (hF0 i)).symm
      _ ≤ ENNReal.ofReal C :=
          Filter.liminf_le_of_frequently_le' (hC.mono fun i hi => ENNReal.ofReal_le_ofReal hi).frequently
  have hint : Integrable G μ := ⟨hGm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hG0).mpr
    (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hG0 hGm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC0 hlin

/-- The spectral weight `1 + (k(τ) − k(0))` of the energy norm. -/
noncomputable def wt (τ : ℝ) : ℝ := 1 + (archKernel τ - archKernel 0)

lemma continuous_wt : Continuous wt := by
  unfold wt; have := RH.ArchEnclosure.continuous_archKernel; fun_prop

lemma wt_ge_one {τ : ℝ} (hτ : 0 ≤ τ) : 1 ≤ wt τ := by
  unfold wt; linarith [RH.Thesis.Golden.archKernel_mono le_rfl hτ]

lemma integrableOn_sq_wt (hg : IsWindow y g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * wt τ) (Ioi 0) := by
  have h := (integrableOn_sq hg).add
    ((RH.Bet.integrableOn_sq_arch hg).sub ((integrableOn_sq hg).mul_const (archKernel 0)))
  refine h.congr_fun (fun τ _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Pi.sub_apply, wt]; ring

lemma integral_sq_wt (hg : IsWindow y g) :
    ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * wt τ
      = Real.pi * (∫ w, g w ^ 2) + Real.pi * excessEnergy g := by
  have hA : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0)) (Ioi 0) :=
    ((RH.Bet.integrableOn_sq_arch hg).sub ((integrableOn_sq hg).mul_const (archKernel 0))).congr_fun
      (fun τ _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have e1 : (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 + cosTransform g τ ^ 2 * (archKernel τ - archKernel 0))
      = (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2)
        + ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) :=
    integral_add (integrableOn_sq hg) hA
  have e : (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * wt τ)
      = ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 + cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
    congr 1; funext τ; unfold wt; ring
  rw [e, e1, integral_sq_arch_sub hg, ← integral_sq_spectral hg]
  have := Real.pi_pos
  field_simp

lemma amgm_abs {x z t : ℝ} (ht : 0 < t) : |x| * |z| ≤ (t * x ^ 2 + 1 / t * z ^ 2) / 2 := by
  have h1 : 2 * t * (|x| * |z|) ≤ t ^ 2 * x ^ 2 + z ^ 2 := by
    nlinarith [sq_nonneg (t * |x| - |z|), sq_abs x, sq_abs z]
  have e : (t * x ^ 2 + 1 / t * z ^ 2) / 2 = (t ^ 2 * x ^ 2 + z ^ 2) / (2 * t) := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

lemma abs_archKernel_le_wt {τ : ℝ} (hτ : 0 ≤ τ) : |archKernel τ| ≤ (|archKernel 0| + 1) * wt τ := by
  have hd : 0 ≤ archKernel τ - archKernel 0 := by linarith [RH.Thesis.Golden.archKernel_mono le_rfl hτ]
  have h1 : |archKernel τ| ≤ |archKernel 0| + (archKernel τ - archKernel 0) := by
    have := abs_sub_abs_le_abs_sub (archKernel τ) (archKernel 0)
    rw [abs_of_nonneg hd] at this; linarith
  unfold wt
  nlinarith [abs_nonneg (archKernel 0)]

lemma ae_wt_nonneg : ∀ᵐ τ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ wt τ := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Filter.Eventually.of_forall fun τ hτ => le_trans zero_le_one (wt_ge_one (le_of_lt hτ))

/-- **Fatou on the spectral side**: pointwise convergence plus a Cauchy bound in the weighted norm gives
`∫₀^∞ (a_j − a)² w ≤ ε` for large `j`. -/
lemma spectral_fatou {f : ℕ → ℝ → ℝ} (hf : ∀ i, IsWindow y (f i)) {a : ℝ → ℝ}
    (hpt : ∀ τ, Tendsto (fun i => cosTransform (f i) τ) atTop (𝓝 (a τ)))
    (hspec : ∀ ε, 0 < ε → ∃ J, ∀ i ≥ J, ∀ j ≥ J,
      ∫ τ in Ioi (0 : ℝ), (cosTransform (f i) τ - cosTransform (f j) τ) ^ 2 * wt τ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : ∃ J, ∀ j ≥ J,
      IntegrableOn (fun τ => (cosTransform (f j) τ - a τ) ^ 2 * wt τ) (Ioi 0) ∧
        ∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ ≤ ε := by
  have hcont : ∀ i, Continuous (cosTransform (f i)) := fun i => (cosTransform_decay' (hf i)).1
  have hdiffI : ∀ i j, IntegrableOn (fun τ => (cosTransform (f i) τ - cosTransform (f j) τ) ^ 2 * wt τ)
      (Ioi 0) := by
    intro i j
    refine (integrableOn_sq_wt (isWindow_add (hf i) (hf j) (-1))).congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [cosTransform_add (hf i) (hf j)]; ring
  obtain ⟨J, hJ⟩ := hspec ε hε
  refine ⟨J, fun j hj => ?_⟩
  exact fatou_real (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun i τ => (cosTransform (f j) τ - cosTransform (f i) τ) ^ 2 * wt τ)
    (G := fun τ => (cosTransform (f j) τ - a τ) ^ 2 * wt τ)
    (fun i => ae_wt_nonneg.mono fun τ hτ => mul_nonneg (sq_nonneg _) hτ)
    (fun i => ((((hcont j).sub (hcont i)).pow 2).mul continuous_wt).measurable)
    (fun i => hdiffI j i)
    (fun τ => (((tendsto_const_nhds.sub (hpt τ)).pow 2).mul_const (wt τ)))
    (Filter.eventually_atTop.mpr ⟨J, fun i hi => hJ j hj i hi⟩)

lemma measurable_of_pt {f : ℕ → ℝ → ℝ} (hf : ∀ i, IsWindow y (f i)) {a : ℝ → ℝ}
    (hpt : ∀ τ, Tendsto (fun i => cosTransform (f i) τ) atTop (𝓝 (a τ))) : Measurable a :=
  measurable_of_tendsto_metrizable (fun i => (cosTransform_decay' (hf i)).1.measurable) (tendsto_pi_nhds.mpr hpt)

/-- The limit transform is in the weighted space, and `a² k` is integrable on `(0, ∞)`. -/
lemma spectral_limit_integrable (hg : IsWindow y g) {a : ℝ → ℝ} (ham : Measurable a)
    (hd : IntegrableOn (fun τ => (cosTransform g τ - a τ) ^ 2 * wt τ) (Ioi 0)) :
    IntegrableOn (fun τ => a τ ^ 2 * wt τ) (Ioi 0) ∧ IntegrableOn (fun τ => a τ ^ 2 * archKernel τ) (Ioi 0) := by
  have haw : IntegrableOn (fun τ => a τ ^ 2 * wt τ) (Ioi 0) := by
    refine Integrable.mono' (((integrableOn_sq_wt hg).const_mul 2).add (hd.const_mul 2))
      ((ham.pow_const 2).mul continuous_wt.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_wt_nonneg] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hτ)]
    have h : a τ ^ 2 ≤ 2 * cosTransform g τ ^ 2 + 2 * (cosTransform g τ - a τ) ^ 2 := by
      nlinarith [sq_nonneg (2 * cosTransform g τ - a τ)]
    have := mul_le_mul_of_nonneg_right h hτ
    simp only [Pi.add_apply]
    linarith
  refine ⟨haw, ?_⟩
  refine Integrable.mono' (haw.const_mul (|archKernel 0| + 1))
    ((ham.pow_const 2).mul RH.ArchEnclosure.continuous_archKernel.measurable).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun τ hτ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have := mul_le_mul_of_nonneg_left (abs_archKernel_le_wt (le_of_lt hτ)) (sq_nonneg (a τ))
  linarith

/-- The pointwise estimate `|(b² − a²) k| ≤ C_k (t (b − a)² + (b + a)²/t) w / 2`, integrated. -/
lemma arch_diff_le {b a : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hbk : IntegrableOn (fun τ => b τ ^ 2 * archKernel τ) (Ioi 0))
    (hak : IntegrableOn (fun τ => a τ ^ 2 * archKernel τ) (Ioi 0))
    (hdI : IntegrableOn (fun τ => (b τ - a τ) ^ 2 * wt τ) (Ioi 0))
    (hsI : IntegrableOn (fun τ => (b τ + a τ) ^ 2 * wt τ) (Ioi 0)) :
    |(∫ τ in Ioi (0 : ℝ), b τ ^ 2 * archKernel τ) - ∫ τ in Ioi (0 : ℝ), a τ ^ 2 * archKernel τ|
      ≤ (|archKernel 0| + 1) * (t * (∫ τ in Ioi (0 : ℝ), (b τ - a τ) ^ 2 * wt τ)
        + 1 / t * ∫ τ in Ioi (0 : ℝ), (b τ + a τ) ^ 2 * wt τ) / 2 := by
  have hCk : 0 ≤ |archKernel 0| + 1 := by positivity
  have hbnd : ∀ᵐ τ ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖b τ ^ 2 * archKernel τ - a τ ^ 2 * archKernel τ‖
        ≤ (|archKernel 0| + 1) * (t * ((b τ - a τ) ^ 2 * wt τ) + 1 / t * ((b τ + a τ) ^ 2 * wt τ)) / 2 := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun τ hτ => ?_
    have hw := wt_ge_one (le_of_lt hτ)
    have hkτ := abs_archKernel_le_wt (le_of_lt hτ)
    have hxz : b τ ^ 2 * archKernel τ - a τ ^ 2 * archKernel τ = (b τ - a τ) * (b τ + a τ) * archKernel τ := by ring
    rw [Real.norm_eq_abs, hxz, abs_mul, abs_mul]
    have hamgm := amgm_abs (x := b τ - a τ) (z := b τ + a τ) ht
    have hR0 : 0 ≤ (t * (b τ - a τ) ^ 2 + 1 / t * (b τ + a τ) ^ 2) / 2 := by positivity
    have := mul_le_mul hamgm hkτ (abs_nonneg _) hR0
    calc |b τ - a τ| * |b τ + a τ| * |archKernel τ|
        ≤ (t * (b τ - a τ) ^ 2 + 1 / t * (b τ + a τ) ^ 2) / 2 * ((|archKernel 0| + 1) * wt τ) := this
      _ = _ := by ring
  have hR : Integrable (fun τ => (|archKernel 0| + 1) * (t * ((b τ - a τ) ^ 2 * wt τ)
      + 1 / t * ((b τ + a τ) ^ 2 * wt τ)) / 2) (volume.restrict (Ioi (0 : ℝ))) :=
    (((hdI.const_mul t).add (hsI.const_mul (1 / t))).const_mul _).div_const 2
  have hmain := norm_integral_le_of_norm_le hR hbnd
  have e1 : (∫ τ in Ioi (0 : ℝ), b τ ^ 2 * archKernel τ - a τ ^ 2 * archKernel τ)
      = (∫ τ in Ioi (0 : ℝ), b τ ^ 2 * archKernel τ) - ∫ τ in Ioi (0 : ℝ), a τ ^ 2 * archKernel τ :=
    integral_sub hbk hak
  have e3 : (∫ τ in Ioi (0 : ℝ), t * ((b τ - a τ) ^ 2 * wt τ) + 1 / t * ((b τ + a τ) ^ 2 * wt τ))
      = (∫ τ in Ioi (0 : ℝ), t * ((b τ - a τ) ^ 2 * wt τ))
        + ∫ τ in Ioi (0 : ℝ), 1 / t * ((b τ + a τ) ^ 2 * wt τ) :=
    integral_add (hdI.const_mul t) (hsI.const_mul (1 / t))
  rw [e1, integral_div, integral_const_mul, e3, integral_const_mul, integral_const_mul, Real.norm_eq_abs] at hmain
  exact hmain

/-- **The archimedean term passes to the limit.** If the transforms of windows converge pointwise to `a` and are Cauchy in
the weighted norm `∫₀^∞ (·)² (1 + k − k(0))`, then `a² k` is integrable on `(0, ∞)` and `∫₀^∞ a_i² k → ∫₀^∞ a² k`. -/
lemma tendsto_arch_of_spectral {f : ℕ → ℝ → ℝ} (hf : ∀ i, IsWindow y (f i)) {a : ℝ → ℝ}
    (hpt : ∀ τ, Tendsto (fun i => cosTransform (f i) τ) atTop (𝓝 (a τ)))
    (hspec : ∀ ε, 0 < ε → ∃ J, ∀ i ≥ J, ∀ j ≥ J,
      ∫ τ in Ioi (0 : ℝ), (cosTransform (f i) τ - cosTransform (f j) τ) ^ 2 * wt τ ≤ ε) :
    IntegrableOn (fun τ => a τ ^ 2 * archKernel τ) (Ioi 0) ∧
      Tendsto (fun i => ∫ τ in Ioi (0 : ℝ), cosTransform (f i) τ ^ 2 * archKernel τ) atTop
        (𝓝 (∫ τ in Ioi (0 : ℝ), a τ ^ 2 * archKernel τ)) := by
  have ham := measurable_of_pt hf hpt
  obtain ⟨J₁, hJ₁⟩ := spectral_fatou hf hpt hspec one_pos
  obtain ⟨haw, hak⟩ := spectral_limit_integrable (hf J₁) ham (hJ₁ J₁ le_rfl).1
  refine ⟨hak, ?_⟩
  obtain ⟨M₀, hM₀⟩ : ∃ M, M = ∫ τ in Ioi (0 : ℝ), a τ ^ 2 * wt τ := ⟨_, rfl⟩
  have hM₀0 : 0 ≤ M₀ := by
    rw [hM₀]; exact setIntegral_nonneg_of_ae_restrict (ae_wt_nonneg.mono fun τ hτ => mul_nonneg (sq_nonneg _) hτ)
  obtain ⟨Ck, hCkdef⟩ : ∃ C, C = |archKernel 0| + 1 := ⟨_, rfl⟩
  have hCk : 0 < Ck := by rw [hCkdef]; positivity
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨t, htdef⟩ : ∃ t, t = 2 * Ck * (6 * M₀ + 4) / δ + 1 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; positivity
  obtain ⟨J₂, hJ₂⟩ := spectral_fatou hf hpt hspec (ε := δ / (2 * (Ck * t + 1))) (by positivity)
  refine ⟨max J₁ J₂, fun j hj => ?_⟩
  obtain ⟨hdI, hdle⟩ := hJ₂ j (le_trans (le_max_right _ _) hj)
  have hdle1 := (hJ₁ j (le_trans (le_max_left _ _) hj)).2
  have hjw := integrableOn_sq_wt (hf j)
  have hcj := (cosTransform_decay' (hf j)).1
  have hsumI : IntegrableOn (fun τ => (cosTransform (f j) τ + a τ) ^ 2 * wt τ) (Ioi 0) := by
    refine Integrable.mono' ((hjw.const_mul 2).add (haw.const_mul 2))
      (((hcj.measurable.add ham).pow_const 2).mul continuous_wt.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_wt_nonneg] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hτ)]
    have h : (cosTransform (f j) τ + a τ) ^ 2 ≤ 2 * cosTransform (f j) τ ^ 2 + 2 * a τ ^ 2 := by
      nlinarith [sq_nonneg (cosTransform (f j) τ - a τ)]
    have := mul_le_mul_of_nonneg_right h hτ
    simp only [Pi.add_apply]
    linarith
  have hjle : (∫ τ in Ioi (0 : ℝ), cosTransform (f j) τ ^ 2 * wt τ) ≤ 2 * M₀ + 2 := by
    have hb : (∫ τ in Ioi (0 : ℝ), cosTransform (f j) τ ^ 2 * wt τ)
        ≤ ∫ τ in Ioi (0 : ℝ), (2 * (a τ ^ 2 * wt τ) + 2 * ((cosTransform (f j) τ - a τ) ^ 2 * wt τ)) := by
      refine integral_mono_ae hjw ((haw.const_mul 2).add (hdI.const_mul 2)) ?_
      filter_upwards [ae_wt_nonneg] with τ hτ
      have h : cosTransform (f j) τ ^ 2 ≤ 2 * a τ ^ 2 + 2 * (cosTransform (f j) τ - a τ) ^ 2 := by
        nlinarith [sq_nonneg (cosTransform (f j) τ - 2 * a τ)]
      have := mul_le_mul_of_nonneg_right h hτ
      linarith
    have e : (∫ τ in Ioi (0 : ℝ), (2 * (a τ ^ 2 * wt τ) + 2 * ((cosTransform (f j) τ - a τ) ^ 2 * wt τ)))
        = 2 * (∫ τ in Ioi (0 : ℝ), a τ ^ 2 * wt τ)
          + 2 * ∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ := by
      rw [integral_add (haw.const_mul 2) (hdI.const_mul 2), integral_const_mul, integral_const_mul]
    rw [← hM₀] at e
    linarith
  have hsle : (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ + a τ) ^ 2 * wt τ) ≤ 6 * M₀ + 4 := by
    have hb : (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ + a τ) ^ 2 * wt τ)
        ≤ ∫ τ in Ioi (0 : ℝ), (2 * (cosTransform (f j) τ ^ 2 * wt τ) + 2 * (a τ ^ 2 * wt τ)) := by
      refine integral_mono_ae hsumI ((hjw.const_mul 2).add (haw.const_mul 2)) ?_
      filter_upwards [ae_wt_nonneg] with τ hτ
      have h : (cosTransform (f j) τ + a τ) ^ 2 ≤ 2 * cosTransform (f j) τ ^ 2 + 2 * a τ ^ 2 := by
        nlinarith [sq_nonneg (cosTransform (f j) τ - a τ)]
      have := mul_le_mul_of_nonneg_right h hτ
      linarith
    have e : (∫ τ in Ioi (0 : ℝ), (2 * (cosTransform (f j) τ ^ 2 * wt τ) + 2 * (a τ ^ 2 * wt τ)))
        = 2 * (∫ τ in Ioi (0 : ℝ), cosTransform (f j) τ ^ 2 * wt τ) + 2 * ∫ τ in Ioi (0 : ℝ), a τ ^ 2 * wt τ := by
      rw [integral_add (hjw.const_mul 2) (haw.const_mul 2), integral_const_mul, integral_const_mul]
    rw [← hM₀] at e
    linarith
  have hmain := arch_diff_le ht0 (RH.Bet.integrableOn_sq_arch (hf j)) hak hdI hsumI
  rw [← hCkdef] at hmain
  rw [Real.dist_eq]
  have hA : Ck * (t * (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ)) ≤ δ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdle (mul_nonneg hCk.le ht0.le)
    have h2 : Ck * t * (δ / (2 * (Ck * t + 1))) ≤ δ / 2 := by
      rw [show Ck * t * (δ / (2 * (Ck * t + 1))) = δ / 2 * (Ck * t / (Ck * t + 1)) by field_simp]
      have : Ck * t / (Ck * t + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    calc Ck * (t * (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ))
        = Ck * t * (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ) := by ring
      _ ≤ _ := h1
      _ ≤ _ := h2
  have hB : Ck * (1 / t * ∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ + a τ) ^ 2 * wt τ) < δ := by
    have h1 := mul_le_mul_of_nonneg_left hsle (mul_nonneg hCk.le (by positivity : (0 : ℝ) ≤ 1 / t))
    have h2 : Ck * (1 / t) * (6 * M₀ + 4) < δ := by
      rw [show Ck * (1 / t) * (6 * M₀ + 4) = Ck * (6 * M₀ + 4) / t by ring, div_lt_iff₀ ht0, htdef]
      have hδ' : 2 * Ck * (6 * M₀ + 4) / δ * δ = 2 * Ck * (6 * M₀ + 4) := div_mul_cancel₀ _ hδ.ne'
      have : 0 < Ck * (6 * M₀ + 4) := by positivity
      nlinarith
    calc Ck * (1 / t * ∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ + a τ) ^ 2 * wt τ)
        = Ck * (1 / t) * ∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ + a τ) ^ 2 * wt τ := by ring
      _ ≤ _ := h1
      _ < _ := h2
  have e : Ck * (t * (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ)
      + 1 / t * ∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ + a τ) ^ 2 * wt τ) / 2
      = (Ck * (t * (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ))
        + Ck * (1 / t * ∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ + a τ) ^ 2 * wt τ)) / 2 := by ring
  rw [e] at hmain
  linarith


/-- `|b c k| ≤ C_k (t b² + c²/t) w / 2` on `τ ≥ 0`, `C_k = |k(0)| + 1`. -/
lemma abs_mul_arch_le_wt {b c t τ : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t) :
    |b * c * archKernel τ| ≤ (|archKernel 0| + 1) * (t * (b ^ 2 * wt τ) + 1 / t * (c ^ 2 * wt τ)) / 2 := by
  have hw := wt_ge_one hτ
  have hkτ := abs_archKernel_le_wt hτ
  rw [abs_mul, abs_mul]
  have hamgm := amgm_abs (x := b) (z := c) ht
  have hR0 : 0 ≤ (t * b ^ 2 + 1 / t * c ^ 2) / 2 := by positivity
  have := mul_le_mul hamgm hkτ (abs_nonneg _) hR0
  calc |b| * |c| * |archKernel τ| ≤ (t * b ^ 2 + 1 / t * c ^ 2) / 2 * ((|archKernel 0| + 1) * wt τ) := this
    _ = _ := by ring

lemma integrableOn_mul_arch_of_wt {b c : ℝ → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hbw : IntegrableOn (fun τ => b τ ^ 2 * wt τ) (Ioi 0)) (hcw : IntegrableOn (fun τ => c τ ^ 2 * wt τ) (Ioi 0)) :
    IntegrableOn (fun τ => b τ * c τ * archKernel τ) (Ioi 0) := by
  refine Integrable.mono' ((((hbw.const_mul 1).add (hcw.const_mul (1 / 1))).const_mul (|archKernel 0| + 1)).div_const 2)
    ((hb.mul hc).mul RH.ArchEnclosure.continuous_archKernel.measurable).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun τ hτ => ?_
  rw [Real.norm_eq_abs]
  exact abs_mul_arch_le_wt (b := b τ) (c := c τ) (le_of_lt hτ) one_pos

lemma abs_integral_mul_arch_le {b c : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hbw : IntegrableOn (fun τ => b τ ^ 2 * wt τ) (Ioi 0)) (hcw : IntegrableOn (fun τ => c τ ^ 2 * wt τ) (Ioi 0)) :
    |∫ τ in Ioi (0 : ℝ), b τ * c τ * archKernel τ|
      ≤ (|archKernel 0| + 1) * (t * (∫ τ in Ioi (0 : ℝ), b τ ^ 2 * wt τ)
        + 1 / t * ∫ τ in Ioi (0 : ℝ), c τ ^ 2 * wt τ) / 2 := by
  have hR : Integrable (fun τ => (|archKernel 0| + 1) * (t * (b τ ^ 2 * wt τ) + 1 / t * (c τ ^ 2 * wt τ)) / 2)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((hbw.const_mul t).add (hcw.const_mul (1 / t))).const_mul _).div_const 2
  have hbnd : ∀ᵐ τ ∂(volume.restrict (Ioi (0 : ℝ))), ‖b τ * c τ * archKernel τ‖
      ≤ (|archKernel 0| + 1) * (t * (b τ ^ 2 * wt τ) + 1 / t * (c τ ^ 2 * wt τ)) / 2 := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun τ hτ => by
      rw [Real.norm_eq_abs]; exact abs_mul_arch_le_wt (le_of_lt hτ) ht
  have hmain := norm_integral_le_of_norm_le hR hbnd
  have e3 : (∫ τ in Ioi (0 : ℝ), t * (b τ ^ 2 * wt τ) + 1 / t * (c τ ^ 2 * wt τ))
      = (∫ τ in Ioi (0 : ℝ), t * (b τ ^ 2 * wt τ)) + ∫ τ in Ioi (0 : ℝ), 1 / t * (c τ ^ 2 * wt τ) :=
    integral_add (hbw.const_mul t) (hcw.const_mul (1 / t))
  rw [integral_div, integral_const_mul, e3, integral_const_mul, integral_const_mul, Real.norm_eq_abs] at hmain
  exact hmain

/-- **The archimedean RH.ConnectWeil.crossAutocorr term passes to the limit**: under the hypotheses of `tendsto_arch_of_spectral`, for a window
`h` of the same level, `a ĥ k` is integrable on `(0, ∞)` and `∫₀^∞ â_j ĥ k → ∫₀^∞ a ĥ k`. -/
lemma tendsto_arch_cross {f : ℕ → ℝ → ℝ} (hf : ∀ i, IsWindow y (f i)) (hh : IsWindow y h) {a : ℝ → ℝ}
    (hpt : ∀ τ, Tendsto (fun i => cosTransform (f i) τ) atTop (𝓝 (a τ)))
    (hspec : ∀ ε, 0 < ε → ∃ J, ∀ i ≥ J, ∀ j ≥ J,
      ∫ τ in Ioi (0 : ℝ), (cosTransform (f i) τ - cosTransform (f j) τ) ^ 2 * wt τ ≤ ε) :
    IntegrableOn (fun τ => a τ * cosTransform h τ * archKernel τ) (Ioi 0) ∧
      Tendsto (fun i => ∫ τ in Ioi (0 : ℝ), cosTransform (f i) τ * cosTransform h τ * archKernel τ) atTop
        (𝓝 (∫ τ in Ioi (0 : ℝ), a τ * cosTransform h τ * archKernel τ)) := by
  have ham := measurable_of_pt hf hpt
  have hhm : Measurable (cosTransform h) := (cosTransform_decay' hh).1.measurable
  have hhw := integrableOn_sq_wt hh
  obtain ⟨J₁, hJ₁⟩ := spectral_fatou hf hpt hspec one_pos
  have hdiff : ∀ j, IntegrableOn (fun τ => (cosTransform (f j) τ - a τ) ^ 2 * wt τ) (Ioi 0) →
      IntegrableOn (fun τ => (cosTransform (f j) τ - a τ) * cosTransform h τ * archKernel τ) (Ioi 0) :=
    fun j hj => integrableOn_mul_arch_of_wt ((cosTransform_decay' (hf j)).1.measurable.sub ham) hhm hj hhw
  have hint : IntegrableOn (fun τ => a τ * cosTransform h τ * archKernel τ) (Ioi 0) := by
    refine ((integrableOn_cross_arch (hf J₁) hh).sub (hdiff J₁ (hJ₁ J₁ le_rfl).1)).congr_fun
      (fun τ _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]; ring
  refine ⟨hint, ?_⟩
  obtain ⟨H, hHdef⟩ : ∃ H, H = ∫ τ in Ioi (0 : ℝ), cosTransform h τ ^ 2 * wt τ := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by
    rw [hHdef]; exact setIntegral_nonneg_of_ae_restrict (ae_wt_nonneg.mono fun τ hτ => mul_nonneg (sq_nonneg _) hτ)
  obtain ⟨Ck, hCkdef⟩ : ∃ C, C = |archKernel 0| + 1 := ⟨_, rfl⟩
  have hCk : 0 < Ck := by rw [hCkdef]; positivity
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨t, htdef⟩ : ∃ t, t = 2 * Ck * H / δ + 1 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; positivity
  obtain ⟨J₂, hJ₂⟩ := spectral_fatou hf hpt hspec (ε := δ / (2 * (Ck * t + 1))) (by positivity)
  refine ⟨J₂, fun j hj => ?_⟩
  obtain ⟨hdI, hdle⟩ := hJ₂ j hj
  have hmain := abs_integral_mul_arch_le (b := fun τ => cosTransform (f j) τ - a τ) ht0 hdI hhw
  rw [← hCkdef, ← hHdef] at hmain
  have e1 : (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) * cosTransform h τ * archKernel τ)
      = (∫ τ in Ioi (0 : ℝ), cosTransform (f j) τ * cosTransform h τ * archKernel τ)
        - ∫ τ in Ioi (0 : ℝ), a τ * cosTransform h τ * archKernel τ := by
    rw [← integral_sub (integrableOn_cross_arch (hf j) hh) hint]; congr 1; funext τ; ring
  rw [e1] at hmain
  rw [Real.dist_eq]
  have hA : Ck * (t * (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ)) ≤ δ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdle (mul_nonneg hCk.le ht0.le)
    have h2 : Ck * t * (δ / (2 * (Ck * t + 1))) ≤ δ / 2 := by
      rw [show Ck * t * (δ / (2 * (Ck * t + 1))) = δ / 2 * (Ck * t / (Ck * t + 1)) by field_simp]
      have : Ck * t / (Ck * t + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    calc Ck * (t * (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ))
        = Ck * t * (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ) := by ring
      _ ≤ _ := h1
      _ ≤ _ := h2
  have hB : Ck * (1 / t * H) < δ := by
    rw [show Ck * (1 / t * H) = Ck * H / t by ring, div_lt_iff₀ ht0, htdef]
    have hδ' : 2 * Ck * H / δ * δ = 2 * Ck * H := div_mul_cancel₀ _ hδ.ne'
    have : 0 ≤ Ck * H := by positivity
    nlinarith
  have e : Ck * (t * (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ) + 1 / t * H) / 2
      = (Ck * (t * (∫ τ in Ioi (0 : ℝ), (cosTransform (f j) τ - a τ) ^ 2 * wt τ)) + Ck * (1 / t * H)) / 2 := by ring
  rw [e] at hmain
  linarith

end NullAssembly


/-! ## Part B, step 4: the null vector -/

section NullVectorFinal

lemma tendsto_poleMoment_of_l2 {f : ℕ → ℝ → ℝ} (hf : ∀ j, IsWindow y (f j)) {gs : ℝ → ℝ}
    (hgs : MemLp gs 2 volume) (hsupp : ∀ w, Real.log y / 2 < |w| → gs w = 0)
    (hlim : Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j => poleMoment (f j)) atTop (𝓝 (poleMoment gs)) := by
  have hφ : MemLp (Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2)) (fun w => Real.exp (-w / 2))) 2 volume :=
    memLp_indicator_bdd (M := Real.exp (Real.log y / 4)) (by fun_prop) fun w hw => by
      rw [Real.abs_exp]; exact Real.exp_le_exp.mpr (by have := neg_abs_le w; linarith)
  have h := tendsto_integral_mul_of_l2 (fun j => memLp_window (hf j)) hgs hφ hlim
  have e1 : ∀ j, poleMoment (f j) = ∫ w, f j w * Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2))
      (fun w => Real.exp (-w / 2)) w := fun j => integral_mul_indicator_eq (hf j).support _
  have e2 : poleMoment gs = ∫ w, gs w * Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2))
      (fun w => Real.exp (-w / 2)) w := integral_mul_indicator_eq hsupp _
  rw [e2]
  exact h.congr fun j => (e1 j).symm

lemma tendsto_cosTransform_of_l2 {f : ℕ → ℝ → ℝ} (hf : ∀ j, IsWindow y (f j)) {gs : ℝ → ℝ}
    (hgs : MemLp gs 2 volume) (hsupp : ∀ w, Real.log y / 2 < |w| → gs w = 0)
    (hlim : Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0)) (τ : ℝ) :
    Tendsto (fun j => cosTransform (f j) τ) atTop (𝓝 (cosTransform gs τ)) := by
  have hφ : MemLp (Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2)) (fun w => Real.cos (τ * w))) 2 volume :=
    memLp_indicator_bdd (M := 1) (by fun_prop) fun w _ => Real.abs_cos_le_one _
  have h := tendsto_integral_mul_of_l2 (fun j => memLp_window (hf j)) hgs hφ hlim
  have e1 : ∀ j, cosTransform (f j) τ = ∫ w, f j w * Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2))
      (fun w => Real.cos (τ * w)) w := fun j => integral_mul_indicator_eq (hf j).support _
  have e2 : cosTransform gs τ = ∫ w, gs w * Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2))
      (fun w => Real.cos (τ * w)) w := integral_mul_indicator_eq hsupp _
  rw [e2]
  exact h.congr fun j => (e1 j).symm

lemma autocorr_zero (f : ℝ → ℝ) : autocorr f 0 = ∫ w, f w ^ 2 := by
  unfold autocorr; congr 1; funext w; rw [add_zero, sq]

/-- **Cauchy in the energy norm, on the spectral side.** For photon-free windows of a level where `W_x ≥ 0`, Cauchy in `L²`
and with `W_x → 0`, the transforms are Cauchy in `∫₀^∞ (·)² (1 + k − k(0))`. -/
lemma spec_cauchy {x : ℝ} (hpos : PosAt x y) {f : ℕ → ℝ → ℝ} (hf : ∀ j, IsWindow y (f j))
    (hfM : ∀ j, poleMoment (f j) = 0) (hW : ∀ j, weilForm x (f j) < 1 / ((j : ℝ) + 1))
    (hL2 : ∀ ε, 0 < ε → ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∫ w, (f i w - f j w) ^ 2 ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ J, ∀ i ≥ J, ∀ j ≥ J,
      ∫ τ in Ioi (0 : ℝ), (cosTransform (f i) τ - cosTransform (f j) τ) ^ 2 * wt τ ≤ ε := by
  obtain ⟨c, hcdef⟩ : ∃ c, c = 2 * RH.Thesis.Fib.combWeight x - archKernel 0 := ⟨_, rfl⟩
  have hpi := Real.pi_pos
  obtain ⟨J₁, hJ₁⟩ := hL2 (ε / (2 * Real.pi * (1 + |c|))) (by positivity)
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (8 * Real.pi / ε)
  refine ⟨max J₁ J₂, fun i hi j hj => ?_⟩
  have hi1 : J₁ ≤ i := le_trans (le_max_left _ _) hi
  have hj1 : J₁ ≤ j := le_trans (le_max_left _ _) hj
  have hi2 : J₂ ≤ i := le_trans (le_max_right _ _) hi
  have hj2 : J₂ ≤ j := le_trans (le_max_right _ _) hj
  have hh := isWindow_add (hf i) (hf j) (-1)
  have e : (∫ τ in Ioi (0 : ℝ), (cosTransform (f i) τ - cosTransform (f j) τ) ^ 2 * wt τ)
      = ∫ τ in Ioi (0 : ℝ), cosTransform (fun w => f i w + (-1) * f j w) τ ^ 2 * wt τ := by
    congr 1; funext τ; rw [cosTransform_add (hf i) (hf j)]; ring
  rw [e, integral_sq_wt hh]
  have hE := energy_diff_le hpos (hf i) (hf j) (hfM i) (hfM j)
  rw [← hcdef] at hE
  have hsq : ∫ w, (f i w + (-1) * f j w) ^ 2 = ∫ w, (f i w - f j w) ^ 2 := by congr 1; funext w; ring
  rw [hsq] at hE ⊢
  have hd := hJ₁ i hi1 j hj1
  have hd0 : 0 ≤ ∫ w, (f i w - f j w) ^ 2 := integral_nonneg fun w => sq_nonneg _
  have hWi := hW i
  have hWj := hW j
  have hi' : 1 / ((i : ℝ) + 1) ≤ ε / (8 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have := hJ₂; rw [div_lt_iff₀ hε] at this
    have : (J₂ : ℝ) ≤ i := by exact_mod_cast hi2
    nlinarith
  have hj' : 1 / ((j : ℝ) + 1) ≤ ε / (8 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have := hJ₂; rw [div_lt_iff₀ hε] at this
    have : (J₂ : ℝ) ≤ j := by exact_mod_cast hj2
    nlinarith
  have hc1 : c * ∫ w, (f i w - f j w) ^ 2 ≤ |c| * ∫ w, (f i w - f j w) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hd0
  have hd' : (1 + |c|) * ∫ w, (f i w - f j w) ^ 2 ≤ ε / (2 * Real.pi) := by
    have := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 1 + |c|)
    calc (1 + |c|) * ∫ w, (f i w - f j w) ^ 2 ≤ (1 + |c|) * (ε / (2 * Real.pi * (1 + |c|))) := this
      _ = ε / (2 * Real.pi) := by field_simp
  have key : Real.pi * (∫ w, (f i w - f j w) ^ 2)
      + Real.pi * excessEnergy (fun w => f i w + (-1) * f j w)
      ≤ Real.pi * ((1 + |c|) * ∫ w, (f i w - f j w) ^ 2) + Real.pi * (2 * (1 / ((i : ℝ) + 1)) + 2 * (1 / ((j : ℝ) + 1))) := by
    have h1 : excessEnergy (fun w => f i w + (-1) * f j w)
        ≤ 2 * (1 / ((i : ℝ) + 1)) + 2 * (1 / ((j : ℝ) + 1)) + |c| * ∫ w, (f i w - f j w) ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h1 hpi.le
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hd' hpi.le
  have h3 : Real.pi * (2 * (1 / ((i : ℝ) + 1)) + 2 * (1 / ((j : ℝ) + 1))) ≤ ε / 2 := by
    have : 2 * (1 / ((i : ℝ) + 1)) + 2 * (1 / ((j : ℝ) + 1)) ≤ ε / (2 * Real.pi) := by
      have e8 : ε / (2 * Real.pi) = 2 * (ε / (8 * Real.pi)) + 2 * (ε / (8 * Real.pi)) := by field_simp; ring
      linarith
    have := mul_le_mul_of_nonneg_left this hpi.le
    calc _ ≤ Real.pi * (ε / (2 * Real.pi)) := this
      _ = ε / 2 := by field_simp
  have h4 : Real.pi * (ε / (2 * Real.pi)) = ε / 2 := by field_simp
  linarith

/-- The transforms of a sequence of normalised windows of level `y > 1` have a subsequence that is uniformly Cauchy on
every compact `[0, T]`. -/
lemma subseq_unif (hy : 1 < y) {g : ℕ → ℝ → ℝ} (hg : ∀ k, IsWindow y (g k)) (hg1 : ∀ k, ∫ w, g k w ^ 2 = 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ T, 0 ≤ T → ∀ ε, 0 < ε → ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∀ τ ∈ Icc 0 T,
      |cosTransform (g (ψ i)) τ - cosTransform (g (ψ j)) τ| ≤ ε := by
  have hJ : ∀ k, ∫ w, |g k w| ≤ (1 + Real.log y) / 2 := fun k => by
    have := integral_abs_window_le (hg k) hy; rwa [hg1 k] at this
  have hB : ∀ k τ, |cosTransform (g k) τ| ≤ (1 + Real.log y) / 2 := fun k τ =>
    (abs_cosTransform_window_le (hg k) τ).trans (hJ k)
  obtain ⟨ψ, hψ, hq⟩ := exists_subseq_rat hB
  have hlog : 0 ≤ Real.log y / 2 := by have := Real.log_pos hy; positivity
  have hLip : ∀ k τ τ', |cosTransform (g (ψ k)) τ - cosTransform (g (ψ k)) τ'|
      ≤ (Real.log y / 2 * ((1 + Real.log y) / 2)) * |τ - τ'| := fun k τ τ' => by
    have h1 := abs_cosTransform_sub_le (hg (ψ k)) τ τ'
    have h2 : Real.log y / 2 * (∫ w, |g (ψ k) w|) ≤ Real.log y / 2 * ((1 + Real.log y) / 2) :=
      mul_le_mul_of_nonneg_left (hJ (ψ k)) hlog
    have := mul_le_mul_of_nonneg_right h2 (abs_nonneg (τ - τ'))
    linarith
  refine ⟨ψ, hψ, fun T hT ε hε => ?_⟩
  exact uniform_cauchy_of_rat (F := fun j τ => cosTransform (g (ψ j)) τ) (mul_nonneg hlog (by linarith)) hLip hq hT hε

lemma cross_swap (f h : ℝ → ℝ) (u : ℝ) : RH.ConnectWeil.crossAutocorr h f u = ∫ v, f v * h (v - u) := by
  unfold RH.ConnectWeil.crossAutocorr
  have := integral_add_right_eq_self (μ := volume) (fun v => f v * h (v - u)) u
  simp only [add_sub_cancel_right] at this
  rw [← this]; congr 1; funext w; ring

/-- **The polarised form passes to the limit**: `B_x(f_j, h) → B_x(g*, h)` for a window `h` of the same level. -/
lemma tendsto_weilB_of_l2 {x : ℝ} {f : ℕ → ℝ → ℝ} (hf : ∀ j, IsWindow y (f j)) {gs : ℝ → ℝ}
    (hgs : MemLp gs 2 volume) (hsupp : ∀ w, Real.log y / 2 < |w| → gs w = 0)
    (hlim : Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0)) (hh : IsWindow y h)
    (hspec : ∀ ε, 0 < ε → ∃ J, ∀ i ≥ J, ∀ j ≥ J,
      ∫ τ in Ioi (0 : ℝ), (cosTransform (f i) τ - cosTransform (f j) τ) ^ 2 * wt τ ≤ ε) :
    Tendsto (fun j => weilB x (f j) h) atTop (𝓝 (weilB x gs h)) := by
  have hfmem : ∀ j, MemLp (f j) 2 volume := fun j => memLp_window (hf j)
  have hhmem := memLp_window hh
  have hP := tendsto_poleMoment_of_l2 hf hgs hsupp hlim
  have hcos := tendsto_cosTransform_of_l2 hf hgs hsupp hlim
  have harch := (tendsto_arch_cross hf hh hcos hspec).2
  have hl : ∀ u, Tendsto (fun j => RH.ConnectWeil.crossAutocorr (f j) h u) atTop (𝓝 (RH.ConnectWeil.crossAutocorr gs h u)) := fun u => by
    unfold RH.ConnectWeil.crossAutocorr
    exact tendsto_integral_mul_of_l2 hfmem hgs (φ := fun w => h (w + u))
      (hhmem.comp_measurePreserving (measurePreserving_add_right volume u)) hlim
  have hr : ∀ u, Tendsto (fun j => RH.ConnectWeil.crossAutocorr h (f j) u) atTop (𝓝 (RH.ConnectWeil.crossAutocorr h gs u)) := fun u => by
    simp only [cross_swap]
    exact tendsto_integral_mul_of_l2 hfmem hgs (φ := fun w => h (w - u))
      (hhmem.comp_measurePreserving (measurePreserving_sub_right volume u)) hlim
  unfold weilB
  exact (((hP.const_mul 2).mul_const (poleMoment h)).add (harch.const_mul (1 / Real.pi))).sub
    (tendsto_finsetSum _ fun m _ => ((hl _).add (hr _)).const_mul _)

/-- A quadratic `2cB + c²Q ≥ 0` for every `c` has `B = 0`. -/
lemma eq_zero_of_quad_nonneg {B Q : ℝ} (h : ∀ c : ℝ, 0 ≤ 2 * c * B + c ^ 2 * Q) : B = 0 := by
  have hQ : 0 ≤ Q := by have h1 := h 1; have h2 := h (-1); nlinarith
  have h1 := h (-B / (Q + 1))
  have hQ1 : 0 < Q + 1 := by linarith
  have key : 0 ≤ B ^ 2 * (-(Q + 2)) / (Q + 1) ^ 2 := by
    have e : 2 * (-B / (Q + 1)) * B + (-B / (Q + 1)) ^ 2 * Q = B ^ 2 * (-(Q + 2)) / (Q + 1) ^ 2 := by
      field_simp; ring
    linarith
  have hB2 : B ^ 2 * (-(Q + 2)) ≥ 0 := by
    rcases div_nonneg_iff.mp key with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · have : (0 : ℝ) < (Q + 1) ^ 2 := by positivity
      linarith
  have : B ^ 2 ≤ 0 := by nlinarith
  nlinarith [sq_nonneg B]

/-- **A null vector from a minimising sequence.** Normalised photon-free windows `f_j` of a level `y > 1` where `W_x ≥ 0`,
with `0 ≤ W_x(f_j) < 1/(j + 1)` and transforms uniformly Cauchy on compacts, converge in `L²` to an even `g*` vanishing
outside `[−log y/2, log y/2]`, with `∫ g*² = 1`, `M₀(g*) = 0`, `ĝ*² k` integrable on `(0, ∞)` and `W_x(g*) = 0`. -/
lemma null_vector_of_minimising {x : ℝ} (hpos : PosAt x y) {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, IsWindow y (f j)) (hfM : ∀ j, poleMoment (f j) = 0) (hf1 : ∀ j, ∫ w, f j w ^ 2 = 1)
    (hW0 : ∀ j, 0 ≤ weilForm x (f j)) (hW : ∀ j, weilForm x (f j) < 1 / ((j : ℝ) + 1))
    (hunif : ∀ T, 0 ≤ T → ∀ ε, 0 < ε → ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∀ τ ∈ Icc 0 T,
      |cosTransform (f i) τ - cosTransform (f j) τ| ≤ ε) :
    ∃ gs : ℝ → ℝ, MemLp gs 2 volume ∧ (∀ w, gs (-w) = gs w) ∧ (∀ w, Real.log y / 2 < |w| → gs w = 0) ∧
      ∫ w, gs w ^ 2 = 1 ∧ poleMoment gs = 0 ∧
      IntegrableOn (fun τ => cosTransform gs τ ^ 2 * archKernel τ) (Ioi 0) ∧ weilForm x gs = 0 ∧
      Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun j => weilForm x (f j)) atTop (𝓝 0) ∧
      (∀ h : ℝ → ℝ, IsWindow y h → poleMoment h = 0 →
        IntegrableOn (fun τ => cosTransform gs τ * cosTransform h τ * archKernel τ) (Ioi 0) ∧
          weilB x gs h = 0) := by
  have hE : ∀ j, excessEnergy (f j) ≤ 1 + (2 * RH.Thesis.Fib.combWeight x - archKernel 0) := fun j => by
    have h := excessEnergy_le (hf j) (hfM j) x
    rw [hf1 j, mul_one] at h
    have : 1 / ((j : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    linarith [hW j]
  have hL2 : ∀ ε, 0 < ε → ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∫ w, (f i w - f j w) ^ 2 ≤ ε :=
    fun ε hε => l2_cauchy hf hE hunif hε
  obtain ⟨gs, hgs, heven, hsupp, hlim⟩ := exists_l2_limit hf hL2
  have hfmem : ∀ j, MemLp (f j) 2 volume := fun j => memLp_window (hf j)
  -- the pole moment
  have hP := tendsto_poleMoment_of_l2 hf hgs hsupp hlim
  have hPs : poleMoment gs = 0 := by
    have h0 : Tendsto (fun j => poleMoment (f j)) atTop (𝓝 0) := by simp only [hfM]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hP h0
  -- the transforms and the autocorrelations
  have hcos := tendsto_cosTransform_of_l2 hf hgs hsupp hlim
  have hA := tendsto_autocorr_of_l2 hfmem hgs (C := 1) (fun j => (hf1 j).le) hlim
  have hs1 : ∫ w, gs w ^ 2 = 1 := by
    have h := hA 0
    simp only [autocorr_zero, hf1] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  -- the archimedean term
  have hspec := fun ε hε => spec_cauchy hpos hf hfM hW hL2 (ε := ε) hε
  obtain ⟨hint, harch⟩ := tendsto_arch_of_spectral hf hcos hspec
  -- the Weil form passes to the limit
  have hcomb : Tendsto (fun j => primeComb x (f j)) atTop (𝓝 (primeComb x gs)) := by
    unfold primeComb
    exact tendsto_finsetSum _ fun m _ => (hA _).const_mul _
  have hWlim : Tendsto (fun j => weilForm x (f j)) atTop (𝓝 (weilForm x gs)) := by
    have h := ((harch.const_mul (1 / Real.pi)).sub (hcomb.const_mul 2))
    have e : ∀ j, weilForm x (f j) = 1 / Real.pi * (∫ τ in Ioi (0 : ℝ), cosTransform (f j) τ ^ 2 * archKernel τ)
        - 2 * primeComb x (f j) := fun j => by unfold weilForm; rw [hfM j]; ring
    have es : weilForm x gs = 1 / Real.pi * (∫ τ in Ioi (0 : ℝ), cosTransform gs τ ^ 2 * archKernel τ)
        - 2 * primeComb x gs := by unfold weilForm; rw [hPs]; ring
    rw [es]
    exact h.congr fun j => (e j).symm
  have hW0lim : Tendsto (fun j => weilForm x (f j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      hW0 fun j => (hW j).le
  -- the Euler–Lagrange equation: `0 ≤ W(f_j + c h) = W(f_j) + 2c B(f_j, h) + c² W(h)`, and `j → ∞`
  have hEL : ∀ h : ℝ → ℝ, IsWindow y h → poleMoment h = 0 →
      IntegrableOn (fun τ => cosTransform gs τ * cosTransform h τ * archKernel τ) (Ioi 0) ∧
        weilB x gs h = 0 := by
    intro h hh hhM
    refine ⟨(tendsto_arch_cross hf hh hcos hspec).1, ?_⟩
    have hB := tendsto_weilB_of_l2 (x := x) hf hgs hsupp hlim hh hspec
    refine eq_zero_of_quad_nonneg (Q := weilForm x h) fun c => ?_
    have hseq : ∀ j, 0 ≤ weilForm x (f j) + 2 * c * weilB x (f j) h + c ^ 2 * weilForm x h := fun j => by
      have := hpos _ (isWindow_add (hf j) hh c) (by rw [poleMoment_add (hf j) hh, hfM j, hhM]; ring)
      rwa [weilForm_add x (hf j) hh c] at this
    have hlimq : Tendsto (fun j => weilForm x (f j) + 2 * c * weilB x (f j) h + c ^ 2 * weilForm x h) atTop
        (𝓝 (0 + 2 * c * weilB x gs h + c ^ 2 * weilForm x h)) :=
      (hW0lim.add (hB.const_mul (2 * c))).add tendsto_const_nhds
    have := ge_of_tendsto' hlimq hseq
    linarith
  exact ⟨gs, hgs, heven, hsupp, hs1, hPs, hint, tendsto_nhds_unique hWlim hW0lim, hlim, hW0lim, hEL⟩

/-- **A null vector at the critical level.** If RH fails there are `n ≥ 2` and a critical level `y* ∈ [n, n + 1]` (with
`W_n ≥ 0` on photon-free windows of every level in `[n, y*]` and failing above), and an even `g* ∈ L²`, vanishing outside
`[−log y*/2, log y*/2]`, with `∫ g*² = 1`, `M₀(g*) = 0`, `ĝ*² k` integrable on `(0, ∞)`, and `W_n(g*) = 0`; `g*` is the `L²`
limit of photon-free windows `f_j` of level `y*` with `W_n(f_j) → 0`. On route 1 this is the null window at the critical
level, in the closure of the windows. -/
theorem null_vector_critical (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y ≤ ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) ∧
      ∃ gs : ℝ → ℝ, MemLp gs 2 volume ∧ (∀ w, gs (-w) = gs w) ∧
        (∀ w, Real.log ystar / 2 < |w| → gs w = 0) ∧ ∫ w, gs w ^ 2 = 1 ∧ poleMoment gs = 0 ∧
        IntegrableOn (fun τ => cosTransform gs τ ^ 2 * archKernel τ) (Ioi 0) ∧ weilForm n gs = 0 ∧
        ∃ f : ℕ → ℝ → ℝ, (∀ j, IsWindow ystar (f j) ∧ poleMoment (f j) = 0) ∧
          Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0) ∧
          Tendsto (fun j => weilForm n (f j)) atTop (𝓝 0) := by
  obtain ⟨n, hn, ystar, h1, h2, h3, h4⟩ := critical_level_closed hRH
  have hpos : PosAt n ystar := h3 ystar h1 le_rfl
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hy1 : 1 < ystar := by linarith
  obtain ⟨g, hg⟩ := exists_minimising hn h1 hpos h4
  obtain ⟨ψ, hψ, hunif⟩ := subseq_unif hy1 (fun k => (hg k).1) (fun k => (hg k).2.2.1)
  have hWlt : ∀ j, weilForm n (g (ψ j)) < 1 / ((j : ℝ) + 1) := fun j => by
    have h := (hg (ψ j)).2.2.2.2
    have hle : (j : ℝ) ≤ ψ j := by exact_mod_cast hψ.id_le j
    have : 1 / ((ψ j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  obtain ⟨gs, hgs, heven, hsupp, hs1, hPs, hint, hW, hlim, hWl, -⟩ :=
    null_vector_of_minimising hpos (f := fun j => g (ψ j))
      (fun j => (hg (ψ j)).1) (fun j => (hg (ψ j)).2.1) (fun j => (hg (ψ j)).2.2.1)
      (fun j => (hg (ψ j)).2.2.2.1) hWlt hunif
  exact ⟨n, hn, ystar, h1, h2, h3, h4, gs, hgs, heven, hsupp, hs1, hPs, hint, hW, fun j => g (ψ j),
    fun j => ⟨(hg (ψ j)).1, (hg (ψ j)).2.1⟩, hlim, hWl⟩


/-- **A null vector at level `y`** for the fixed form `W_x`: an even `g* ∈ L²` vanishing outside `[−log y/2, log y/2]`,
with `∫ g*² = 1`, `M₀(g*) = 0`, `ĝ*² k` integrable on `(0, ∞)`, `W_x(g*) = 0`, and, for every photon-free window `h` of
level `y`, `ĝ* ĥ k` integrable on `(0, ∞)` and `B_x(g*, h) = 0` (the weak Euler–Lagrange equation). -/
def IsNullVector (x y : ℝ) (gs : ℝ → ℝ) : Prop :=
  MemLp gs 2 volume ∧ (∀ w, gs (-w) = gs w) ∧ (∀ w, Real.log y / 2 < |w| → gs w = 0) ∧
    ∫ w, gs w ^ 2 = 1 ∧ poleMoment gs = 0 ∧
    IntegrableOn (fun τ => cosTransform gs τ ^ 2 * archKernel τ) (Ioi 0) ∧ weilForm x gs = 0 ∧
    ∀ h : ℝ → ℝ, IsWindow y h → poleMoment h = 0 →
      IntegrableOn (fun τ => cosTransform gs τ * cosTransform h τ * archKernel τ) (Ioi 0) ∧ weilB x gs h = 0

/-- **A failure of `widen_core` at `n` produces a null vector.** If `W_n ≥ 0` on photon-free windows of level `n` and fails on
one of level `n + 1`, there are a critical level `y* ∈ [n, n + 1]` (with `W_n ≥ 0` on photon-free windows of every level in
`[n, y*]` and failing above) and a null vector of `W_n` at `y*`, the `L²` limit of photon-free windows `f_j` of level `y*`
with `W_n(f_j) → 0`. On the live path this is the failure analysis of the open statement
`RH.Stitch.TransferStep.widen_core` at `n`. -/
theorem null_vector_of_failure {n : ℕ} (hn : 2 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ)) {g : ℝ → ℝ}
    (hg : IsWindow ((n : ℝ) + 1) g) (hgM : poleMoment g = 0) (hneg : weilForm n g < 0) :
    ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y ≤ ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) ∧
      ∃ gs : ℝ → ℝ, IsNullVector n ystar gs ∧
        ∃ f : ℕ → ℝ → ℝ, (∀ j, IsWindow ystar (f j) ∧ poleMoment (f j) = 0) ∧
          Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0) ∧
          Tendsto (fun j => weilForm n (f j)) atTop (𝓝 0) := by
  obtain ⟨ystar, h1, h2, h3, h4⟩ := critical_level_of hn hPF hg hgM hneg
  have h3' : ∀ y, (n : ℝ) ≤ y → y ≤ ystar → PosAt n y := fun y hy hy' => by
    rcases eq_or_lt_of_le hy' with heq | hlt
    · rw [heq]; exact posAt_critical hn h1 hPF h3
    · exact h3 y hy hlt
  have hpos : PosAt n ystar := h3' ystar h1 le_rfl
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hy1 : 1 < ystar := by linarith
  obtain ⟨g, hg⟩ := exists_minimising hn h1 hpos h4
  obtain ⟨ψ, hψ, hunif⟩ := subseq_unif hy1 (fun k => (hg k).1) (fun k => (hg k).2.2.1)
  have hWlt : ∀ j, weilForm n (g (ψ j)) < 1 / ((j : ℝ) + 1) := fun j => by
    have h := (hg (ψ j)).2.2.2.2
    have hle : (j : ℝ) ≤ ψ j := by exact_mod_cast hψ.id_le j
    have : 1 / ((ψ j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  obtain ⟨gs, hgs, heven, hsupp, hs1, hPs, hint, hW, hlim, hWl, hEL⟩ :=
    null_vector_of_minimising hpos (f := fun j => g (ψ j))
      (fun j => (hg (ψ j)).1) (fun j => (hg (ψ j)).2.1) (fun j => (hg (ψ j)).2.2.1)
      (fun j => (hg (ψ j)).2.2.2.1) hWlt hunif
  exact ⟨ystar, h1, h2, h3', h4, gs, ⟨hgs, heven, hsupp, hs1, hPs, hint, hW, hEL⟩, fun j => g (ψ j),
    fun j => ⟨(hg (ψ j)).1, (hg (ψ j)).2.1⟩, hlim, hWl⟩

/-- **`widen_core` at `n` from the absence of a critical null vector.** The statement of the live path's open
`RH.Stitch.TransferStep.widen_core` at `n` holds as soon as no level `y* ∈ [n, n + 1]` with `W_n ≥ 0` on photon-free windows
of level `y*` and failing above carries a null vector of `W_n`. -/
theorem widen_core_of_no_null_vector (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ))
    (hno : ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
      (∀ y, ystar < y → ¬ PosAt n y) → ∀ gs : ℝ → ℝ, ¬ IsNullVector n ystar gs) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by
  intro g hg hgM
  by_contra hneg
  obtain ⟨ystar, h1, h2, h3, h4, gs, hgs, -⟩ := null_vector_of_failure hn h hg hgM (not_le.mp hneg)
  exact hno ystar h1 h2 (h3 ystar h1 le_rfl) h4 gs hgs

/-- **RH from the absence of critical null vectors**, through the sealed door `RH.Stitch.riemannHypothesis_of_widen_core`:
if for no `n ≥ 2` with `W_n ≥ 0` at level `n` does a critical level `y* ∈ [n, n + 1]` (positive at `y*`, failing above)
carry a null vector of `W_n`, then RH. On route 1 this is the route's door: its one hypothesis is the non-existence of the
critical null vector. -/
theorem riemannHypothesis_of_no_null_vector
    (hno : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
        (∀ y, ystar < y → ¬ PosAt n y) → ∀ gs : ℝ → ℝ, ¬ IsNullVector n ystar gs) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core fun n hn h => widen_core_of_no_null_vector n hn h (hno n hn h)

/-- **The null vector at the critical level satisfies the Euler–Lagrange equation.** If RH fails there are `n ≥ 2`, the
critical level `y* ∈ [n, n + 1]` (with `W_n ≥ 0` on photon-free windows of every level in `[n, y*]` and failing above), and
an even `g* ∈ L²`, vanishing outside `[−log y*/2, log y*/2]`, with `∫ g*² = 1`, `M₀(g*) = 0`, `ĝ*² k` integrable on
`(0, ∞)`, `W_n(g*) = 0`, and, for every photon-free window `h` of level `y*`, `ĝ* ĥ k` integrable on `(0, ∞)` and
`B_n(g*, h) = 0`; `g*` is the `L²` limit of photon-free windows `f_j` of level `y*` with `W_n(f_j) → 0`. On route 1 this is
the weak Euler–Lagrange equation of the null window at the critical level, the input to the pinning step. -/
theorem null_vector_euler_lagrange (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y ≤ ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) ∧
      ∃ gs : ℝ → ℝ, MemLp gs 2 volume ∧ (∀ w, gs (-w) = gs w) ∧
        (∀ w, Real.log ystar / 2 < |w| → gs w = 0) ∧ ∫ w, gs w ^ 2 = 1 ∧ poleMoment gs = 0 ∧
        IntegrableOn (fun τ => cosTransform gs τ ^ 2 * archKernel τ) (Ioi 0) ∧ weilForm n gs = 0 ∧
        (∀ h : ℝ → ℝ, IsWindow ystar h → poleMoment h = 0 →
          IntegrableOn (fun τ => cosTransform gs τ * cosTransform h τ * archKernel τ) (Ioi 0) ∧
            weilB n gs h = 0) ∧
        ∃ f : ℕ → ℝ → ℝ, (∀ j, IsWindow ystar (f j) ∧ poleMoment (f j) = 0) ∧
          Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0) ∧
          Tendsto (fun j => weilForm n (f j)) atTop (𝓝 0) := by
  obtain ⟨n, hn, hPF, -, g, hg, hgM, hneg⟩ := RH.Paths.FirstFailure.first_failure hRH
  obtain ⟨ystar, h1, h2, h3, h4, gs, ⟨hgs, heven, hsupp, hs1, hPs, hint, hW, hEL⟩, f, hf, hlim, hWl⟩ :=
    null_vector_of_failure hn hPF hg hgM hneg
  exact ⟨n, hn, ystar, h1, h2, h3, h4, gs, hgs, heven, hsupp, hs1, hPs, hint, hW, hEL, f, hf, hlim, hWl⟩

end NullVectorFinal

end RH.Connections.NullWindow

#print axioms RH.Connections.NullWindow.riemannHypothesis_of_no_null_vector
#print axioms RH.Connections.NullWindow.widen_core_of_no_null_vector
#print axioms RH.Connections.NullWindow.null_vector_of_failure
#print axioms RH.Connections.NullWindow.null_vector_euler_lagrange
#print axioms RH.Connections.NullWindow.null_vector_critical
#print axioms RH.Connections.NullWindow.null_vector_of_minimising
#print axioms RH.Connections.NullWindow.inf_zero_critical
#print axioms RH.Connections.NullWindow.critical_level_no_gap
#print axioms RH.Connections.NullWindow.posAt_critical
#print axioms RH.Connections.NullWindow.critical_level_closed
#print axioms RH.Connections.NullWindow.weilForm_add
#print axioms RH.Connections.NullWindow.critical_level
#print axioms RH.Connections.NullWindow.euler_lagrange
#print axioms RH.Connections.NullWindow.route1_skeleton
