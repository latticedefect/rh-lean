-- rh-lean's own test (2026-11-08; Tom: "look for non obvious away to get there", "Yes, start it"). Route 1, first steps:
-- the critical level and the weak Euler–Lagrange equation of a null window. Built on the frozen
-- `RH.Paths.FirstFailure.first_failure`, `RH.Thesis.CC.integrable_mul_cont`, `RH.Bet.integrableOn_sq_arch`.
-- Not proved here (named, the next steps): that the infimum of the Weil form at the critical level is attained (a null
-- window exists), the pinning budget, and the step from a simple even null window to real zeros.
-- Intake only: not built, not in the DAG.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Transfer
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

open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction

namespace RH.Connections.NullWindow

/-! ## The Weil form is a quadratic form on windows -/

/-- The cross-correlation `C_{g,h}(u) = ∫ g(w) h(w + u) dw`. -/
noncomputable def cross (g h : ℝ → ℝ) (u : ℝ) : ℝ := ∫ w, g w * h (w + u)

/-- The polarised Weil form: `B_x(g, h) = 2 M₀(g) M₀(h) + (1/π) ∫₀^∞ ĝ ĥ k − Σ_{n ≤ x} Λ(n) n^{-1/2} (C_{g,h} + C_{h,g})(log n)`. -/
noncomputable def weilB (x : ℝ) (g h : ℝ → ℝ) : ℝ :=
  2 * poleMoment g * poleMoment h
    + (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform g τ * cosTransform h τ * archKernel τ)
    - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) *
        (cross g h (Real.log (n : ℝ)) + cross h g (Real.log (n : ℝ)))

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
      = autocorr g u + c * (cross g h u + cross h g u) + c ^ 2 * autocorr h u := by
  unfold autocorr cross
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
          (cross g h (Real.log (n : ℝ)) + cross h g (Real.log (n : ℝ))) + c ^ 2 * primeComb x h := by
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

/-- **The critical level.** If RH fails there is an integer level `n ≥ 2` and a threshold `y* ∈ [n, n + 1]` such that the
fixed form `W_n` is nonnegative on photon-free windows of every level `y ∈ [n, y*)` and fails at every level `y > y*`.
(Between `n` and `n + 1` the form does not change: only the support of the windows grows.) -/
theorem critical_level (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ n : ℕ, 2 ≤ n ∧ PosAt n n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y < ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) := by
  obtain ⟨n, hn, hPF, -, g, hg, hgM, hneg⟩ := RH.Paths.FirstFailure.first_failure hRH
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  set S : Set ℝ := {y | y ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) ∧ PosAt n y} with hS
  have hnS : (n : ℝ) ∈ S := ⟨⟨le_rfl, by linarith⟩, hPF⟩
  have hbdd : BddAbove S := ⟨(n : ℝ) + 1, fun y hy => hy.1.2⟩
  have hnotTop : ¬ PosAt n ((n : ℝ) + 1) := fun h => absurd (h g hg hgM) (not_le.mpr hneg)
  refine ⟨n, hn, hPF, sSup S, le_csSup hbdd hnS, csSup_le ⟨_, hnS⟩ (fun y hy => hy.1.2), ?_, ?_⟩
  · intro y hy hlt
    obtain ⟨y₁, hy₁, hlt₁⟩ := (lt_csSup_iff hbdd ⟨_, hnS⟩).mp hlt
    exact posAt_mono (by linarith) hlt₁.le hy₁.2
  · intro y hy hpos
    by_cases hyT : y ≤ (n : ℝ) + 1
    · have hyn : (n : ℝ) ≤ y := le_trans (le_csSup hbdd hnS) hy.le
      exact absurd (le_csSup hbdd ⟨⟨hyn, hyT⟩, hpos⟩) (not_le.mpr hy)
    · exact hnotTop (posAt_mono (by linarith) (le_of_lt (not_le.mp hyT)) hpos)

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

lemma continuous_cross (hg : IsWindow y g) (hh : IsWindow y h) : Continuous (fun u => cross g h u) := by
  obtain ⟨M, hM0, hM⟩ := window_bound hh
  unfold cross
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
    ContinuousAt (fun lam => cross (dil lam g) h u) 1 := by
  obtain ⟨M, hM0, hM⟩ := window_bound hg
  unfold cross dil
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
    ContinuousAt (fun lam => cross h (dil lam g) u) 1 := by
  obtain ⟨M, hM0, hM⟩ := window_bound hg
  unfold cross dil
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
      (cross (dil lam g) h (Real.log (n : ℝ)) + cross h (dil lam g) (Real.log (n : ℝ)))) 1 :=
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

end RH.Connections.NullWindow

#print axioms RH.Connections.NullWindow.posAt_critical
#print axioms RH.Connections.NullWindow.critical_level_closed
#print axioms RH.Connections.NullWindow.weilForm_add
#print axioms RH.Connections.NullWindow.critical_level
#print axioms RH.Connections.NullWindow.euler_lagrange
#print axioms RH.Connections.NullWindow.route1_skeleton
