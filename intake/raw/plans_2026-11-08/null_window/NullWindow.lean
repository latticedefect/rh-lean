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
    ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y < ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) := by
  obtain ⟨n, hn, hPF, -, g, hg, hgM, hneg⟩ := RH.Paths.FirstFailure.first_failure hRH
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  set S : Set ℝ := {y | y ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) ∧ PosAt n y} with hS
  have hnS : (n : ℝ) ∈ S := ⟨⟨le_rfl, by linarith⟩, hPF⟩
  have hbdd : BddAbove S := ⟨(n : ℝ) + 1, fun y hy => hy.1.2⟩
  have hnotTop : ¬ PosAt n ((n : ℝ) + 1) := fun h => absurd (h g hg hgM) (not_le.mpr hneg)
  refine ⟨n, hn, sSup S, le_csSup hbdd hnS, csSup_le ⟨_, hnS⟩ (fun y hy => hy.1.2), ?_, ?_⟩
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
  obtain ⟨n, hn, ystar, h1, h2, h3, h4⟩ := critical_level hRH
  exact ⟨n, hn, ystar, h1, h2, h3, h4, fun y hpos gs hgs hgsM hnull h hh hhM =>
    euler_lagrange (n : ℝ) hgs hgsM hpos hnull hh hhM⟩

end RH.Connections.NullWindow

#print axioms RH.Connections.NullWindow.weilForm_add
#print axioms RH.Connections.NullWindow.critical_level
#print axioms RH.Connections.NullWindow.euler_lagrange
#print axioms RH.Connections.NullWindow.route1_skeleton
